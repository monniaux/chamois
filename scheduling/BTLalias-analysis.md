# Qq idées en vrac pour incorporer une analyse d'alias (locale à chaque bloc pour l'instant) dans l'exécution symbolique

On peut probablement affiner le modèle mémoire de l'exécution
symbolique pour intégrer une analyse d'alias (ça fait un joli sujet de thèse !).

Au lieu de représenter la mémoire symbolique comme une séquence de stores "atomiques"

    smem ::= list ((chunk:memory_chunk), (addr:addressing), (args:list_sval), (srce: sval))

On la représenterait comme une séquence de stores "parallèles" (ie. indépendants/disjoints/commutables).

    smem ::= list (para_store) 

    para_store ::= alloc_class |-> list_sval*address_mode*list(offset_tree)        // PTree(list_val * address_mode * list(offset_tree)
    
    offset_tree ::= offset |-> memory_chunk * sval

Et en se basant sur trois fonctions pour décomposer le `addressing` (dépendantes de l'archi):

    get_alloc_class: addressing -> positive       (* alloc_class = positive *)
    get_address_mode: addressing -> address_mode
    get_offset: addressing -> int           (* offset = int *)
    
où `address_mode` est un type "abstrait" défini pour chaque archi ayant juste une égalité décidable.
L'idée c'est bien sur qu'à partir d'un triplet `(alloc_class, address_mode, offset)`, on sait reconstruire le `addressing` correspondant, 
via une surjection (modulo équivalence).


Les `alloc_class` représentent des classes d'allocations *potentiellement* disjointes de blocks mémoires.
Par convention: on a une classe spéciale pour le "tout-venant" (1), les autres étant considérées comme disjointes.
Autrement dit, si un `para_store` donné contient la classe d'allocation "1", c'est la seule possible. 
Sinon, il contient d'autres classes d'allocations qui sont alors disjointes.
Typiquement, la pile + chaque symbole global donne un ensemble fini de classes qu'on peut distinguer. 
Voir les exemples spécifiques à chaque archi ci-dessous.

On peut avoir l'info précises sur la classe d'allocation en regardant `addressing` **après** avoir appliqué un système de 
règles de réécritures sur le couple `(addressing, list_sval)` spécifiques à chaque archi. Par exemple sur riscV: 

    (Aindexed ofs1, [Sop (Oaddrsymbol id ofs2) []]) -> (Aglobal id ofs1+ofs2, [])
    (Aindexed ofs1, [Sop (Oaddrstack ofs) []]) -> (Ainstack id ofs1+ofs2, [])
    (Aindexed ofs1, [Sop (Oaddimm n) [sv1]]) -> (Aindexed ofs+n) [sv1])   // rem: ici, les réécritures continuent récursivement.

A l'intérieur d'un `alloc_class` donné, on ne sait garantir le
caractère disjoint des accès mémoires que sur un couple `(list_sval,
address_mode)` fixé.  Par contre, on peut distinguer les accès en
fonction de `l'offset` et du `memory_chunk`. On conserve de tels accès
disjoints dans un `offset_tree` (dont la "bonne" représentation n'est
pas complètement claire, cf discussion plus bas).  Le
`list(offset_tree)` prend en compte le fait qu'on peut avoir des
écritures qui se recouvrent (en fonction des `memory_chunk`): elle
garde dans ce cas l'ordre séquentiel des écritures.

### Exemple sur riscV:

    Inductive addressing: Type :=
    | Aindexed: ptrofs -> addressing    (**r Address is [r1 + offset] *)
    | Aglobal: ident -> ptrofs -> addressing  (**r Address is global plus offset *)
    | Ainstack: ptrofs -> addressing.   (**r Address is [stack_pointer + offset] *)

Ici, on peut prendre comme `get_alloc_class`:
   
     Aindexed -> 1
     Ainstack -> 2
     Aglobal(ident) -> 2+ident
     
Le type `address_mode` est juste `unit`. Le `get_offset` retourne les `ptrofs`.

### Exemple sur powerpc:

    Inductive addressing: Type :=
    | Aindexed: int -> addressing            (**r Address is [r1 + offset] *)
    | Aindexed2: addressing                  (**r Address is [r1 + r2] *)
    | Aglobal: ident -> ptrofs -> addressing (**r Address is [symbol + offset] *)
    | Abased: ident -> ptrofs -> addressing  (**r Address is [symbol + offset + r1] *)
    | Ainstack: ptrofs -> addressing.        (**r Address is [stack_pointer + offset] *)

Ici, on prendrait comme `get_alloc_class`:
   
     Ainstack -> 2
     Aglobal(ident),Abased(ident) -> 2+ident
     tout le reste   -> 1

Le `address_mode` permet de distinguer les modes d'adressages qui prennet un registre supplémentaire par rapport à la version de base.

    Inductive address_mode: Type :=
    | Default
    | OneMoreRegister

avec: 

    alloc_class=1, Default  -> Aindexed
    alloc_class=1, OneMoreRegister -> Aindexed2
    alloc_class=2+ident, Default  -> Aglobal
    alloc_class=2+ident, OneMoreRegister  -> Abased

### Exemple sur aarch64:

    Inductive addressing: Type :=
    | Aindexed (ofs: int64)                               (**r Address is [r1 + offset] *)
    | Aindexed2                                           (**r Address is [r1 + r2] *)
    | Aindexed2shift (a: amount64)                        (**r Address is [r1 + r2 << a] *)
    | Aindexed2ext (x: extension) (a: amount64)           (**r Address is [r1 + sign-or-zero-ext(r2) << a] *)
    | Aglobal (id: ident) (ofs: ptrofs)                   (**r Address is [global + offset] *)
    | Ainstack (ofs: ptrofs).                             (**r Address is [stack_pointer + offset] *)
     
Ici, on prendrait comme `get_alloc_class`:
   
     Ainstack -> 2
     Aglobal(ident) -> 2+ident
     tout le reste   -> 1

Ci-dessous, on identifie `Aindexed2` avec `(Aindexed2shift 0)`:

    Inductive address_mode: Type :=
    | Mindexed2shift (a: amount64)
    | Mindexed2ext (x: extension) (a: amount64) 
    | Mother

Bon, ici l'analyse d'alias ne prend pas en compte de manière très fine l'info `amount64`. 
**Peut-on faire autrement sans trop compliquer ?** En particulier, si r2=0, alors quelque soit l'amount, on obtient toujours la même adresse. 
Il semble donc difficile de discriminer en fonction de l'amount dans le cas général.

### Exemple sur kvx:

    Inductive addressing: Type :=
    | Aindexed2XS (scale : Z) : addressing (**r Address is [r1 + r2 << scale] *)
    | Aindexed2 : addressing (**r Address is [r1 + r2] *)
    | Aindexed: ptrofs -> addressing    (**r Address is [r1 + offset] *)
    | Aglobal: ident -> ptrofs -> addressing  (**r Address is global plus offset *)
    | Ainstack: ptrofs -> addressing.   (**r Address is [stack_pointer + offset] *)

Ici, on prendrait comme `get_alloc_class`:
   
     Ainstack -> 2
     Aglobal(ident) -> 2+ident
     tout le reste   -> 1

Le `address_mode` (On identifie `Aindexed2` à `(Aindexed2XS 0)`). Même pb avec le "scale" que sur aarch64 pour les histoires de "amount".

    Inductive address_mode: Type :=
    | Mindexed2XS (of scale: Z) 
    | Mother

    
### Exemple sur x86:

    Inductive addressing: Type :=
    | Aindexed: Z -> addressing       (**r Address is [r1 + offset] *)
    | Aindexed2: Z -> addressing      (**r Address is [r1 + r2 + offset] *)
    | Ascaled: Z -> Z -> addressing   (**r Address is [r1 * scale + offset] *)
    | Aindexed2scaled: Z -> Z -> addressing
                                    (**r Address is [r1 + r2 * scale + offset] *)
    | Aglobal: ident -> ptrofs -> addressing (**r Address is [symbol + offset] *)
    | Abased: ident -> ptrofs -> addressing  (**r Address is [symbol + offset + r1] *)
    | Abasedscaled: Z -> ident -> ptrofs -> addressing  (**r Address is [symbol + offset + r1 * scale] *)
    | Ainstack: ptrofs -> addressing. (**r Address is [stack_pointer + offset] *)

Ici, on prendrait comme `get_alloc_class`:
   
     Ainstack -> 2
     Aglobal(ident),Abased(ident),Abasedscaled(ident) -> 2+ident
     tout le reste   -> 1

Le `address_mode` indexé par le scale (on prend `scale = 1` pour les versions sans scale explicite).

    Inductive address_mode: Type :=
    | Default (scale:Z)
    | OneMoreRegister (scale:Z)
    
**Rem** le fait que certains offsets soient représentés par des `Z` contrairement aux autres archis pose un souci ici ?

### Discussion sur la représentation des `offset_tree`

Plusieurs difficultés à gérer:

* recouvrements d'offsets sur des chunks de tailles differentes (les écritures se chevauchent).
* la donnée accédée change de "valeur" si elle est lue avec un chunk
  différent de celui avec lequel elle a été écrite, [même sur des chunk de même taille](https://compcert.org/doc/html/compcert.common.Memdata.html#decode_encode_val).
  Ça ne concerne que l'opération de "load".
  
En prenant en compte [les contraintes d'alignement](https://compcert.org/doc/html/compcert.common.Memdata.html#align_chunk)
et de [taille](https://compcert.org/doc/html/compcert.common.Memdata.html#size_chunk),
on peut décider simplement des recouvrements possibles. Par exemple,
en 64 bits, une écriture `Mfloat64` (donc sur 8 octets) à l'adresse 28
recouvre un autre chunk de taille 8 aux adresses 32 et 24. En 32 bits,
c'est plus simple, un chunk de 4 octets ne peut pas recouvir un autre
chunk de 4 octets. Adresses impactées par `Mfloat64` à l'adresse 28: tous les octets entre les adresses 24 et 35 incluses.

Peut-on utiliser un PTree pour stocker le dictionnaire des
`offset_tree`, en utilisant une représentation des offsets sous forme
de positive, telle que les adresses potentiellement impactées soient
"voisines" dans l'arbre (par exemple, en parcourant le PTree en
commençant par les poids forts au lieu des poids faibles comme
actuellement) ??? On veut donc typiquement une opération dans le
dictionnaire qui retourne l'ensemble des données dans un intervalle
d'adresse (quand avant de mettre à jour un `offset_tree`, on regarde
les recouvrement potentiels qu'on enlève de l'arbre pour les insérer
dans le `list(offset_tree)`).  Et il faut convertir les offsets
négatifs en positive.

