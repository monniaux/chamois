# Qq idées en vrac pour incorporer une analyse d'alias (locale à chaque bloc pour l'instant) dans l'exécution symbolique

On peut probablement affiner le modèle mémoire de l'exécution
symbolique pour intégrer une analyse d'alias (ça fait un joli sujet de thèse !).

Au lieu de représenter la mémoire symbolique comme une séquence de stores "atomiques"

    smem ::= list ((chunk:memory_chunk), (addr:addressing), (args:list_sval), (srce: sval))

On la représenterait comme une séquence de stores "parallèles" (ie. indépendants/disjoints/commutables).

    smem ::= list (para_store) 

    para_store ::= alloc_class |-> list_sval*address_mode*list(offset_tree)        // PTree(list_val * address_mode * list(offset_tree)
    
    offset_tree ::= offset |-> memory_chunk * sval                                 // PTree(memory_chunk * sval)

Et en se basant sur trois fonctions pour décomposer le `addressing` (dépendantes de l'archi):

    get_alloc_class: addressing -> positive       (* alloc_class = positive *)
    get_address_mode: addressing -> address_mode
    get_offset: addressing -> positive            (* offset = positive *)
    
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

A l'intérieur d'un `alloc_class` donné, on ne sait garantir le caractère disjoint des accès mémoires que sur un couple `(list_sval, address_mode)` fixé.
Par contre, on peut distinguer les accès en fonction de `l'offset` et du `memory_chunk`. On conserve de tels accès disjoints dans un `offset_tree`.
La `list(offset_tree)` prend en compte le fait qu'on peut avoir des écritures qui se recouvrent (en fonction des `memory_chunk`): 
elle garde dans ce cas l'ordre séquentiel des écritures.
Les offset sont donc ramenés à des positive par translation additive (pour que le caractère consécutif soit préservé). 
Soit MIN est l'offset négatif minimal (dépendant de l'architecture), la translation est donc de 1-MIN.

### Exemple sur riscV:

    Inductive addressing: Type :=
    | Aindexed: ptrofs -> addressing    (**r Address is [r1 + offset] *)
    | Aglobal: ident -> ptrofs -> addressing  (**r Address is global plus offset *)
    | Ainstack: ptrofs -> addressing.   (**r Address is [stack_pointer + offset] *)

Ici, on peut prendre comme `get_alloc_class`:
   
     Aindexed -> 1
     Ainstack -> 2
     Aglobal(ident) -> 2+ident
     
Le type `address_mode` est juste `unit`. Le `get_offset` retourne les `ptrofs` convertis en positive (par la technique de translation décrite ci-dessus).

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
**Peut-on faire autrement sans trop compliquer ?**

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

Le `address_mode` (On identifie `Aindexed2` à `(Aindexed2XS 0)`).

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
