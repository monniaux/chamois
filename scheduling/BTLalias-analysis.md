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


Voilà une idée de structure de données (ici en `ocaml`) pour les
`offset_tree` dans lesquels les offsets sont des listes de bits de
taille fixe, avec poids forts en tête. En un seul parcours de l'arbre,
on peut extraire un sous-ensemble dont les offsets sont inclus dans un
certain range (opération `get_range`). On pourrait facilement aussi
retourner le complémentaire (qui ferait donc l'opération d'effacer un
tel sous ensemble).


    (* radix-tree by list of bits encoding of non-overlapping offsets *)
    type 'a offsetTree =
      Empty
    | Single of 'a
    | Sum of 'a offsetTree * 'a offsetTree;; 

    let rec get key ot =
      match key, ot with
      | [], Single x -> x
      | (b::k'), Sum(l, r) ->
         if not b then get k' l else get k' r
      | _ -> raise Not_found;;

    let rec add key x ot = 
      match key, ot with
      | [], Empty -> Single x
      | (b::k'), Empty ->
         if not b
         then Sum (add k' x Empty, Empty)
         else Sum (Empty, add k' x Empty)
      | (b::k'), Sum(l, r) ->
         if not b
         then Sum (add k' x l, r)
         else Sum (l, add k' x r)
      | _ -> failwith "incoherent (key,ot)"
    ;;

    let smartSum ot1 ot2 =
      match ot1, ot2 with
      | Empty, Empty -> Empty
      | _, _ -> Sum(ot1, ot2);;

    let rec get_up key ot =
      match key, ot with
      | [], Single x -> ot
      | (b::k'), Sum(l, r) ->
         if not b then smartSum(get_up k' l) r else smartSum Empty (get_up k' r)
      | _ -> Empty;;
      
    let rec get_down key ot =
      match key, ot with
      | [], Single x -> ot
      | (b::k'), Sum(l, r) ->
         if not b then smartSum(get_down k' l) Empty else smartSum l (get_down k' r) 
      | _ -> Empty;;

    let rec get_range down up ot =
      match down, up, ot with
      | [], [], Single x -> ot
      | b1::k1, b2::k2, Sum(l,r) ->
         if b1 > b2 then
           Empty (* up < down *)
         else if not b2 then
           smartSum (get_range k1 k2 l) Empty
         else if b1 then
           smartSum Empty (get_range k1 k2 r)
         else
           smartSum (get_up k1 l) (get_down k2 r)
      | _ -> Empty;;

    (** tests *)

    (* binary encoding of "x" on "n" bits, most significant bit first *) 
    let bits n0 x0: bool list =
      let rec bits_rec n x acc =
        if n=0 then (
          if (x<>0) then (failwith (Printf.sprintf "%d not on %d bits" x0 n0));
          acc
        ) else
          bits_rec (n-1) (x/2) (((x mod 2)=1)::acc)  
      in bits_rec n0 x0 [];;


    let get5 k = get (bits 5 k);;
    let add5 k = add (bits 5 k) (string_of_int k);;
    let getu5 k = get_up (bits 5 k);;
    let getd5 k = get_down (bits 5 k);;
    let getr5 k1 k2 = get_range (bits 5 k1) (bits 5 k2);;

    let t = ref Empty;;
    for i=0 to 10 do
      t := add5 (2*i+5) !t;
    done;;
    let t = add5 26 (add5 14 (add5 6 (add5 10 !t)));;

    getd5 21 (getu5 11 t);;
    getu5 11 (getd5 21 t);;
    getu5 21 (getd5 11 t);;
    getr5 11 21 t;;
    getr5 21 11 t;;

