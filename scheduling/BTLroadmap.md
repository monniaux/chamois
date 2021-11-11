# BTL Development Roadmap

BTL aims to be an IR dedicated to defensive certification of middle-end optimizations (before register allocation).
It provides a CFG of "loop-free" blocks, where each block is run in one step emitting at most a single observational event.
The "local" optimizations (i.e. preserving "locally" the semantics of such blocks) would be checked by symbolic execution with rewriting rules.
The main info required from oracles: a "dupmap" mapping block entries (and maybe strategies for controlling path explosion during symbolic execution -- see below).
Moreover, the "global" optimizations would require some invariants annotations at block entry (provided by oracles).

Examples of optimizations that we aim to support:

 - instruction scheduling
 - instruction rewritings (instruction selection)
 - branch duplication, "if-lifting" (e.g. side-exit moved up in "traces").
 - strength-reduction
 - SSA optimizations

We sketch below the various kinds of supported optimizations in development order...

Remark that we may port most of the current optimizations from RTL to BTL (even maybe, register allocation).
However, RTL will probably remain useful for "fine-tuned" duplication that crosses block boundaries (e.g. Duplicate module).

## Introduction

En gros la syntaxe d'un bloc BTL est définie par:

    Inductive iblock: Type :=
    | ... (* instructions basiques ou "finales" (call, return, goto, etc) *)
    | Bseq (b1 b2: iblock)  (* séquence de deux blocs *)
    | Bcond (cond:condition) (args:list reg) (ifso ifnot: iblock)  (* if-then-else *)

Le modèle de base de l'exécution symbolique représente un tel bloc par un état symbolique de type:

    Inductive sstate :=
    | Sfinal (sis: sistate) (sfv: sfval)
    | Scond (cond: condition) (args: list_sval) (ifso ifnot: sstate)
    | Sabort
    .

où `sistate` est un PPA (preconditioned parallel assignment) des registres et `sfval` représente un branchement (call, return, goto, etc).
    
Autrement dit, un état symbolique représente tous les chemins
d'exécution possibles par une sorte de gros BDD ayant sur les feuilles
un `Sfinal` (ou un `Sabort` s'il manque une instruction de branchement sur ce chemin).

## Block boundaries, branch duplication or factorization

Two possibility of branch duplications (e.g tail-duplication, loop unrolling, etc):

- during RTL -> BTL (while "building" BTL blocks)
- during BTL -> BTL. Typically, the "if-lifting" à la Justus could be performed/verified in a single pass here !

Branch factorization should also be possible in BTL -> RTL pass. Example: revert "loop-unrolling".

## Port of RTLpath optimizations to BTL

- Superblock scheduling + Port rewriting rules of RTLpath: **DONE**
- Justus's "poor man SSA" + if-lifting.
- Generalize superblock scheduling for a notion of "extended-blocks" such that each instruction of a block, except the block entry, has a single predecessor in the block. 

## Efficient comparison (guided by oracles) of "if-then-else" sequences.

Le pb est complexe. Comparer des expressions booleennes contenant juste des variables booleennes est déjà NP-complet, avec "explosion exponentielle" dans le pire cas.

Approche proposée: utiliser un mécanisme de vérification "simple", basée sur une comparaison par execution symbolique de "tous" les chemins d'execution (cf Intro ci-dessus).
Ça pète exponentiellement dans le pire cas: mais on pourra contrôler ce risque d'explosion par les oracles...

Ci-dessous, on liste quelques "techniques" de collaboration oracle/vérificateur pour contrôler l'explosion des chemins.
Idée: les conditions comportent une liste d'annotations qui permet le guidage du vérificateur par l'oracle.

**Remarque** déjà sur les superblocs, le test de simulation par
exécution symbolique est quadratique dans le pire cas. Si on a "n"
variables live sur les sorties et "m" sorties, la vérif est en
"n*m". En pratique, le nombre de sorties est limité, notamment à cause
des contraintes pour respecter la structure de superblocs. En RTLpath,
malgré ce coût quadratique théorique dans le pire cas, en pratique, le
vérificateur passe bien à l'échelle sur nos benchmarks.

### Contrôle des "joins internes" dans le bloc. 

Si dans le bloc, toute condition a au plus un "predecesseur" (au sens
du CFG RTL) dans le bloc: alors le nombre de "chemins sémantiques"
(explorés par l'exécution symbolique) est identique au nombre de
"branches syntaxiques" (présents dans le code). Une façon simple de
contrôler l'explosion de l'exécution symbolique est de fabriquer (avec
les oracles) des blocs avec un nombre borné (petit) de "joins
internes".

**Exemple d'application: généralisation des superblocks**

On considère le bloc BTL ci-dessous (où les `i*` sont des séquences d'instructions basiques sans branchement):
   
    i0;
    if (c1) { i1 } else { i1'; goto pc1 }
    if (c2) { i2; goto pc2 } else { i2' }
    if (c3} { i3; goto pc3 } else { i3'; goto pc3' }

Sur un tel bloc, il n'y a aucun "join interne" (l'exécution symbolique est donc linéaire et le test de simulation quadratique).
Mais représenter en RTLpath un tel bloc nécessite au moins 4 blocks (1 superbloc et 3 basic-blocs):

    i0; c1; i1; c2; i2'; i3'; goto pc3'
    i1'; goto pc1 
    i2; goto pc2
    i3; goto pc3

La vérification BTL sur le gros bloc ne prendra à priori pas plus de
temps que la vérification RTLpath cumulée des 4 "petits" blocs. Mais
la vérification BTL sera plus *puissante*, puisque que quand on va
vérifier les chemins d'exécutions correspondant à ceux des 3
basic-blocs, on aura le `i0` en plus dans l'état symbolique (i.e. un
"contexte d'exécution" plus précis).

**Autre exemple d'application: le if-lifting à la Justus**

Le superblock suivant:
    
    y1 = e1(x)
    x = e2(a)
    y2 = e3(x)
    if (c[x]) { goto pc  } else { i4; goto pc' }
     
peut être directement montré équivalent à

    x' = e2(a)   // x' un registre "frais" (pas dans les "liveout")
    if (c[x']) { 
        y1 = e1(x);
        x = x';
        y2 = e3(x);
        goto pc
    } else {
        y1 = e1(x);
        x = x';
        y2 = e3(x);
        i4; 
        goto pc'
    }
   
Ici, la duplication de branche a donc lieu en BTL.

L'exécution symbolique de ces deux blocs va produire deux BDD comparables (avec comparaison des feuilles modulo liveness).

### Comparaison des BDD (modulo réordonnancement des conditions ?)

On peut avoir envie de montrer que les deux blocs ci-dessous sont équivalents (si les dépendences sur les variables le permettent):

    if (c1) { i1 } else { i1' }
    if (c2) { i2 } else { i2' }
    
et

    if (c2) { i2 } else { i2' }
    if (c1) { i1 } else { i1' }

Ça revient (en gros) à comparer les BDD:
   
    if (c1) { if (c2) {i1;i2} else {i1;i2'} } else { if (c2) {i1';i2} else {i1';i2'} }

et 

    if (c2) { if (c1) {i2;i1} else {i2;i1'} } else { if (c1) {i2';i1} else {i2';i1'} }

Pour gérer ça, on peut faire des "Ordered BDD": l'oracle du **bloc
transformé** annote (certaines) conditions avec des numéros de façon à
ce l'exécution symbolique du bloc transformé produise un "BDD" qui
correspond à celui du bloc d'origine (cf. "Principe"
ci-dessous). Cependant, il semble difficile d'appliquer complètement
les techniques de mémoïsation des BDD ayant des booléens sur les
feuilles.  Car ici on veut effectuer une comparaison sur des feuilles
2 à 2 qui n'est pas une égalité, mais une inclusion !

**Principe du réordonnancement de BDD:** l'exécution symbolique du **bloc transformé** réordonne le BDD de
façon à respecter la numérotation: un pére doit avoir un numéro inférieur à
chacun de ses fils (en l'absence de numéro, on ignore les contraintes
de numérotation entre ce noeud est ses voisins). Exemple ci-dessous
avec trois conditions distinctes (pour order c1 < c2 < c3):

    if (c3) { if (c1) {f1} else {f1'} } else { if (c2} {f2} else {f2'} } 
    
est réordonné en

    if (c1) { if (c2) { if (c3) {f1} else {f2} } else { if (c3) {f1} else {f2'} } } 
       else { if (c2) { if (c3) {f1'} else {f2} } else { if (c3) {f1'} else {f2'} } }

**rem:** on ajoute ici un undefined behavior potentiel à cause l'execution de c2 quand c3 est vrai. 
Mais si le **bloc d'origine** est simulé par cet état symbolique réordonné, c'est correct. 
Le bloc transformé a juste supprimé un test inutile...

Bon, à voir si le principe ci-dessus est vraiment utile dans toute sa
généralité. Pour simplifier, on peut aussi restreindre le
réordonnancement du BDD aux cas où il n'y a pas de test redondant
inséré (comme dans l'exemple initial).

**Version simplifiée: comparaison des BDD sans réordonnancement des conditions**

Dans un premier temps (jusqu'à ce qu'on trouve une optimisation où ça pourrait être utile): pas de réordonnacement des BDD.
On autorise juste le BDD du bloc transformé à supprimer des conditions par rapport au bloc d'origine.
Autrement dit, dans la comparaison récursive de `{if (c) BDD1 BDD2}` avec `{if (c') BDD1' BDD2}'`:

- soit `c=c'` et on compare récursivement `BDD1` avec `BDD1'` et `BDD2` avec `BDD2'`.
- soit `c<>c'` et  on compare récursivement `BDD1` et `BDD2` avec `{if (c') BDD1' BDD2'}`

Ce deuxième cas correspond au fait que le test sur `c` dans le bloc d'origine était inutile!

### Propagation de valeurs symbolique de conditions (et élimination de condition) pendant l'execution symbolique

L'exécution symbolique se propageant en "avant", on peut propager les valeurs des conditions symboliques, qu'on peut utiliser pour éliminer des conditions redondantes 
(et donc limiter l'explosion du nombre de chemin).

Pour rendre ce mécanisme efficace et puissant, on peut guider ce mécanisme de propagation/élimination avec des annotations introduites par les oracles.

- une annotation "bind_to x" qui indique de mémoriser la valeur (soit "true" soit "false" suivant la branche) de la condition symbolique avec le nom "x"
- une annotation "eval_to b proof" qui indique que la condition s'évalue sur la constante "b", ce qui est prouvable avec la preuve "proof".

Ici on peut imaginer un langage plus ou moins compliqué pour prouver l'évaluation des conditions. La version la plus simple:

- "eq(x)"  dit simplement que la condition symbolique est syntaxiquement égale celle appelée "x".
- "eqnot(x)" dit que c'est la négation.

Dans le cas général, on peut introduire tout un système de réécriture pour éliminer les conditions.

En fait, il serait sans doute intéressant de mettre en place un
"système de réécriture guidé par oracle" pour toutes les instructions
BTL.  Ça permet de concilier "puissance" de l'exécution symbolique et
"efficacité". L'exécution symbolique va pouvoir éventuellement faire
des réécritures compliquées, mais uniquement quand c'est nécessaire.

**Exemple: une "if-conversion" généralisée**
On aimerait montrer que le bloc d'origine:

    if (c) {
        x1 = e1
        x2 = e2
        y = e
        x3 = e3
    } else {
        x3 = e3'
        z = e'
        x1 = e1'
        x2 = e2'
    }
    
est simulable par le bloc transformé:

    x1 = (c?e1:e1')
    x2 = (c?e2:e2')
    x3 = (c?e3:e3')
    if (c) { y = e } else { z = e' }

une solution: ajouter une régle de réécriture `x = (c?e:e')` en `if (c) { x=e } else {x=e'}` 
(attention, ce n'est pas une règle de réécriture sur les valeurs
symboliques, mais sur du code BTL lui-même, avant l'exécution
symbolique de ce code).

L'exécution symbolique ouvre alors deux branches `c=true` et
`c=false` sur `x1 = (c?e1:e1')`, puis la propagation/élimination de la
condition symbolique `c` simplifie les conditionnelles sur `x2`, `x3` et `y`/`z`.
Au final, on obtient deux BDD identiques sur cet exemple (sans explosion combinatoire).

**Rem** les mécanismes de propagation/réécritures décrits ci-dessus peuvent être aussi très utile pour la simulation symbolique modulo invariants (cf. ci-dessous) !


## Symbolic Invariants at block entry

Extends the symbolic simulation test to support "gluing" invariants at block entry, including global renaming of registers. 
Case-study: support of loop invariant code motion, and strength-reduction.

### THÉORIE (EN COURS DE DEV):

- Un invariant de collage est une affectation parallèle de valeurs symboliques du source dans les variables de la cible. 
  Par exemple, l'invariant `x := y*y` à l'entrée d'un bloc veut dire que la variable `x` du bloc cible vaut la valeur symbolique `y*y` interprétée dans le bloc source.
- La vérif de liveness est intégrée à l'exécution symbolique, pendant celle du bloc cible: les variables live sont celles affectées par l'invariant d'entrée.
  Autrement dit, l'info de liveness usuelle correspond juste à invariant trivial `x:=x` (mais il faut bien mettre celles qui sont nécessaires, sinon la vérif échoue).
- Le point d'entrée de la fonction ne pourra contenir qu'un invariant de liveness (sur les paramètres de la fonction).
- Une opération trappante dans un invariant ne peut pas échouer au
  point considéré: elle doit correspondre à une opération déjà
  effectuée dans l'exécution du source, qui a été mémorisée. 
- L'invariant derrière un call ou un builtin ne pourra pas contraindre la mémoire (pas de `load`), 
  et ne pourra contraindre le résultat du call ou du builtin que sous la forme d'un invariant de liveness `r:=r`.
  (On ne peut donc pas renommer le résultat d'un call ou d'un builtin).
  
Rem: on ne peut donc "anticiper" sur les calculs trappants qu'en
combinant la verif d'invariant avec des techniques de
duplication/factorisation de code (voir ci-dessous).

Si `I` est l'invariant de collage d'entrée, `J` celui de sortie.
Si `S` est le bloc source et `T` le bloc cible.
La vérification consiste à vérifier la simulation des exécutions symboliques `S; J =>_dom(J) I; T` 
où `=>_E` est une relation `plus de trap (à gauche qu'à droite) + égalité sur les variables de E` (`E` est donc l'ensemble des variables live dans la cible).


### LOOP INVARIANT CODE MOTION without useless duplications

Par rapport à l'approche actuelle (Duplicate + CSE3), BTL apporte deux améliorations:

- une passe de **factorisation** de code lors de BTL -> RTL, réalisée avec le *même* vérificateur que la passe de duplication RTL -> BTL.
- on utilise notre vérificateur de simulation générique (et donc on
  peut potentiellement combiner avec ses autres features, comme
  l'analyse de liveness, la réécriture...)

#### Exemple de base

On considère le code RTL d'entrée:

    // entry = loop
    loop:
           if z > 1000 goto exit
           x = y*y
           z = z + x
           goto loop
    exit: // live variables: z, y.  (x dead!)

Pour montrer le LICM, il suffit d'insérer un bloc réduit à Inop avant la boucle.
C'est ce Inop qui va être simulé par le code déplacé.

Le BTL suivant:

    entry: goto loop
    loop:
            if z > 1000
            then:
                goto exit
            else:
                x = y*y
                z = z + x
                goto loop
    exit:

est directement simulé par:

    entry: { y:=y | z := z } 
            x = y*y
            goto loop
    loop: { y:=y | z := z | x := y*y }
            if z > 1000
            then:
                goto exit
            else:
                z = z + x
                goto loop
    exit: { y:=y | z := z }

   
#### Variation: LICM d'un calcul trappant.
 
Ci-dessus, si `x` est live dans `exit`, on peut appliquer (pendant CSE)
un renommage avec une variable pas live: ça élimine le pb...
    
Par contre, si au lieu de `x = y*y`, on a une opération qui trappe
potentiellement comme `x = y[5]`, c'est plus compliqué.  Pour s'en
sortir, il faut passer par des phases de déroulement et factorisation
de boucle lors du passage RTL<->BTL.

On considère le code RTL d'entrée:

    // entry = loop
    loop:
           if z > 1000 goto exit
           x = y[5]
           z = z + x
           goto loop
    exit: // live variables: z, y, x


(1) Sélection du code BTL, après déroulage de la 1ère itération de la boucle et loop-rotate.
   **Vérificateur** RTL <-> BTL.

    // entry = iter1
    iter1:
            if z > 1000
            then:
                goto exit
            else:
                x = y[5]
                z = z + x
                if z > 1000
                then:
                  goto exit
                else:
                  goto loop
    loop:
            x = y[5]
            z = z + x
            if z > 1000
            then:
                goto exit
            else:
                goto loop
    exit:
 

(2) BTL après CSE.
   **Vérificateur** Block simulation modulo Gluing Invariants. (GI)

    // entry = iter1
    iter1: // GI: { y:=y | z := z } 
            if z > 1000
            then:
                goto exit
            else:
                x = y[5]
                z = z + x
                if z > 1000
                then:
                   goto exit
                else:
                   goto loop
    loop: // GI: { y:=y | z := z | x := y[5] }
            z = z + x
            if z > 1000
            then:
                goto exit
            else:
                goto loop
    exit: // GI: { y:=y | z := z | x := x}


(3) Le code RTL après factorisation de la première itération est:

    // entry = iter1
    iter1:
            if z > 1000 goto exit
            x = y[5]
            goto loop
    loop:
            z = z + x
            if z > 1000 goto exit
            goto loop
    exit:

(REM: en principe la linearisation vers Linear s'occupera d'inverser la condition, non ?)

### EXAMPLE OF STRENGTH REDUCTION

On veut passer du code C1:

    init: // inputs: int *t,  int n, int s 
    int i=0;
    loop: 
        if (i >= n) goto exit;
        s += t[i];
        i += 1;
        goto loop;
    exit: // inputs: int *t,  int s
    
au code C2 (annoté avec les invariants de collage):

    init: // { t := t | n := n | s := s }
    int *ti = t;
    int *tn = t+n;
    loop: // { t := t | s := s | ti := t+i | tn := t+n }
        if (ti >= tn) goto exit;
        s += *ti;
        ti += 1; // i.e. sizeof(int)
        goto loop;
    exit; // { t := t | s := s }

REM: la transfo ci-dessus n'est sans doute pas complètement valide, car l'arithmétique de pointeur introduit des undefined behavior.
Pour éviter le pb, il faut dérouler déroulement de la première itération + loop-rotate. cf exemple du LICM ci-dessus.


### Généralisation avec des invariants d'histoire (ou "history invariants").

Les invariants ci-dessus permettent d'anticiper des calculs
non-trappants (pour les factoriser), de mémoriser des calculs
trappants effectués, et d'éliminer du code mort.  Par contre, en
l'état, ils ne permettent pas de mémoriser qu'une certaine variable du
source a une certaine valeur ce qui est une grosse limitation pour
certaines transformation de CSE (voir exemple 1 ci-dessous).

Une solution est d'ajouter des invariants d'histoire (en plus des
invariants de collage).  Les invariants d'histoire portent uniquement
sur des variables du source, et sont exécutées dans une phase
préliminaire des deux exécutions symboliques (pour partager un
"contexte histoire" commun). Leur rôle d'un invariant d'histoire est
de rejouer un résumé du passé de l'exécution du source...  En sortie,
la validité des invariants d'histoire est vérifiée de manière
indépendante des invariants de collage...

Autrement dit, si l'invariant d'entrée est un couple `(HI;GI)` et celui de sortie
est `(HJ;GJ)`, on devrait vérifier qqchose comme:

1. Vérif de l'invariant d'histoire `HJ`:

        (HI; S) =>_dom(HJ) HJ

La comparaison modulo liveness se fait sur les variables de HJ ?
(ce qui reviendrait à dire qu'il n'y a pas de condition de liveness ici
car côté exécution symbolique du source, tout est live).

2. Vérif de l'invariant de collage `GJ`:

        (HI; S; GJ) =>_dom(GJ) (HI; GI)_dom(GI); T

L'analyse de liveness dans l'exécution symbolique côté cible
considère que les variables de `HI` ne sont vivantes que dans
l'exécution de `GI`, (sauf si elles ont été redéfinies dans `GI`).
La comparaison modulo liveness se fait sur les variables de `GJ`.

Exemple 1:

    A: 
        goto Loop
    Loop:
        x = y*y
        if z > 100 goto B
        z = z+x
        goto Loop
    B:
        y = x+y*y   // ici: un CSE malin se souvient que x et y*y sont la même chose !
        z = z+y
        goto C
    C: // variables lives: x, y, z

est simulé par
    
    A: // { y := y | z := z }
        x0 = y * y
        goto Loop
    Loop:  // { x0 := y*y | y := y | z := z }
        if z > 100 goto B
        z = z+x0
        goto Loop
    B:  // history { x := y*y }; { x0 := x | z:=z }
        y = x0+x0
        z = z+y
        goto C
    C: // history { x := y*y }; { x0 := x | y:=y | z := z }

Ci-dessus j'ai renommé le `x` du source en `x0` dans la cible, mais ce
n'est pas obligatoire (c'est juste pour montrer qu'un tel renommage
est possible, et qu'il clarifie la preuve de raffinement).

Exemple 2

    A: 
        goto Loop
    Loop:
        x = y*y  // calcul inutile quand on est dans la boucle - on peut retarder ce calcul dans B.
        if z > 100 goto B
        x = y+1
        z = z+x
        goto Loop
    B:
        y = x+y*y
        z = z+y
        goto C
    C: // variables lives: x, y, z

est simulé par

    A: 
        x=y+1
        goto Loop
    Loop:  // { x:=y+1 | y := y | z := z }
        if z > 100 goto B
        z = z+x
        goto Loop
    B:  // history { x := y*y }; { y:=y | z:=z }
        p = y*y 
        y = p+p
        z = z+y
    C: // { y:=y | z:=z | p := x }

Rem: ci-dessus, j'ai utilisé `p` (comme prophécie), mais on
aurait pu tout aussi bien réutiliser `x` (c'était juste pour clarifier).

Cet exemple suggère que les invariants d'histoire (côté source) peuvent être interprétés comme des prophécies (côté cible) !
cf. les prophécies de [The existence of refinement mappings](https://www.sciencedirect.com/science/article/pii/030439759190224P) de Abadi and Lamport (TCS'91).

### Traps dans les GI et invariants d'histoire

On veut montrer que l'entrée suivante:

    A: 
        x = y[5]; goto B
    B: 
        z = 1; goto C
    C: 
        t = y[5]; ...
    
est simulée par:

    A: // { y := y }
        x = y[5]; goto B
    B: // { x := y[5] | y := y }
        z = 1; goto C
    C: // { x := y[5] | y := y | z := z }
        t = x; ...
        
Cette preuve n'est pas acceptée par la première version de notre théorie, car lors de l'exécution symbolique du source B, le `x := y[5]` est considéré comme trappant
En effet, dans cette première version, notre test de simulation `S; GJ =>_dom(GJ) GI; T` doit en fait aussi verifier `ok(S) => ok(GJ)` pour être correct.

Une solution pour accepter l'exemple ci-dessus est de généraliser le test  `ok(GI); S; GJ =>_dom(GJ) GI; T` en vérifiant aussi `ok(GI);S => ok(GJ)`.

En présence des invariants d'histoire, on peut donc voir conceptuellement le `ok(GI)` comme une part "implicite" de l'invariant d'histoire
(ce qui est cohérent, avec l'idée que `ok(GI)` mémorise que les calculs trappant de  `GI` n'ont pas échoué).


1. Vérif de l'invariant d'histoire:

        (HI; ok(GI); S)  =>_dom(HJ)  HJ; ok(GJ)

(pas vraiment de condition de liveness ici).

2. Vérif de l'invariant de collage:

        (HI; ok(GI); S; GJ)  =>_dom(GJ)  (HI; GI)_dom(GI); T 
        
### Représentation compacte (séquentielle) des invariants

Potentiellement, nos invariants (de collage ou d'histoire) risquent de contenir de nombreuses sous-expressions communes.
Exemple:

    { x:=y[5]+z | z:=y[5]+x | t := t }

Pour répresenter ces invariants de manière compacte, on les encode dans des séquences d'affectation, au lieu d'une affectations en parallèle 
(l'affectation parallèle sera reconstruite par exécution des invariants). 
On introduit l'opérateur `Old` de AbstractBasicBlocks dans les valeurs symboliques (mais celui-ci ne sera utilisé que pour "exécuter" la représentation "compacte" des invariants lors de l'exécution symbolique). Par exemple, on peut coder l'invariant ci-dessus dans une sequence `list (reg * sval)` terminée par ensemble de variables "outputs" avec

    a := y[5]; x:=a+Old(z); z:=a+Old(x); output: {x,z,t}

On peut ainsi introduire des variables temporaires pour factoriser la construction des valeurs symboliques, qui sont détruites à la fin.
Rem: par convention, les contraintes de liveness "pures" n'apparaissent pas dans la liste d'affectations.
Un invariant de liveness pur est donc codé juste par un ensemble d'outputs.

Au niveau oracle, ça semble assez simple de construire une telle séquence en partant d'une représentation déjà hash-consée des invariants (e.g. on introduit une variable par sous-terme partagé).

Pour calculer les conditions du type `clobbered_compat` (sur les
invariants en sortie d'un call ou d'un builtin), on fait un précalcul
initial sur l'ensemble des invariants (avant le test de simulation
bloc par bloc). 

Coût dans le pire cas du précalcul: quadratique dans le pire cas (en fonction de la taille des invariants).
Coût du test `clobbered_compat` : quasi-constant (borné par la taille des variables).

Exemple de pire cas:

    x1 := x0+y1+x0
    x2 := x1+y2+x1
    x3 := x2+y3+x2
    x4 := x3+y4+x3
    ...
    
Si on expanse sous forme d'affectations parallèles: l'analyse de l'arbre obtenu est exponentielle
(ce qu'on évite donc de faire !).

Dans notre précalcul, le coût du calcul de l'ensemble des inputs
(i.e. `{x0,y1,y2,y3,y4, ...}`) est quadratique (le coût de l'union des
inputs sur chaque affectation est linéaire en fonction de l'ensemble
de variables sous-jacent).

### Règles de réécriture

L'interaction des règles de réécriture avec les invariants n'est pas encore très claire. Deux pistes:

1. Il est sans doute préférable de paramétrer BlockSimulation par le
système de réécriture (à part certaines qu'on peut fixer en dure,
comme les loads non-trappants).  Rem: en pratique, le système de
réécriture n'est introduit que dans BTL_SEimpl (mais la dépendance
remonte à BlockSimulation, car l'implem du test de simulation
symbolique aura donc le système de réécriture en paramètre).

2. Les régles de réécriture doivent-elles être appliquées à l'exécution symbolique des invariants ? 
Ça semble cohérent de faire ça (un système de réécriture est juste un façon de ramener une relation d'équivalence entre termes à de l'égalité syntaxique: il semble donc logique d'appliquer la relation d'équivalence aussi dans les invariants, sinon, ça risque de donner un résultat bizarre !)
Avec la représentation séquentielle des invariants, ça semble assez simple. 
Finalement, on fait la même chose que pour l'exécution symbolique du BTL (mais sur une séquence d'affectations symboliques au lieu d'une séquence d'affections concrète). 


### AUTRES GENERALISATIONS (What comes next ?)

Est-ce qu'il ne faut pas envisager une combinaison "execution symbolique + value analysis" ? La value analysis pourrait se faire directement sur la sémantique symbolique (car on sait que la sémantique symbolique est équivalente à la sémantique concrète). On pourrait donc faire l'abstraction en sortie de l'exécution symbolique, avec un mécanisme de mémoïsation (pour éviter les calculs redondants dus à la duplication de termes dans l'état symbolique). Intérêts: la value analysis ne se ferait que sur les registres live + on passerait d'invariants purement symboliques à des invariants combinant valeurs symboliques et valeurs abstraites.

Il faut bien sûr que l'abstraction des états symboliques satisfasse la propriété usuelle: la simulation des états abstraits implique celle des états concrets (qui seraient ici les états symboliques).

En pratique, une telle value analysis pourraient servir à montrer que certains calculs ne trappent pas (e.g. on peut donc les anticiper tranquillement), ou à identifier des termes (e.g. analyse d'alias.

## Support of SSA-optimizations

Minimum feature: extends BTL with "register renamings" at exits. This should enable to represent SSA-forms in BTL IR, more or less like in MLIR.

Maximum feature: add also a basic instruction that performs parallel renaming of registers. 
This simple feature would help to represent a very general notion of "partial SSA forms": since they could appear in the middle of a block.

In both case, such register renamings would be forbidden in BTL<->RTL matching (SSA-optimizations could only happen within BTL passes).

## Alias analysis in the symbolic simulation

A REGARDER [papier pointé par Justus](https://vbpf.github.io/assets/prevail-paper.pdf) 
