# Formally Verified Optimizations of Memcopy

## Objectifs 

1. Réduire la TCB sur le builtin memcopy (suite à des bugs malencontreux): faire une partie des expansions dans le code prouvé plutôt que dans la TCB.
Au niveau de l'assembleur formalisé: au lieu du builtin, spécifier un jeu de macro-instructions memcopy "élémentaires", spécialisées sur les alignements supportés réalisable par la target.
Ces instructions seront expansés dans l'assembleur cible par du code de la TCB qui doit rester extrèmement simple - sans disjonction de cas complexe.
Un autre aspect pour réduire la TCB: ces macros-instructions Asm/Asmblockgen prendront explicitement en paramètre les registres scratch auxiliaires dont elles ont besoin (plutôt qu'implicitement comme actuellement). Ça minimisera les risques d'incohérences entre la spécification en Coq et l'implémentation dans Asmexpand/TargetPrinter. Par exemple, si on veut changer de registre scratch: on sera obligé de le faire au niveau Coq pour que ça change l'implem. On ne pourra pas juste changer de registre scratch dans l'implem sans modifier le Coq.

2. Optimiser pour réduire la taille du code généré et ses temps d'exécution. En amont de l'assembleur (avant l'allocation de registre), le backend du compiler se chargera de découper les "gros" memcopy en "petits" via des boucles.
Avant cette opération **d'éclatement** des "gros" memcopy, il est bien de **fusionner/réaligner** ces memcopy autant que possible pour réduire la taille du code, et minimiser en particulier le nombre de ces boucles. 
La fusion de plusieurs memcopy de faible alignement en un seul de plus gros alignement réduira aussi la taille du code, et améliorera les performance.

## Difficultés de l'optimisation

- Avant de **fusionner**, il est intéressant de **réordonner** les memcopy par du réordonnancement d'instructions. C'est une tâche assez complexe à priori: il serait commode d'avoir une analyse d'alias qui permettent d'échanger (si possible) les memcopy avec les load/store.

- En fusionnant des memcopy, on peut se retrouver dans une situation où la tranche d'adresse à écrire recouvre partiellement la tranche d'adresse à lire. Avec le memcopy de CompCert, c'est tout simplement interdit: un undefined behavior, conformément à la spec de `memcpy` en C. Alors que moralement, on peut effectuer la copie par un parcours selon les adresses croissantes ou décroissantes en fonction de la position respectives des deux tranches d'adresses. C'est ce que fait l'implémentation du `memmove` de la bibliothèque C.

Par exemple, on peut donc avoir la situation suivante représentée en 2 dimensions, où l'axe de gauche à droite représente les adresses croissantes et l'axe de haut en bas représente l'ordre d'exécution séquentiel du programme.

    memcpy1:
        src1:     ]---[
        dst1:           ]---[

    memcpy2:
        src2: ]----[
        dst2:       ]----[

Ici, la "fusion par ordre croissant d'adresse" (= de gauche à droite) ne serait pas correcte: ça revient à inverser l'ordre des copies qui crée un écrasement d'une partie la fin valeurs des src1 avec le début de celle de src2. Ici, memmove choisirait de faire la copie par ordre décroissant d'adresse de façon à préserver les valeurs de src avant leur copie dans dst.

    memmove:
        src: ]-------[
        dst:       ]------[

Remarquons que si `sz=al`, la condition de non-recouvrement du `memcpy` est de toute façon vraie: on parle de `memcpy` atomique. 

- En toute généralité, la décision du `memmove` d'aller en avant ou en arrière, basée sur une comparaison de pointeurs, n'est pas préservée par les injections mémoires (e.g. qui fusionnent des blocs disjoints). Mais on peut se restreindre au cas de la comparaison de pointeurs dans le même bloc qui elle est préservée. Le cas concerné en pratique, c'est typiquement une copie de la pile dans la pile: on a directement d'offset par rapport au début de bloc dans le builtin_arg (ou plus généralement par ValueAnalysis).

## Architecture du compilo

1. Une passe de **réordonnancement/fusion** aura lieu en BTL par validation symbolique, avec des oracles spécifiques. On introduit pour cela une instruction basique Bmemcpy en BTL. La conversion du builtin RTL en instruction basique BTL se fait au moment de la sélection des blocs. Dans l'exécution symbolique on introduit une valeur symbolique Smemcpy très similaire à un Sstore. Il y a aussi une clause symbolique pour représenter l'échec des memcopy (cette condition ne dépend sémantiquement que de la mémoire d'entrée du bloc et pas de la valeur courante - point cruciale pour échanger les memcpy avec les store et échanger les memcpy entre eux). On généralise le système d'annotations prévus pour réordonner store. Il faudra  écrire un oracle de réordonnancement des memcpy.
*Avantage:* on exploite l'infrastructure existante combinant value_analysis et exécution symbolique. Concrètement, l'oracle aura indiqué les memcpys fusionnés dans un champ "ghost" pour l'exécution symbolique: pour comparer la mémoire symbolique à celle du bloc d'origine, celle-ci rééclatent alors les memcpys et les réordonnent dans l'ordre de départ.

2. On peut faire une passe **réalignement/éclatement** des memcpys en mempcys élémentaires, via une chaîne RTL->BTL->BTL->RTL, avec pour simplifier une sorte de traduction BTL -> BTL adhoc, la translation validation RTL<->BTL étant faite avec le vérificateur existant. L'oracle RTL->BTL fait des basic-blocs adhoc, avec deux types de basic-blocs, celui sans memcpy, et celui avec une séquence de memcpy à expanser tous ensemble, en introduisant si besoin une boucle, et en visant d'exploiter au maximum des registres post-incrémentables ou pré-décrémentables.
*NB:* le réalignement d'un memcpy produira une séquence gloutonne de memcpys alignés sur 8, 4, 2, 1. On infère des bons alignements avec les offsets absolus donnés par la value analysis (cf. passe `Constprop`). Il faudra aussi essayer de conserver les informations d'alignement du merge.

3. La traduction des builtins memcpy élémentaires dans les macros-instructions se fera dans une séquence de passe: Mach -> Machblock -> Asmblock. Comme en BTL, on introduit en Machblock une instruction basique effectuant le memcpy. La sélection de cette instruction est faite dans la passe Mach -> Machblock qui sélectionne les blocs basiques. Ensuite l'instruction memcopy en traduite en pseudo-instruction Asmblock dans la passe Machblock -> Asmblock.

## Modifications nécessaires/utiles vs le CompCert officiel

### Extensionalité des contenus mémoires (via maps finis extensionnels)
Fait: ça simplifie les raisonnements. (cf. notamment `BTL_SEsimplifyMem.v`).

### Représentabilité des offsets accédés par le memcpy

Le modèle mémoire ne garantissait initialement pas que les offsets de Z sont représentables en ptrofs. Or c'est nécessaire pour montrer que le "split" de memcpy ne crée pas des offsets intermédiaires qui débordent.

* Solution 1 envisagée: ajouter une précondition dans le memcpy qui vérifie la représentabilité des ofs. 
Cela nécessiterait alors aussi d'ajouter cette précondition dans [`assign_loc_copy`](https://compcert.org/doc/html/compcert.cfrontend.Csem.html#assign_loc_copy) de la sémantique C 
**Ça ne marche pas: le memcpy ne préserverait plus les injections mémoires**.

* Solution 2 **implémentée**: ajout de l'invariant `only_representable_ofs` dans les mémoires (Memory.v) garantissant que les offsets permis sont dans un intervalle représentable.
Il a fallu: modifier le modèle d'allocation mémoire bas-niveau dans Memory.v (à la allocation les offsets non-représentables sont simplement ignorés - ie restent sans permission).
Il a fallu aussi adapter quelques lemmes sur les injections mémoires et ajouter des vérifs défensives sur l'allocation des données statiques et les canaris (qui échouent la compil si nécessaire).
Mais le reste de la sémantique est restée inchangée: cet invariant était quasi-préservé par CompCert.

**NB 1** pour faciliter le merge de memcpy, on a du se restreindre à `Ptrofs.max_unsigned-1` comme offset maximal au lieu `Ptrofs.max_unsigned`. C'est lié au fait que les loadbytes/storebytes fonctionne en interne sur des offsets non modulo, alors que l'arithmétique de pointeurs fonctionne en arithmétique modulo. Autrement dit `memcpy (sz:=3) (al:=1) dst src; memcpy (sz:=4) (al:=1) 3(dst) 3(src)` pourrait ne pas correspondre à `memcpy (sz:=7) (al:=1) dst src` si les calculs d'offset dans `3(dst)` ou `3(src)` font un wraparound. Si on assure que `2(dst)` et `2(src)` sont plus petits que `Ptrofs.max_unsigned-1`, on n'a pas le problème: si l'un des deux vaut `Ptrofs.max_unsigned-1` alors la séquence des memcpy ci-dessus n'est pas définie.

**NB 2** le compilateur va échouer si on essaye d'allouer un bloc de taille `Ptrofs.max_unsigned`. L'hypothèse ne semble malgré tout pas restrictive: on aura nécessairement plusieurs blocs, donc aucun ne peut prendre toute la mémoire a lui tout seul ?

### Alignement des blocs mémoires

La modélisation de l'alignement des adresses mémoires de CompCert
ignore l'alignement des blocs mémoires, ce qui revient à supposer
implicitement que les blocs mémoires sont alignés maximalement
(i.e. sur un multiple de 8).  C'est vrai pour les blocs alloués
dynamiquement (par malloc) ou (à bas niveau) dans la pile. Mais ce
n'est pas nécessairement vrai pour les variables globales.  Cette
incorrection pose un problème quand on cherche à faire des
optimisations exploitant l'alignement des variables globales: la vue
interne au compilateur est fausse.

Par exemple, le programme suivant a un comportement parfaitement défini dans le modèle mémoire formel de CompCert, 
le bloc mémoire de la variable globale `toto` étant implicitement aligné sur 8:

    char zouzou=42;
    char toto[8]={1,2,3,4,5,6,7,8};
    char tata[8];

    int main() {
        _Static_assert(sizeof(toto) == sizeof(tata), "bad sizes");
        __builtin_memcpy_aligned(tata, toto, sizeof(toto), 8); 
        return tata[4];
    }

Mais, le code généré par CompCert ne respecte pas le modèle mémoire formel: `toto` est aligné sur 1 et pas sur 8. Et donc ce programme provoque un `bus error` sur arm.

Par défaut, dans le code généré, les variables globales sont alignés en fonction du type déclarés en C: "char x[10]" est aligné sur les "char" c'est-à-dire sur des multiples de 1 octet. Le programmeur peut modifier ce fonctionnement par défaut à l'aide de la directive `_Alignas`. Par exemple, pour corriger le programme précédent, on juste changer la déclaration de `toto` et `tata` en:

    char zouzou=42;
    char _Alignas(8) toto[8]={1,2,3,4,5,6,7,8};
    char _Alignas(8) tata[8];

Un des problèmes est que cette directive n'est ici interprétée que dans du code de la TCB non prouvé ou dans les types C du frontend, 
notamment dans [Ctypes.alignof](https://compcert.org/doc/html/compcert.cfrontend.Ctypes.html#alignof). 
Ainsi, le modèle mémoire "bas-niveau" n'est pas informé de cette directive `_Alignas`.


Le code ci-dessous donne un autre exemple de bus error qui n'est pas modélisé dans la sémantique formelle comme un UB.

    char zouzou='a';
    struct _tata {
        char foo[8];
    } tata = {.foo={0x08,0x07,0x06,0x05,0x04,0x03,0x02,0x01}};
    struct _toto {
        long long bar;
    } toto = {.bar=0x42};


    void foo() {
        toto = *(struct _toto *)(&tata);
    }

Corriger complètement le modèle mémoire semble un travail de très grand ampleur. On corrige déjà partiellement le modèle mémoire, afin de corriger au moins le memcpy

- on ajoute une notion d'alignement de bloc dans le modèle mémoire (type Mem.mem): un bloc est aligné selon un paramètre additionnel de Mem.alloc. Et on contraint les injections (et extensions) mémoire à préserver cette notion d'alignement de block, ce qui permet de prouver que l'alignement des blocs est préservé le long de la chaîne de compilation, in particular in Decodeproof, Unusedglobproof, Cminorgenproof, Inliningproof and Tailrecproof.
 (Updating these 3 last proofs was really non-trivial).
- dans le modèle formel, on modifie aussi AST.globvar pour attacher une information d'alignment aux variables globales.
- dans le code non prouvé C2C, on transfère l'info d'alignement - dans PrintAsm, on ajoute une vérif défensive.
- Ainsi, Mem.alloc has now an explicit alignment extra-argument:
  * for stackframes from LTL and for malloc, it is 8.
  * for global variables, it is the `gvar_align` field.
  * for local variables in the frontend, it is given by `alignof_blockcopy` of their type.
  * from Cminor to RTL, stackframes are aligned according to their size (`Mem.size_alignment`).
- dans la spec du memcpy, on ajoute une précondition pour obliger à respecter l'alignement des blocs source et destination.
- on modifie aussi Csem et Clight pour interdire les affectations de structures qui ne respectent pas l'alignement des blocs (comme dans l'exemple ci-dessus).
- on ajoute l'hypothèse que les évènements externes préservent l'alignement des blocs mémoires valides (i.e. connus).
- dans les optims (e.g. Constprop, cf ci-dessous) qui calculent le réalignement des memcpy, on prouve que cette contrainte est respectée
- au niveau de l'édition de lien, notre sémantique formelle impose aux différentes unités d'avoir les mêmes contraintes d'alignment. On est ainsi cohérent avec la spécification: "The behavior is undefined if different translation units specify different alignments for the same object." 
- dans le code non prouvé (eg C2C, PrintAsm), les variables globales sont alignées suivant `Ctypes.alignof` - c'est aussi la valeur donnée à leur `gvar_align` du `globdef` (qui sert à l'allocation). Par contre, pour les copies `By_copy` dans `Csem` (ou les memcpy) on considère `Ctypes.alignof_blockcopy`. 
  C'est correct car, Ctypes.alignof_blockcopy divise l'alignement naturel et que les directives d'alignement ne sont pas censées être inférieure à l'alignement naturel. 

NB: voir la [spécification des directives d'alignement](https://en.cppreference.com/w/c/language/alignas.html).

### Adaptation des analyses d'alias, conversion des builtin_args en mode d'adressage

Via une analyse d'alias, on peut se rendre compte du positionnement respectifs des plages à copier: par une analyse absolue (e.g. "ce sont deux variables différentes") ou par analyse relative (copies à des offsets par rapport au même pointeur de base): voir détails plus loin.

Concrètement, pour réutiliser l'infra-structure de `BTL_SEsimplifyMem`, il est commode de mapper la syntaxe des arguments du memcpy sur les load/store:

- on introduit dans `Op` un type `abarg` pour représenter les `builtin_arg` qui correspondent à des modes d'adressages utiles pour le memcpy, avec donc des fonctions de traductions entre `abarg A` et `list A * addressing`;
- pour simplifier l'analyse, il faut éliminer les memcpy de taille nulle. On avait envisagé de le faire directement au niveau du front-end (e.g. dans la passe Cshmgen qui introduit le builtin memcpy), mais ça semble restrictif. Il peut être intéressant d'autoriser les `memcpy` de taille nulle dans les IR des front-end arrivant dans CompCert. Finalement, c'est `Constprop` qui remplace les `memcpy` de taille nulle par des `Inop`. A noter, les `memcpy` triviaux avec source=destination sont éliminables par validation symbolique (cf. ci-dessous).

**NB** pour une meilleure précision de l'analyse, faudrait-il compléter la value analysis actuelle (en avant) avec une passe en arrière ? 

### Généralisation du builtin EF_memcpy avec un type de chunk dédié
 
On a réécrit le builtin `EF_memcpy sz al` en `EF_memcpy chunk` où `chunk` est un record (optionnel) qui contient les champs `sz` et `al`.
L'option sert à distinguer syntaxiquement le cas `sz = 0` qui complexifie inutilement le réordonnancement et la fusion des memcpys (bon, mais ça oblige à traiter ce cas particulier ailleurs). Le record `chunk` contient aussi d'autres infos exploitées par la passe d'éclatement.

#### Informations pour l'éclatement des memcpies

1. Le champ `mode: option bool` avec `None` pour dire "no overlap" (i.e. le memcpy de base), et `Some b` (généré par la fusion des memcpies, cf. détails plus loin)
pour représenter un overlap potentiel avec les invariants:
     - ̀`bsrc = bdst`  (même bloc en arguments)
     - `b = true -> odst < osrc` (memmove forward)
     - `b = false -> osrc < odst` (memmove backward).

2. Le champ `cpy_bal: option (Z * prtofs)` pour lequel `None` indique que l'alignement actuel est le maximal connu. Et une info `Some (ofs, bal)` a pour invariants:
    - `is_align bal`
    - `0 <= ofs <= bal - al` (où `al` est l'alignement courant)
    - `bal + ofs <= sz` (où `sz` la taille du chunk à copier)
    - `bal | osrc + ofs` et `bal | odst + ofs`   (où `osrc` et `odst` sont les offsets en arguments du memcpy).
L'éclatement pourra donc commencer par un prologue de taille `ofs` (car on a bien `(al | ofs)`), puis boucler sur `(sz - ofs) / bal` chunks de taille `bal`, et enfin finir par un épilogue si `bal` ne divise pas  `(sz - ofs)`. Voir la fonction `select_split` dans le module `Memcpy` qui indique comment découper en exploitant l'alignement au mieux.

#### Synthèse de l'information `cpy_bal`

**NB 1** dans les invariants de `cpy_bal`, la contrainte `bal + ofs <= sz` est nécessaire pour garantir la préservation par les injections mémoires. 
C'est pas très évident à comprendre. Par exemple, si `bal` et `sz` valent 4, mais que `ofs` vaut 2, alors on peut être en fait en train de copier la fin d'un tableau de chunks de `Mint16`. Son alignement peut ultérieurement être décalé de 2 octets par une injection mémoire lors d'une fusion de blocs.
Si la `sz` vaut 6, l'injection mémoire n'aura pas le droit: cette zone mémoire pourrait contenir des chunks `Mint32` qui doivent rester alignés sur 4 octets. 
(C'est le raisonnement utilisé dans la preuve de préservation des injections mémoires).

**NB 2** L'info `cpy_bal` est générée à deux endroits:

- soit par ̀`Constprop`, à partir des offsets absolus trouvés par l'analyse de valeurs: comme cette info est contrainte par la taille du chunk (cf. ci-dessus), il faut faire passer `Constprop` après la fusion des `memcpy` pour avoir le `cpy_bal` optimal. L'algo de calcul n'est pas complétement trivial (cf. fonction `set_bal` dans `Memcpy.v`). 

- soit lors de la fusion de memcpy. L'oracle peut indiquer la **position** du memcpy dans la séquence de memcpies d'origine, qui contient le `cpy_al` maximal. Cette position est indiquée par l'oracle dans le champ `memcpy_balp` du `Bmemcpy` cible (`balp` pour *better alignment prophecy*): ce champ a la valeur 0 quand il peut être ignoré, sinon il désigne une position dans la liste des memcpies fusionnés qui commence à 1 pour représenter la tête de liste. Le validateur vérifiera alors que le `cpy_bal = Some (ofs, bal)` fourni par l'oracle vérifie que `bal` est égal au `cpy_al` du memcpy d'origine, et que l'offset `x` auquel ce dernier commence vérifie `x mod bal = ofs`. Il ne semble pas utile d'exploiter les informations `cpy_bal` des memcpies d'origine puisque, en principe, ̀`Constprop` pourra toujours les recalculer en mieux. Pour vérifier que c'est le cas, l'oracle de fusion pourrait tester (défensivement) que s'il y a un `cpy_bal` dans la séquence des memcpies d'origine, alors il y a aussi un `cpy_bal` dans le premier de la séquence. Et, dans ce cas là, l'oracle mettra le `cpy_bal` du memcpy cible à `None` qui sera ensuite recalculé par `Constprop`.

### Réordonnancement + fusion des memcpys

#### Analyses d'alias dans la validation symbolique

Utilisées pour déterminer si deux plages d'adresses sont disjointes ou pas, ou si deux adresses sont égales modulo un certain offset, ou simplement comparer des adresses entre elles.On utilise deux analyses complémentaires (e.g. une permet de conclure, quand l'autre ne peut pas):

1. **Analyse absolue** issue de la value analysis de CompCert. La value analysis est lancée **avant** l'appel à l'oracle: les résultats dans l'analyse sont stockés directement dans un champ spécial des instructions BTL et des valeurs symboliques, considéré comme une "annotation". Dans la sémantique de BTL, l'interprétation de cette annotation dépend du paramètre `annot`.
Avec la valeur ̀`AnnotNone`, elles sont ignorées par la sémantique. Avec la valeur `AnnotUndef`, lorsqu'elles **ne sont pas vérifiées**, elles trappent sur une opération trappante ou introduisent un `Vundef` sur un load non-trappant. Avec la valeur `AnnotTrap`, elles trappent systématiquement (lorsqu'elles **ne sont pas vérifiées**). 
Concrètement, on passe de la sémantique ̀`AnnotNone` à la sémantique `AnnotTrap` dans la passe `BTL_ResetAnnots` (qui efface toutes les annotations). 
La passe qui lance la value analysis et met les annotations est dans ̀`BTL_AnalysisLib` (qui prouve une simulation pour `AnnotTrap`). Par affaiblissemnt, on peut alors passer 
en sémantique `AnnotUndef`, c'est là qu'on effectue la transformation avec validation symbolique (qui prouve une simulation pour `AnnotUndef`). En résumé, la sémantique symbolique interprète les annotations abstraites en `AnnotUndef` pour garantir la cohérence entre les valeurs symboliques et les valeurs abstraites.

2. **Analyse relative** des adresses symboliques. Actuellement, uniquement l'adressage indexé est considéré. De plus, l'analyse est très syntaxique (l'analyse symbolique n'intervient que pour identifier que deux registres de base représentent la même valeur). On pourrait sans doute généraliser en introduisant une valeur symbolique pour représenter les adresses symboliques. En effet, actuellement, une adresse symbolique n'est pas elle-même une valeur symbolique: c'est un couple `(addressing, list_sval)`. En considérant un tel couple, comme une valeur symbolique, on pourrait intoduire des règles de réécritures sur les adresses symboliques. (Mais bon, ce n'est utile que si on s'embête à faire ce genre de chose dans les oracles).

#### Validation du réordonnancement des memcpy/load/store

Les `memcpy` sont réordonnés vis-à-vis des `load` et `store` à partir d'un test de disjonction des plages d'adresses qui garantit l'indépendance des opérations permutées.
La mémoire symbolique produit par un `memcpy` (notée `Smemcpy`) dépend de **deux** mémoires symboliques d'entrée. Une qui contient ses dépendances WAW et une qui contient ses dépendences RAW. La mémoire WAW fonctionne comme celle d'un `store`. La mémoire RAW comme celle d'un `load`.

Le principe actuel du réordonnancement est: 

1. éliminer dans les mémoires symboliques les écritures qui n'affectent pas le résultat de la valeur/mémoire symbolique qu'on est en train de produire. 
Bon, actuellement, cette élimination a seulement lieu dans les dépendances RAW. Pour la validation du store motion, Benjamin a mis une règle d'élimination dans les dépendances WAW d'un store: les store sur une adresse exactement *identique* sont éliminés: on pourrait moralement généraliser en éliminant les écritures dans une sous-plage de la dernière écriture.

2. rééordonner les écritures dans l'ordre du bloc d'origine (le but étant de montrer qu'on a à la fin la même suite de réécriture dans le même ordre). Cet ordre des écritures est indiqué dans un champ de type `store_num_t` dans les infos associées à l'instruction BTL ou de la valeur/mémoire symbolique. En gros, c'est un entier optionnel qui est positionné par `BTL_ResetAnnots` et qui **doit** être préservée par l'oracle. A noter: ce champ est ignoré par la sémantique formelle, c'est finalement juste une indication permettant à la validation symbolique d'ordonner les écritures de manière "canonique".

Pour généraliser le point 1, on pourrait ajouter des règles de simplification comme: le load sur un store de même adresse et chunk d'une valeur `v` vaut directement `v`. 
Au niveau des memcpys, il y a déjà une règle de simplification: les memcpys "triviaux" qui ont même source et même destination (par analyse absolue ou relative) sont éliminées.
D'un certain point de vue, la fusion de memcpys est aussi une forme de simplification, mais guidée par l'oracle.

#### Validation de la fusion de memcpies

Principe: on valide la fusion de memcpies en éclatant chaque "memcpy fusionné" sous la forme d'une suite des memcpies du bloc d'origine. Cette suite est donnée directement par l'oracle dans le champ `memcpy_merge` de l'instruction BTL (une liste de memcpies). L'ordre des memcpies dans cette séquence doit avoir la même sémantique que le "memcpy fusionné". Précison que ce n'est pas forcément l'ordre des memcpys du bloc d'origine, lorsque la destination et la source sont sans recouvrement (cf. détails ci-dessous).

A NOTER: l'éclatement des memcpys n'est supportée que sur le bloc cible (on ne peut donc l'utiliser que pour valider de la fusion, et pas de l'éclatement).

Techniquement, après avoir validé que la fusion est bien sémantiquement correcte, l'exécution symbolique remplace le "memcpy fusionné" du bloc cible par la séquence éclatée: ceux-ci sont alors réordonnés dans l'ordre du bloc d'origine. Les différents mode de fusion possibles sont:

1. La fusion en mode sans recouvrement entre les plages source/destination du memcpy cible. Le non-recouvrement est testé par analyses relative et absolue. Les memcpies dans le bloc d'origine peuvent être dans n'importe quel ordre (puisqu'il n'y a pas recouvrement, n'importe quel rééordonnancement préserve la sémantique). Le validateur **attend** que l'oracle lui donne les memcpies dans l'ordre croissant des indices. Il s'attend aussi à ce que les adresses du memcpy cible et celles du premier de la séquence des memcpies soient **syntaxiquement** identiques (cette condition semble nécessaire pour garantir que l'oracle n'a pas forgé des annotations bidons sur le memcpy cible). Le memcpy cible doit avoir un alignement (champ `cpy_al`) qui divise (ou mieux, égale) le pgcd de l'alignement du premier memcpy de la séquence et de la taille du memcpy cible. Le caractère "bien consécutif" des memcpies dans la séquence est vérifié par analyses relative et absolue (et n'est donc pas purement syntaxique). Quand il ne vaut pas `None`, le champ `cpy_bal` du memcpy cible doit être calculé à partir de la plus grande valeur de `cpy_al` dans la séquence des memcpies (cf. détails sur la **synthèse du champ `cpy_bal`** ci-dessus). Aucune autre vérification n'est nécessaire sur l'alignement en dehors de la vérif effectuée vis-à-vis du champ `cpy_bal` et du premier de la séquence.

2. La fusion avec recouvrement potentiel pour une source/destination dans le même bloc mémoire, par ordre *croissant* des indices. La préservation sémantique n'est garantie que si l'offset **absolu** de l'adresse destination est inférieur à celui de l'adresse source. Cela ne peut donc être vérifié que par **analyse absolue** et pour des copies dans le stackframe, ou dans une variable globale. En dehors de ça, la vérification est identique à celle du mode sans recouvrement.

3. La fusion avec recouvrement potentiel pour une source/destination dans le même bloc mémoire, par ordre *décroissant* des indices. **Pas encore prouvée**. L'implémentation actuelle du validateur devrait suffire (après avoir inversé la liste des memcpys d'origine, il suffit d'appliquer la même vérification qu'en mode croissant). Mais la preuve n'est pas faite. Donc pour l'instant, ce n'est pas supporté.

#### Oracle de réordonnancement + fusion

L'oracle reste à inventer. On peut imaginer que tout ça s'insère dans une passe sur des basic-blocs en amont du LCT et du store motion ?
Ce serait une passe générale de simplification des accès mémoire (on pourra ajouter des règles de simplifications dans le validateur symbolique).

### Monade d'expansion de CFG dans BTL

Framework générique pour des expansions purement locales de CFG dans BTL: des expansions d'un bloc BTL en un sous-CFG BTL qui introduisent des labels et des registres "frais" dans ce sous-CFG, mais de manière purement locale, au bloc expansé. Ce framework est introduit pour simplifier la passe d'éclatement des memcpys.

Le framework supporte des sous-CFG de structure arbitraire (e.g. boucles imbriquées, séquences de boucle), il prend en charge la construction globale du CFG cible et la preuve de simulation globale paramétrée par une preuve de simulation locale. Cette preuve de simulation locale consiste à montrer que chaque pas du bloc d'origine est simulé, sur la frame des registres du bloc d'origine, par une séquence non vide de pas de blocs du sous-CFG cible. L'exécution sur le sous-CFG cible est exprimée dans une sémantique à grand pas adaptée.

Par rapport au framework sur RTL de Basile introduit dans Chamois-Arsene, il a plusieurs avantages: le framework de Basile ne supporte que des séquences d'instruction et pas des CFG arbitraires; il ne permet d'expanser qu'une instruction RTL mais pas un bloc d'instructions; il ne prend en charge de façon générique que la construction globale du CFG: la preuve de simulation n'est pas générique. Mais il a aussi plusieurs limites: notamment pas de possibilité d'utiliser des registres globaux dans le CFG cible. Ce ne serait donc pas possible de réécrire les passes de hardening de Chamois-Arsene dans ce nouveau framework (sauf à le généraliser encore).

### Peephole de sélection de mode d'adressage pré/post-incrémenté

Le code d'éclatement de memcpy/memmove anticipe cette passe de peephole - pour un code plus optimal. 

## Cas de l'architecture ARMv7 et Cortex-R5

Dans le cas de l'architecture ARM, il est possible niveau ISA de faire des opérations mémoire non-alignées sans fault pour certaines instructions, comme `LDR/STR`, `LDRH/STRH`...
On remarque, en particulier pour le Cortex-R5, que faire des accès de manière non-alignées prennent plus de cycles que les accès alignés.

Références:
- "ARM Architecture Reference Manual ARMv7-A and ARMv7-R edition" partie A3.2.1, lien: https://github.com/kn-gloryo/armv8a/blob/master/docs/ARM%20Architecture%20Reference%20Manual%20ARMv7-A%20and%20ARMv7-R%20edition.pdf
- "Cortex-R5 Technical Reference Manual r1p2" partie "Load and Store Double instructions", lien: https://developer.arm.com/documentation/ddi0460/d/Cycle-Timings-and-Interlock-Behavior/Load-and-Store-Double-instructions?lang=en)

Néanmoins, il y a une petite particularité pour les instructions `LDRD/STRD` pour lesquelle le support a été rajouté dernièrement (depuis une autre branche, commit 99d33b4f), qui font des accès mémoire de 8 octets mais qui ne requièrent un alignement que de 4 (et ça ne rentre pas dans la case "perte de performance pour accès non-aligné").
Il en va de même pour `PUSH/POP` où même la taille peut être plus grande que 8, mais elles ne sont pas encore supportées dans CompCert.

Pour l'instant, on peut laisser la sémantique dire que les `LDRD/STRD` requierent un alignement de 8, mais il *faudrait à terme évaluer en admettant des preuves si la selection d'instruction est assez avantageuse en fonction de la contrainte d'alignement posée sur `LDRD/STRD`*.

