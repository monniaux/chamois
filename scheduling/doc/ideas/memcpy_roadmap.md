# Formally Verified Optimizations of Memcopy

## Objectifs 

1. Réduire la TCB sur le builtin memcopy (suite à des bugs malencontreux): faire une partie des expansions dans le code prouvé plutôt que dans la TCB.
Au niveau de l'assembleur formalisé: au lieu du builtin, spécifier un jeu de macro-instructions memcopy "élémentaires", spécialisées sur les alignements supportés réalisable par la target.
Ces instructions seront expansés dans l'assembleur cible par du code de la TCB qui doit rester extrèmement simple - sans disjonction de cas complexe.
Un autre aspect pour réduire la TCB: ces macros-instructions Asm/Asmblockgen prendront explicitement en paramètre les registres scratch auxiliaires dont elles ont besoin (plutôt qu'implicitement comme actuellement). Ça minimisera les risques d'incohérences entre la spécification en Coq et l'implémentation dans Asmexpand/TargetPrinter. Par exemple, si on veut changer de registre scratch: on sera obligé de le faire au niveau Coq pour que ça change l'implem. On ne pourra pas juste changer de registre scratch dans l'implem sans modifier le Coq.

2. Optimiser pour réduire la taille du code généré et ses temps d'exécution. En amont de l'assembleur (avant l'allocation de registre), le backend du compiler se chargera de découper les "gros" memcopy en "petits" via des boucles.
Avant cette opération **d'éclatement** des "gros" memcopy, il est bien de **fusionner** ces memcopy autant que possible pour réduire la taille du code, et minimiser en particulier le nombre de ces boucles.
La fusion de plusieurs memcopy de faible alignement en un seul de plus gros alignement réduira aussi la taille du code, et améliorera les performance.

## Difficultés de l'optimisation

- Avant de **fusionner**, il est intéressant de **regrouper** les memcopy par du réordonnancement d'instructions. C'est une tâche assez complexe à priori: il serait commode d'avoir une analyse d'alias qui permettent d'échanger (si possible) les memcopy avec les load/store.

- En fusionnant des memcopy, on peut se retrouver dans une situation où la tranche d'adresse à écrire recouvre la tranche d'adresse à lire. Si on reste avec le memcopy actuel, c'est tout simplement interdit: un undefined behavior, conformément à la spec de `memcpy` en C. Alors que moralement, on peut effectuer la copie par un parcours selon les adresses croissantes ou décroissantes en fonction de la position respectives des deux tranches d'adresses. C'est ce que fait l'implémentation du `memmove` de la bibliothèque C.

Par exemple, on peut donc avoir la situation suivante représentée en 2 dimensions, où l'axe de gauche à droite représente les adresses croissantes et l'axe de haut en bas représente l'ordre d'exécution séquentiel du programme.

```
    memcpy1:
        src1:     ]---[
        dst1:           ]---[

    memcpy2:
        src2: ]----[
        dst2:       ]----[
```

Ici, la "fusion par ordre croissant d'adresse" (= de gauche à droite) ne serait pas correcte: ça revient à inverser l'ordre des copies qui crée un écrasement d'une partie la fin valeurs des src1 avec le début de celle de src2. Ici, memmove choisirait de faire la copie par ordre décroissant d'adresse de façon à préserver les valeurs de src avant leur copie dans dst.

```
    memmove:
        src: ]-------[
        dst:       ]------[
```

Donc, memcpy+memcpy=memmove ! 

## Modifications nécessaires/utiles vs le CompCert officiel ?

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

### Besoin du memmove ???
 
On pourrait généraliser le builtin `EF_memcpy sz al` en `EF_memcpy trap sz al` où `trap` serait un booléen indiquant qui impose la précondition "les tranches à lire/écrire sont disjointes".
Autrement dit, le memcpy actuel correspondrait à `EF_memcpy true sz al`. Et `EF_memcpy false sz al` correspondrait à `memmove`. Remarquons que `EF_memcpy true al al` est équivalent à `EF_memcpy false al al` (si `sz=al`, la condition de disjonction est de toute façon vraie). 

En fait, avec l'architecture envisagée du compilo expliquée ci-après qui fait la **fusion/éclatement** en une seule passe, il n'est pas clair si on a vraiment besoin d'introduire cette généralisation. 
La notion de memmove sera très utile au niveau sémantique, mais son utilité au niveau syntaxique est moins claire. Ce ne sera le cas que si on a des macros-instructions qu'on voudrait générer à partir de ̀`EF_memcpy sz al` avec `sz > al` (cf remarque ci-dessus). C'est un point à clarifier. 

## Analyse statique
Via une analyse d'alias, on peut se rendre compte que des plages ne se chevauchent pas: par analyse absolue (e.g. "ce sont deux variables différentes") ou par analyse relative (copies à des offsets par rapport au même pointeur de base).

## Cas de l'architecture ARMv7 et Cortex-R5

Dans le cas de l'architecture ARM, il est possible niveau ISA de faire des opérations mémoire non-alignées sans fault pour certaines instructions, comme `LDR/STR`, `LDRH/STRH`...
On remarque, en particulier pour le Cortex-R5, que faire des accès de manière non-alignées prennent plus de cycles que les accès alignés.

Références:
- "ARM Architecture Reference Manual ARMv7-A and ARMv7-R edition" partie A3.2.1, lien: https://github.com/kn-gloryo/armv8a/blob/master/docs/ARM%20Architecture%20Reference%20Manual%20ARMv7-A%20and%20ARMv7-R%20edition.pdf
- "Cortex-R5 Technical Reference Manual r1p2" partie "Load and Store Double instructions", lien: https://developer.arm.com/documentation/ddi0460/d/Cycle-Timings-and-Interlock-Behavior/Load-and-Store-Double-instructions?lang=en)

Néanmoins, il y a une petite particularité pour les instructions `LDRD/STRD` pour lesquelle le support a été rajouté dernièrement (depuis une autre branche, commit 99d33b4f), qui font des accès mémoire de 8 octets mais qui ne requièrent un alignement que de 4 (et ça ne rentre pas dans la case "perte de performance pour accès non-aligné").
Il en va de même pour `PUSH/POP` où même la taille peut être plus grande que 8, mais elles ne sont pas encore supportées dans CompCert.

Pour l'instant, on peut laisser la sémantique dire que les `LDRD/STRD` requierent un alignement de 8, mais il *faudrait à terme évaluer en admettant des preuves si la selection d'instruction est assez avantageuse en fonction de la contrainte d'alignement posée sur `LDRD/STRD`*.



## Architecture envisagée du compilo

1. La passe de **regroupement** aurait lieu en BTL, par validation symbolique, dans la passe de scheduling (ou dans une passe analogue réutilisant une partie de l'infrastructure). On introduit pour cela une instruction basique Bmemcpy en BTL. La conversion de builtins RTL en instruction basique BTL se fait au moment de la sélection des blocs (faut voir si on fait ça sur des superblocs ou autre). Dans l'exécution symbolique on introduit une valeur symbolique Smemcpy très similaire à un Sstore. Il y a aussi une clause symbolique pour représenter l'échec des memcopy (cette condition ne dépend sémantiquement que de la mémoire d'entrée du bloc et pas de la valeur courante - point cruciale pour échanger les memcpy avec les store). Il faut adapter le système d'annotations prévus pour les store, avec l'analyse d'alias, et écrire un oracle de réordonnancement des memcpy.

2. On peut faire une seule passe de **fusion/éclatement** en RTL->BTL->BTL->RTL, avec pour simplifier une sorte de traduction BTL -> BTL défensive adhoc, la translation validation RTL<->BTL étant faite avec le vérificateur existant. L'idée est de mettre l'oracle dans la passe RTL->BTL au moment de la constitution de basic-blocs. Cet oracle produirait deux types de basic-blocs, celui sans memcpy, et celui avec une séquence de memcpy à fusionner tous ensemble. 
Autrement dit ce dernier type correspondra in fine potentiellement à une boucle de memcpy élémentaire. L'oracle pour ajouter des infos (e.g. copie par adresses croissantes/décroissantes, label de boucle à générer, etc) pour faciliter les preuves et la validation. Le traducteur vérifé commencerait par valider le choix de l'oracle: les memcpy regroupés dans un même bloc sont bien fusionnable suivant l'option choisie. Ensuite, il remplacerait ce bloc BTL par deux blocs BTL: une initialisation de la boucle, puis la boucle en suivant la prescription de l'oracle.

3. La traduction des builtins memcpy élémentaires dans les macros-instructions se fera dans une séquence de passe: Mach -> Machblock -> Asmblock. Comme en BTL, on introduit en Machblock une instruction basique effectuant le memcpy. La sélection de cette instruction est faite dans la passe Mach -> Machblock qui sélectionne les blocs basiques. Ensuite l'instruction memcopy en traduite en pseudo-instruction Asmblock dans la passe Machblock -> Asmblock.

### Défault de cette archi et version alternative (à réfléchir donc)

En pratique valider la fusion va certainement nécessiter des infos de la value analysis. 
Ça nécessitera d'adapter cette archi: 

- soit il faut ajouter une nouvelle passe d'analyse dans l'étape 2 avant la validation (sur le BTL produit par l'oracle); mais il faudra aussi une analyse interne dans l'oracle. 
Or il faut aussi une analyse dans l'étape 1. Ça fait enchaîner (au moins) 3 fois l'analyse sur quasi le même code...

- une autre solution: faire la fusion et sa validation en étape 1 au lieu d'en étape 2. Là, ça impliquerait de généraliser le memcpy dans la syntaxe avec un argument booléen en plus (mais ce n'est pas un très gros changement). Le plus dur est d'intégrer la validation de la fusion dans l'exécution symbolique par règles de réécriture (c'est sans doute faisable, mais complexe de gérer les conditions d'échecs du memcpy).

- encore une autre solution: en étape 1, l'oracle qui réordonne les instructions pour regrouper les memcpy ajoute des "asserts" dans BTL permettant de valider les fusions en étape 2.
Ces "asserts" serait eux-mêmes validés en étape 1 à partir des infos de l'analyse d'alias.
