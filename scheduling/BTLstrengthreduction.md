# Vers une strength-reduction certifiée dans BTL (pour RISCV)...

## Exemple de motivation (traité par GCC):

Considérons le code suivant:

    int sum(int *t, int a, int n) {
      int i;
      int s = 0;
      for (i=a; i < n; i++) {
        s += t[i];
      }
      return s;
    }

Sur RISC-V 64 bits, gcc -O1 produit:

    sum://(a0, a1, a2)
            bge     a1,a2,.L4  // if a1 >=s a2 goto .L4
            slli    a5,a1,2    // a5 = a1 <<l 2
            add     a5,a0,a5   // a5 = a0 +l a5
            addiw   a2,a2,-1   // a2 = a2 - 1
            subw    a4,a2,a1   // ...
            slli    a4,a4,32   // ...
            srli    a4,a4,32   // a4 = lowlong(a2-a1) ?? 
            add     a4,a4,a1   // a4 = a4 +l a1
            slli    a4,a4,2    // a4 = a4 <<l 2
            addi    a0,a0,4    // a0 = a0 +l 4
            add     a4,a4,a0   // a4 = a4 +l a0
            li      a0,0       // a0 = 0
    .L3:
            lw      a3,0(a5)   // a3 = int32[a5+0]
            addw    a0,a3,a0   // a0 = a3 + a0
            addi    a5,a5,4    // a5 = a5 + 4
            bne     a5,a4,.L3  // if a5 <> a4 goto .L3
            ret
    .L4:
            li      a0,0
            ret

Donc visiblement, gcc fait un unroll-single/loop-rotate puis une strength-reduction qui remplace à la fois la combinaison addition/shift par une addition 
et qui simplifie aussi le test. Il est capable d'adapter ce schéma si on fait `i+=2` au de `i++`, mais pas si on fait `i+=3` au de `i++` (cf. ci-dessous).

## Variante d'incrémentation sur l'exemple en motivation (traité par GCC):

Si on incrémente par 3 au lieu de par 1, c-à-d sur:

    int sum(int *t, int a, int n) {
      int i;
      int s = 0;
      for (i=a; i < n; i+=3) {
        s += t[i];
      }
      return s;
    }

gcc -O1 (sur riscV64) produit:

    sum:
            bge     a1,a2,.L4
            slli    a5,a1,2
            add     a5,a0,a5
            li      a0,0
    .L3:
            lw      a4,0(a5)
            addw    a0,a4,a0
            addiw   a1,a1,3
            addi    a5,a5,12
            bgt     a2,a1,.L3
            ret
    .L4:
            li      a0,0
            ret

Autrement dit, il applique un unroll-single/loop-rotate puis une strength-reduction qui réduit la combinaison addition/shift, mais sans réduire le test.

## Vers une adaptation pour CompCert.

Sur RISC-V 64 bits, le rtl.0 (par défaut) de CompCert est:

    sum(x3, x2, x1) {
       13:  x4 = Ointconst(0)
       12:  x5 = x2
       11:  nop
       10:  if (x5 <s x1) goto 9 else goto 2 (prediction: none)
        9:  x10 = long32signed(x5)
        8:  x9 = x10 <<l 2
        7:  x8 = x3 +l x9
        6:  x7 = int32[x8 + 0]
        5:  x4 = x4 + x7
        4:  x5 = x5 + 1
        3:  goto 10
        2:  x6 = x4
        1:  return x6
    }

Dans un premier temps, on aimerait avoir une strength-reduction qui donne qqchose comme:

    sum(x3, x2, x1) {
        x4 = Ointconst(0)
        x5 = x2
        x10 = long32signed(x5)
        x9 = x10 <<l 2
        x8 = x3 +l x9
    Loop: // gluing invariant: x8 = x3 +l long32signed(x5) *l 4  | x4=x4 | x5=x5
        if (x5 <s x1) goto Body else goto End
    Body: // gluing invariant: x8 = x3 +l long32signed(x5) *l 4  | x4=x4 | x5=x5
        x7 = int32[x8 + 0]
        x4 = x4 + x7
        x5 = x5 + 1
        x8 = x8 +l 4
        goto Loop
    End: // x4=x4
        x6 = x4
        return x6
    }
    
Bon, mais ce n'est sans doute pas si simple, car il y a potentiellement un pb de débordement sur x5 ici.
En effet la préservation de l'invariant demande de prouver:

    x3 +l long32signed(x5) *l 4 +l 4 = x3 +l long32signed(x5+1) *l 4

ce qui n'est vrai que si `x5+1` ne wrappe pas... 

Sur cet exemple très précis, on pourrait justifier que le débordement ne va pas se produire, parce qu'à l'entrée du `Body` on a `(x5 <s x1)` et que l'incrémentation n'est faite que de `1` (on a donc 
`(x5 <=s x1)` en sortie de `Body`).
Mais, c'est un raisonnement qu'on ne sait pas faire avec le vérificateur actuel! Ça demande une extension non-triviale (par exemple, mémoriser certaines conditions pendant l'exécution symbolique comme avait fait Justus et ajouter des conditions dans les invariants). Pour généraliser à une incrémentation quelconque comme gcc, il *faut* au préalable un unroll-single/loop-rotate.


Dans un premier temps, pour éviter ces problèmes, on pourrait se
limiter à du riscV 32 bits (ça permettrait au moins de traiter un tel exemple).  Ci-dessous, pour avancer, on essaye
quand même de regarder les cas où le mélange d'arithmétique 32/64 se
passent bien...


## Variation sur cet exemple (sans tableaux - orthogonal en fait):

    int mul10(int x, int y, int n) {
      int i;
      int r = x;
      for (i=y; i < n; i++) {
        r += i * 10;
      }
      return r;
    }

Sur RISC-V 64 bits, le rtl.0 (par défaut) de CompCert est:

    mul10(x3, x2, x1) {
       13:  x4 = x3
       12:  x5 = x2
       11:  nop
       10:  if (x5 <s x1) goto 9 else goto 2 (prediction: none)
        9:  x8 = x5
        8:  x9 = x8 << 1
        7:  x10 = x8 << 3
        6:  x7 = x9 + x10
        5:  x4 = x4 + x7
        4:  x5 = x5 + 1
        3:  goto 10
        2:  x6 = x4
        1:  return x6
    }

On aimerait ici le transformer en qqchose comme:

    mul10(x3, x2, x1) {
           x4 = x3
           x5 = x2
           x8 = x5
           x9 = x8 << 1
           x10 = x8 << 3
           x7 = x9 + x10
           x11 = x7
    Loop: // gluing invariant x11=x5*10 | x4=x4 | x5 = x5
        if (x5 <s x1) goto Body else goto End
    Body: // gluing invariant x11=x5*10 | x4=x4 | x5 = x5
           x4 = x4 + x11
           x5 = x5 + 1
           x11 = x11 + 10
           goto Loop
    End :// gluing invariant x4=x4
           x6 = x4
           return x6
    }

## Interaction avec la sélection d'instruction

Déjà on remarque que le calcul `x7 = x8*10` est décomposé en:

      x9 = x8 << 1
      x10 = x8 << 3
      x7 = x9 + x10

(autrement dit, `x8*10=x8*2+x8*8`)

On peut se demander si c'est efficace et si on veut garder ça.

Si oui, il faudra que la strength-reduction travaille donc sur des combinainons de shifts par des constantes et d'additions.
Dans la suite de ces exemples, on applique une strength-reduction sur ce code.
Ça semble de toute façon intéressant pour traiter bien les tableaux !

## Réécritures dans l'exécution symbolique:

Donc le calcul par exécution symbolique exigerait de prouver des égalités du type

    (x5 << 1) + (x5 << 3) = x5*10
    x5*10+10 = (x5+1)*10

On pourrait coder qqchose comme la tactique `ring_simplify` de Coq. Mais pour la strength-reduction ci-dessus, il me semble inutile de gérer des polynômes quelconques: on pourrait se limiter à des polynômes de degré 1 - c'est-à-dire des termes affines (ça généralise l'exemple précédent à des cas où on a plusieurs indices de boucle).

Autrement dit des termes de la forme `b + \sum_i a_i * x_i` où `b` et `a_i` sont des constantes entières et `x_i` des noms de registres.
En fait, il faut sûrement pouvoir combiner deux catégories de telles termes - une catégorie sur les `int` et une autre sur les `long` (voir exemples ci-dessous). 

Comme déjà suggéré ci-dessus, même si dans le code généré on procède par décalage, pour les réécritures dans l'exécution symbolique, on a sans doute intérêt à passer par des multiplications de plus haut niveau du genre `Omulimm` et `Omullimm` qui seraient uniquement utilisées dans le vérificateur...

## Un mélange simple de long et int

Une variante de l'exemple précédent:

    long mul10(long x, int y, int n) {
        int i;
        long r = x;
        for (i=y; i < n; i++) {
            r += i * 10;
        }
        return r;
    }
  
Son code rtl.0  est:

    mul10(x3, x2, x1) {
       14:  x4 = x3
       13:  x5 = x2
       12:  nop
       11:  if (x5 <s x1) goto 10 else goto 2 (prediction: none)
       10:  x9 = x5
        9:  x10 = x9 << 1
        8:  x11 = x9 << 3
        7:  x8 = x10 + x11
        6:  x7 = long32signed(x8)
        5:  x4 = x4 +l x7
        4:  x5 = x5 + 1
        3:  goto 11
        2:  x6 = x4
        1:  return x6
    }

Le `long32signed` ne commutant de toute façon pas bien avec le reste, on aurait envie de réécrire ça en:

    mul10(x3, x2, x1) {
           x4 = x3
           x5 = x2
           x9 = x5
           x10 = x9 << 1
           x11 = x9 << 3
           x8 = x10 + x11
           x12 = x8
    Loop: // gluing invariant x12=x5*10 | x4=x4 | x5=x5
           if (x5 <s x1) goto Body else goto End
    Body:
           x7 = long32signed(x12)
           x4 = x4 +l x7
           x5 = x5 + 1
           x12 = x12 + 10
           goto Loop
    End:   x6 = x4
           return x6
    }

Autrement dit, ici, au niveau du vérificateur, on n'a pas besoin de faire de réécritures spécialies sur `long32signed`. La strength-reduction a lieu uniquement sur des `int`.


## Un mélange plus complexe à justifier avec des troncatures

    int mul10(int x, long y, long n) {
        long i;
        int r = x;
        for (i=y; i < n; i++) {
            r += i * 10;
        }
        return r;
    }
  
Son code rtl.0 est:

    mul10(x3, x2, x1) {
       15:  x4 = x3
       14:  x5 = x2
       13:  nop
       12:  if (x5 <ls x1) goto 11 else goto 2 (prediction: none)
       11:  x8 = long32signed(x4)
       10:  x10 = x5
        9:  x11 = x10 <<l 1
        8:  x12 = x10 <<l 3
        7:  x9 = x11 +l x12
        6:  x7 = x8 +l x9
        5:  x4 = lowlong(x7)
        4:  x5 = x5 +l 1
        3:  goto 12
        2:  x6 = x4
        1:  return x6
    }

Idéalement, comme "lowlong" commute avec les opérations sur les "long", (en arithmétique modulo), on aurait envie d'écrire ça:

    mul10(x3, x2, x1) {
           x4 = x3
           x5 = x2
           x8 = long32signed(x4)
           x10 = x5
           x11 = x10 <<l 1
           x12 = x10 <<l 3
           x9 = x11 +l x12
    Loop:  // gluing invariant x9=x5 *l 10 | lowlong(x8)=x4 | x5=x5 
           if (x5 <s x1) goto Body else goto End
    Body:
           x8 = x8 +l x9
           x5 = x5 +l 1
           x9 = x9 +l 10
           goto Loop
    End:   x6 = lowlong(x8)
           return x6
    }

**Problème** le gluing invariant ci-dessus `lowlong(x8)=x4` n'est pas syntaxiquement exprimable dans notre vérificateur (il faut une variable à gauche du "=").

En supposant qu'on sache gérer ça (ce qui demanderait une modification non-triviale du processus de vérification), on aurait à vérifier:

- 1ère entrée dans Loop:   `lowlong(long32signed(x3))=x3`

- retour dans Loop:

        lowlong(x8) = x4 => lowlong(x8 +l x5 *l 10)=lowlong(long32signed(x4) +l x5 *l 10)

C'est comment vérifier une telle implication par exécution symbolique qui n'est pas très clair... Je propose une alternative ci-dessous via les invariants d'histoire...

### Appliquer une strength-reduction naïve en introduisant une variable "zombie".

On a l'idée d'introduire des variables auxiliaires en tant que variables "zombies" (ie. des morts qui vont être réveillés prochainement) initialisées à `Vundef`. Ensuite, on peut imaginer une passe certifiée (zombi\_wakeup) qui remplace ces `Vundef` par des expressions quelconques (mais qui n'ont pas le droit d'échouer). Le plus simple est d'ajouter une opération spéciale `zombie op` en BTL qui emballe n'importe quelle opération `op` -- pour trapper comme `op` mais en retournant `Vundef`. La passe zombi\_wakeup élimine donc juste `zombie`. La vérif de l'introduction des zombies peut se faire par exécution symbolique. Ci-dessous, `x17` est la variable zombie: elle est destinée à être l'équivalent du `x8` de la strength-reduction à la main. Elle est introduite pendant une étape de strength-reduction naïve (ou incomplète) de façon à entrelacer les calculs zombies avec ceux de la strength-reduction... 

    mul10(x3, x2, x1) {
           x4 = x3
           x5 = x2
           x10 = x5
           x11 = x10 <<l 1
           x12 = x10 <<l 3
           x9 = x11 +l x12
           x17 = zombie (long32signed(x4))
    Loop:   // gluing invariant x9=x5 *l 10 | x17=SVundef | x4=x4 | x5=x5
           if (x5 <s x1) goto Body else goto End
    Body:
           x8 = long32signed(x4)
           x7 = x8 +l x9
           x17 = zombie(x17 +l x9)
           x4 = lowlong(x7)
           x5 = x5 +l 1
           x9 = x9 +l 10
           goto Loop
    End:   x6 = x4
           return x6
    }

Dans l'exécution symbolique on interprète directement `zombie op` comme `SVundef` (après avoir éventuellement trapper comme op): l'invariant sur `x17` est donc triviale.

Ici, la strength-reduction n'a lieu que sur des `long`.

### Zombi\_wakeup

C'est une passe certifiée dédiée qu'il faudra écrire.
On fait l'élimination des `zombie`.
Normalement, ça ne devrait pas être compliqué à montrer: c'est juste une simulation `lessdef` classique.

### Elimination des variables inutiles

On élimine `x8` (remplacé par `x17`) et `x4` devenu inutile, via un invariant d'histoire.

    mul10(x3, x2, x1) {
           x4 = x3
           x5 = x2
           x10 = x5
           x11 = x10 <<l 1
           x12 = x10 <<l 3
           x9 = x11 +l x12
           x17 = long32signed(x4)
    Loop:  // history invariant x4=lowlong(x17)
           // gluing invariant x9=x9 | x17=x17 | x5=x5
           if (x5 <s x1) goto Body else goto End
    Body:
           x17 = x17 +l x9
           x5 = x5 +l 1
           x9 = x9 +l 10
           goto Loop
    End:   x6 = lowlong(x17)
           return x6
    }

Ici la partie "gluing" est essentiellement triviale.
Pour la partie "histoire",  on aura à prouver

- entrée dans Loop: `x3=lowlong(long32signed(x3))`

- retour dans Loop: `lowlong(long32signed(lowlong(x17)) +l x9)=lowlong(x17 +l x9)`

Bref, pour vérifier ça, il faut appliquer des règles de commutations des `lowlong` sur les opérations arithmétiques...  Faut voir à quel point la combinaison de toutes ces règles de réécritures est compliquée !
