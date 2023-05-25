#!/bin/bash

../../ccomp -S -flct -flct-trap **/*.c -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollbody 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -flooprotate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing


../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -funrollbody 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -flooprotate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollbody 400 -flooprotate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollbody 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -flooprotate 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing

#ABC
#ABD
#ACD
#BCD
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -funrollbody 400 -flooprotate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -funrollbody 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -flooprotate 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing
../../ccomp -S -flct -flct-trap **/*.c -funrollbody 400 -flooprotate 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing

../../ccomp -S -flct -flct-trap **/*.c -funrollsingle 400 -funrollbody 400 -flooprotate 400 -ftailduplicate 400 -fno-cse3 -fno-cse -fstruct-passing
