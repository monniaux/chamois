![](http://www-verimag.imag.fr/~boulme/pub/chamois.png)

# Chamois Arsene

Chamois Arsene is a fork of CompCert, the formally verified C compiler.

## Overview
The CompCert C verified compiler is a compiler for a large subset of the
C programming language that generates code for the PowerPC, ARM, x86 and
RISC-V processors.

The distinguishing feature of CompCert is that it has been formally
verified using the Coq proof assistant: the generated assembly code is
formally guaranteed to behave as prescribed by the semantics of the
source C code.

For more information on CompCert (authors, supported platforms, supported C
features, installation instructions, using the compiler, etc), please
refer to the [Web site](https://compcert.org/) and especially
the [user's manual](https://compcert.org/man/).

## Chamois Arsene version 

Chamois Arsene is an extension of [Chamois CompCert](https://gricad-gitlab.univ-grenoble-alpes.fr/certicompil/Chamois-CompCert) with security counter-measures [described here](https://certicompil.gricad-pages.univ-grenoble-alpes.fr/Chamois-Arsene).

Chamois CompCert is a version of CompCert with additions from [Verimag](https://www-verimag.imag.fr) and previously from [Kalray](https://www.kalrayinc.com/) (a chamois is a fast and agile caprine, very common in French Alps).

Main features of Chamois CompCert:

* A companion benchmarking toolkit provided on [the Chamois-Benchs repository](https://gricad-gitlab.univ-grenoble-alpes.fr/certicompil/chamois-benchs).
* A backend for the Coolidge VLIW KVX processor.
* Postpass scheduling passes for KVX and ARMv8 (aarch64) along with a
  preprocessing peephole optimizer.
* Improved subexpression elimination: two passes CSE2 and CSE3. Both go through
  loops and feature a small alias analysis.
* A generic prepass scheduling optimizer with a multi-purpose preprocessing
  front-end: rewritings, register renaming, if-lifting and some generic code
  transformations such as loop-rotation, loop-unrolling, or tail-duplication.
* A pass of Lazy Code Transformations (Lazy Code Motion and Lazy Strength Reduction).
* A profiling system: see [`OPTIM_PROFILING.md`](OPTIM_PROFILING.md) for details.
* Static branch prediction.
  _The branch prediction is basic, it annotates each `Icond` node by an `option bool`. A `Some true` annotation indicates we predict the branch will be taken. `Some false` indicates the fallthrough case is predicted. `None` indicates we could not predict anything, and are not sure about which control will be preferred._
* `-ftracelinearize` uses the branch prediction information to linearize LTL basic blocks in a slightly better way (in the `Linearize` phase).
* "Canaries" for stack protection (`-fstack-protector`, `-fstack-protector-all`) on x86(-64), RISC-V, ARM and AArch64
* And some experimental features that are work in progress.

_Please refer to the resources listed below for more information._
	
The people responsible for this version are

* Sylvain Boulmé (Grenoble-INP, Verimag)
* David Monniaux (CNRS, Verimag)
* Léo Gourdin (UGA, Verimag)
* Basile Pesin (UGA, Verimag)
* Benjamin Bonneau (ENS-PSL, UGA, Verimag)
* Alexandre Bérard (Framatome, UGA, Verimag).

and formerly

* Cyril Six (Phd 2018-2021, Kalray)

with contributions of:

* Justus Fasse (M2R UGA 2021, now at KU Leuven).
* Pierre Goutagny and Nicolas Nardino (L3 ENS-Lyon 2021).

## Installing

Please follow the instructions in [`INSTALL.md`](INSTALL.md)

## Docs on Chamois Arsene

* [The documentation of the Chamois Arsene, generated from the Coq sources, for the RISCV-32 backend](https://certicompil.gricad-pages.univ-grenoble-alpes.fr/Chamois-Arsene).
* See other docs in [Chamois CompCert](https://gricad-gitlab.univ-grenoble-alpes.fr/certicompil/Chamois-CompCert).

## License
CompCert is not free software.  This non-commercial release can only
be used for evaluation, research, educational and personal purposes.
A commercial version of CompCert, without this restriction and with
professional support and extra features, can be purchased from
[AbsInt](https://www.absint.com).  See the file `LICENSE` for more
information.

## Copyright
The CompCert verified compiler is Copyright Institut National de
Recherche en Informatique et en Automatique (INRIA) and 
AbsInt Angewandte Informatik GmbH.

The additions are Copyright Grenoble-INP, CNRS and Kalray.

## Contact
General discussions on CompCert take place on the
[compcert-users@inria.fr](https://sympa.inria.fr/sympa/info/compcert-users)
mailing list.

For inquiries on the commercial version of CompCert, please contact
info@absint.com

For inquiries on the Verimag-specific additions, contact the researchers.
