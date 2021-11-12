# Some notes about our work and current development ideas on BTL

BTL (stands for "Block Transfer Language") aims to be an IR dedicated to defensive certification of
middle-end optimizations (before register allocation). It provides a CFG of "loop-free" blocks,
where each block is run in one step emitting at most a single observational event.

The local optimizations (i.e. preserving "locally" the semantics of such blocks) would be checked by
symbolic execution with rewriting rules. Global optimizations (i.e. preserving "globally" the
semantics but not always "locally") require invariants annotations at each block entry.

The main info required from oracles: a "dupmap" mapping block entries (and maybe strategies for
controlling path explosion during symbolic execution -- see below).

## Motivations

Thanks to the thesis work of C. Six, Compcert-KVX (the Verimag fork) already embed a verifier by
symbolic execution. However, the latter was designed to work on superblocks, and to verify the
correctness of a scheduling proposition made by an external oracle.

For some optimizations, such as strength-reduction, code motion, global CSE, and more generally any
global transformation, the verifier of C. Six is not sufficient.

BTL address two distinct issues of the work proposed by C. Six:
- Firstly, our IR aims to enlarge the size of the blocks to be verified (i.e. we would like to
    support a more complicated form of blocks). An _extended basic blocks_ is the maximal loop-free
    sequence of code, such that at most the first node has more than one predecessor: so the block
    does not contain any internal join (TODO except enventually on the exit point). Hence, an
    _extended basic block_ is a maximal _tree_ of nodes, with control entering at its root.
- Secondly, we introduce with BTL the notion of _gluing_ and _history_ invariants (defined below) in
    order to support global optimizations.

Enlarging the size of blocks is useful for intra-block optimizations, such as scheduling, to
provides more oportunities. The interesting point with our approach is that we combine this cutting
into blocks (allowing intra-block optimizations) with invariant verification to support global
transformations. Using blocks even for global transformations might be seen as a strange idea,
because one will have to designed more complex oracle to support this structure, but there are
several arguments that make this idea interesting. Indeed, without such a cutting, one would have to
verify **every** invariants at **each** instruction of the code to certify a global optimization.
On the other hand, the block structure allows us to limit this verification to block entries, and
thus the overall checker will be significantly less costly (see the paper of Leroy and Tristan on
LCM for reference).  Another point is that our approach may be a first step to unify CompCert's
optimizations passes.

In the long term, we may port most of the current optimizations from RTL to BTL (even maybe,
register allocation). However, RTL will probably remain useful for "fine-tuned" duplication that
crosses block boundaries (e.g. Duplicate module) - TODO maybe not so much, but we may change this
sentence later.

Examples of optimizations that we aim to support:
- instruction scheduling
- instruction rewritings (instruction selection)
- branch duplication, "if-lifting" (e.g. side-exit moved up in "traces").
- strength-reduction
- LICM
- CSE
- SSA optimizations

## BTL Syntax

The syntax of a BTL block is sketched below:

```coq
Inductive iblock: Type :=
(* final instructions that stops block execution *)
  | BF (fi: final) (iinfo: inst_info)
(* basic instructions that continues block execution, except when aborting *)
  | Bnop (oiinfo: option inst_info) (* nop instruction *)
  | Bop (op:operation) (args:list reg) (dest:reg) (iinfo: inst_info)
      (** performs the arithmetic operation [op] over the values of registers [args], stores the result in [dest] *)
  (* [...] other basic instructions *)
  | Bseq (b1 b2: iblock)
      (** starts by running [b1] and stops here if execution of [b1] has reached a final instruction or aborted
          or continue with [b2] otherwise *)
  | Bcond (cond:condition) (args:list reg) (ifso ifnot: iblock) (iinfo: inst_info)
      (** evaluates the boolean condition [cond] over the values of registers [args].  
          If the condition is true, it continues on [ifso].
          If the condition is false, it continues on [ifnot].
          [info] is a ghost field there to provide information relative to branch prediction. *)
  .
```

Each block is thus a sequence of instructions (contructed using `Bseq`) terminated by a final (`BF`)
instruction.

An RTL `(Inop pc)` ending a branch of block is encoded by `(Bseq Bnop (Bgoto pc))` (the same
trick appears for conditions).

The BTL function embeds a parameter named `gluemap` (TODO ref), which is a tree containing the
_gluing invariants_ mapping for each block in the function.

BTL blocks constructed by `iblock` are not directly stored in the code tree, but rather encapsulated
in a record (where we remember the first `iblock` instruction as the entry) containing a ghost
field useful for the oracle (TODO ref).

The dynamic semantics of BTL is similar to RTL, except that the step of one instruction is
generalized into the run of one `iblock`.

Remark: as the BTL function contains the gluing invariant mapping for each block, symbolic values
must be defined beforehand. This is done in the `BTL_GluingInvariants.v` file.

## Verifier by symbolic execution

This section explains the theory of our symbolic execution with invariants.

### Data-refinement structure

Before entering in too many details, let's look at the dependency graph of our Coq files (the order
of definitions):

We start by defining the syntax of **symbolic values** and **invariants**, along with some functions
and properties on the invariant's application. This is done in `BTL_GluingInvariants.v`. The next
step is to define the BTL **iblock** syntax (presented above), along with the corresponding
semantics (done in `BTL.v`). These definitions lead us to a notion of states equivalence, defined
in the same file. Finally, the theory of symbolic execution is developed in `BTL_SEtheory.v`.

### Symbolic values

Syntax for symbolic values is defined as follows:

```coq
Inductive sval :=
  | Sinput (r: reg) (hid: hashcode)
  | Sop (op:operation) (lsv: list_sval) (hid: hashcode)
  | Sload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (hid: hashcode)
(** list of symbolic values *)
with list_sval :=
  | Snil (hid: hashcode)
  | Scons (sv: sval) (lsv: list_sval) (hid: hashcode)
(** symbolic memory *)
with smem :=
  | Sinit (hid: hashcode)
  | Sstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) (hid: hashcode)
.
```

Remark: we also introduce the corresponding smart-constructors for "fake" symbolic values, using an
`unknown_hid` value instead of the one provided by hash-consing. Those are used in the abstract
model of symbolic execution, and in rewriting rules (in order to avoid hash-consing handling in
proofs of rewriting rules).
 
The semantics of symbolic values is defined using the option monad, as the execution may fail on
several cases.

The symbolic execution of a whole block is represented by a symbolic state defined as follows:

```coq
(* symbolic state *)
Inductive sstate :=
  | Sfinal (sis: sistate) (sfv: sfval)
  | Scond (cond: condition) (args: list_sval) (ifso ifnot: sstate)
  | Sabort
 .
```

where `sistate` is a Preconditioned Parallel Assignment (PPA) on registers and `sfval` represents a
final instruction.
Hence, a symbolic state represents every possible execution path by a BDD (Binary Decision Diagram)
having on its leafs either a `Sfinal` or a `Sabort` (if a final instruction is missing on the path).

TODO details internal states?

### Invariants

Both history and gluing invariants are sharing the same definitions, and are syntactically
identicals. The only difference between them lies in the interpretation made by our symbolic
execution framework.

#### History Invariants

TODO

#### Gluing Invariants

The notion of Gluing Invariant (GI) was inspired from the Rodin tool
[documentation](https://www3.hhu.de/stups/handbook/rodin/current/html/tut_refinement.html) on
refinement. Such an invariant is added to each block entry, relating source variables to target
variables. The gluing invariant is a map associating to some target variable a symbolic value on the
source variables.

#### Storing and pre-computing information

As mentionned above, the BTL function owns a tree of GI, indexed by the `pc` of the corresponding
block for each GI. This is declared as

```coq
Definition gluemap := PTree.t xglueinv.  (* gluing invariants map *)
```

where `xglueinv` is an encapsulation record for a specific GI, storing global information about
each invariant in a `svinfo` tree along with a correctness property concerning the latter. This
record is a way to pre-compute information on invariants in order to speed up later syntactic
checks. TODO update with compact representation?

```coq
Definition glueinv := PTree.t sval.     (* gluing invariant at one control point *)

Record svinfo: Type := {
  svi_inputs: Regset.t ;
  svi_nomem: bool;
  svi_isinput: option reg;
}.

Definition svinfo_correct (svi: svinfo) (FREEr ISINPUT: reg -> Prop) (FREEM: Prop) : Prop :=
  (forall r, ~Regset.In r (svi_inputs svi) -> FREEr r) /\ (forall r, svi_isinput svi = Some r -> ISINPUT r) /\ (svi_nomem svi = true -> FREEM).

Record xglueinv:= {
  the_gi:> glueinv;
  svinfos: PTree.t svinfo;
  svinfos_correct: forall r sv, the_gi r = Some sv -> 
   exists svi, svinfos!r = Some svi /\ svinfo_correct svi (svfree sv) (fun r => only_live_input r sv) (svfreem sv) 
}.
```

#### Syntactic properties on GI

We define an inductive predicate `only_live_input r sv` stating that `r` is mapped in GI as a
live variable (in others words, GI must map `r` to a `Sinput r hid` symbolic value).
Remark: the GI at the function entry-point should only contain liveness information.

As GI is an option map type, if there is no mapping for a target variable `x`, then we consider it
as dead.

The correctness of a GI is also relying on some recursively computed predicates:
- `svfree sv r` ensures that `r` is not used (is "free") in `sv`.
- `svfreem sval` ensures that `sv` does not depend on memory.

Both above predicates are then generalized using a universal quantifier on GI as `gifree gi res`
and `gifreem gi` properties, respectively.

#### Semantic properties on GI

We define a property, `match_gi ctx gi rs`, stating that under context `ctx`, every register `r`
which is defined in `gi` must symbolically evaluate to `rs#r`.

If every `gi`'s defined register evaluates to something without failure, then the `gi_ok` predicate
is said to be valid.

#### Clobbered registers in GI

Some instructions, such as calls and builtins, can clobber a register by writing their result.
Let `res` be a result register clobbered by a call or a builtin; we introduce a predicate stating
that:

```coq
Record clobbered_compat (gi: glueinv) (res: reg): Prop := { 
  res_is_free: gifree (gi_remove res gi) res;
  mem_is_free: gifreem (gi_remove res gi);
  res_only_live: forall sv, gi!res = Some sv -> only_live_input res sv
}.
```

#### Notion of liveness and regset equivalence modulo liveness

Reusing our GI structure - which is an option map -, we represent the liveness of a register `r` by
ensuring that `r` is defined in the GI map. We can thus build a frame of live registers, and use it
to write an equivalence (modulo liveness) property on regsets:

```coq
Definition eqlive_reg (frame: reg -> Prop) (rs1 rs2: regset): Prop :=
 forall r, (frame r) -> rs1#r = rs2#r.
```

The above definition is then reused to define a notion of state equivalence modulo liveness.

### Context of execution

The semantics of symbolic execution is parametrized by the context of the execution of the target
block. This includes the environment for identifiers, the stack pointer, and the initial registers
and memory states. However, as the RTL function is sometimes needed in the execution of final values
(e.g. in calls), we define another context which additionally links the function.

To demonstrate several preservation properties on contexts, we build a "dual" simulation context
containing both environment (from source and target block - along with a matching property between
them) where the others elements (i.e. the stack pointer, and the registers and memory states) are
shared.

As the context will change (from the source to the transformed context) when applying the invariant
on the source block, the final simulation property relates only to the context of the
transformed block. Thanks to the above-mentionned "dual" context, along with the preservations
lemmas, we are able to prove correct this context switch.

A high-level view of this simulation diagram is represented below:

```
             GI_app
   S / T --------------->
     |                  |
     |                  |
 SE  |                  |  SE
     |                  |
     |                  |
     \/                 \/
     ------------> S' ~ T'
        GI_app

where:
  * S / S' and T / T' = Source (resp. Transformed) block before / after simulation
  * SE = Symbolic Execution
  * GI_app = Gluing Invariant application
```
