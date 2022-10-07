Require Import Coqlib Compopts.
Require Import AST Integers Floats Values Memory Globalenvs.
Require Import Op RTL ZIntervalDomain.

Definition filter_static_condition (cond: condition) (vl: list ival): list ival := vl.

Definition eval_static_condition  (cond: condition) (vl: list ival): ibool := Btop.

Definition eval_static_operation (op: operation) (vl: list ival): ival := Itop.

Section SOUNDNESS.
Variable genF genV: Type.  
Variable ge: Genv.t genF genV.
Variable sp: block.

Theorem filter_static_condition_sound:
  forall cond vargs m aargs
         (MATCH : list_forall2 vmatch vargs aargs)
         (COND : (eval_condition cond vargs m) = Some true),
    (list_forall2 vmatch vargs (filter_static_condition cond aargs)).
Proof.
  induction 1; intros; constructor; auto.
Qed.

Theorem eval_static_condition_sound:
  forall cond vargs m aargs,
  list_forall2 vmatch vargs aargs ->
  cmatch (eval_condition cond vargs m) (eval_static_condition cond aargs).
Proof.
  constructor.
Qed.

Hint Resolve eval_static_condition_sound : ival.

Theorem eval_static_operation_sound:
  forall op vargs m vres aargs,
  eval_operation ge (Vptr sp Ptrofs.zero) op vargs m = Some vres ->
  list_forall2 vmatch vargs aargs ->
  vmatch vres (eval_static_operation op aargs).
Proof.
  constructor.
Qed.

End SOUNDNESS.

Arguments eval_static_operation_sound {genF genV}.
