Require Import Coqlib Compopts.
Require Import AST Integers Floats Values Memory Globalenvs.
Require Import Op RTL ZIntervalDomain.

Definition filter_static_condition (cond: condition) (vl: list ival): list ival :=
  match cond, vl with
  | (Ccomp Ceq | Ccompu Ceq), v1 :: v2 :: nil =>
      let v := iglb v1 v2 in
      v :: v :: nil
  | (Ccompimm Ceq n | Ccompuimm Ceq n), v1 :: nil =>
      (iglb v1 (intconst n))::nil
  | _, _ => vl
  end.

Theorem filter_static_condition_sound:
  forall cond vargs m aargs
         (MATCH : list_forall2 vmatch vargs aargs)
         (COND : (eval_condition cond vargs m) = Some true),
     (list_forall2 vmatch vargs (filter_static_condition cond aargs)).
Proof.
  intros.
  destruct cond; cbn in *; try discriminate ; auto.
  all: destruct c; cbn in *; try discriminate; auto.
  all: destruct aargs as [ | a1 [ | a2 [ | ]]]; try discriminate;
    destruct vargs as [ | v1 [ | v2 [ | ]]]; try discriminate;
    repeat constructor; inv MATCH; try inv H4; auto.

  1, 2,3,4: destruct v1; destruct v2; cbn in COND; try discriminate;
    inv COND; apply Int.same_if_eq in H0;
  subst i0; apply vmatch_glb; assumption.
  1, 2: destruct v1; cbn in COND; try discriminate;
    inv COND; apply Int.same_if_eq in H0;
  subst; apply vmatch_glb; auto; constructor; auto with ival.
Qed.

Definition eval_static_operation (op: operation) (vl: list ival): ival :=
  match op, vl with
  | Omove, v1::nil => v1
  | Ocopy _, v1::v2::nil => Itop
  | Ointconst n, nil => intconst n
  | Olongconst n, nil => longconst n
  | _, _ => Ibot
  end.
