(* PLACEHOLDER for the architectures where IntPromotion is not implemented. *)

Require Import Coqlib.
Require Import Op.
Require Import Values.
Require Import IntPromotionCommon.
Require Import ZIntervalDomain.

Definition promote_op (op : operation) : op_promotion := OpNoProm.
Definition is_promotable_op (op : operation) (args : list ival) : bool := false.

Definition promote_condition (cond : condition) : option condition := None.
Definition is_promotable_condition (cond : condition) (args : list ival) : bool := false.

(** Soundness *)

Lemma promote_op_sound F V ge sp m op args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PBL   : is_promotable_op op iargs = true):
  exists op' pargs pres,
    promote_op op = OpProm op' pargs pres /\
    @promotable_op F V ge sp m op op' pargs pres args.
Proof.
  discriminate PBL.
Qed.

Lemma promote_condition_sound m cond args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PBL   : is_promotable_condition cond iargs = true):
  exists cond',
    promote_condition cond = Some cond' /\
    promotable_condition m cond cond' args.
Proof.
  discriminate PBL.
Qed.

Global Opaque promote_op        is_promotable_op
              promote_condition is_promotable_condition.
