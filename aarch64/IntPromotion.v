(* PLACEHOLDER for the architectures where IntPromotion is not implemented. *)

Require Import Coqlib.
Require Import Op.
Require Import Values.
Require Import IntPromotionCommon.
Require Import ZIntervalDomain.

Definition promote_op (op : operation) : op_promotion := OpNoProm.
Inductive promotable_op : operation -> list val -> Prop :=.
Definition is_promotable_op (op : operation) (args : list ival) : bool := false.

Definition promote_condition (cond : condition) : option condition := None.
Inductive promotable_condition : condition -> list val -> Prop :=.
Definition is_promotable_condition (cond : condition) (args : list ival) : bool := false.

(** Soundness *)

Lemma promote_op_sound F V ge sp (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) m v
  (PBL  : promotable_op op vl)
  (POP  : promote_op op = OpProm op' pargs pres)
  (EVAL : @eval_operation F V ge sp op vl m = Some v):
  eval_operation ge sp op' (map promote_valb (combine pargs vl)) m = Some (promote_valb (pres, v)).
Proof.
  inversion PBL.
Qed.

Lemma is_promotable_op_sound op args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PROM  : is_promotable_op op iargs = true):
  promotable_op op args.
Proof.
  discriminate PROM.
Qed.

Lemma promote_condition_sound (cond cond' : condition) (vl : list val) m b
  (PBL  : promotable_condition cond vl)
  (PCD  : promote_condition cond = Some cond')
  (EVAL : eval_condition cond vl m = Some b):
  eval_condition cond' (map promote_val vl) m = Some b.
Proof.
  inversion PBL.
Qed.

Lemma is_promotable_condition_sound cond args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PROM  : is_promotable_condition cond iargs = true):
  promotable_condition cond args.
Proof.
  discriminate PROM.
Qed.
