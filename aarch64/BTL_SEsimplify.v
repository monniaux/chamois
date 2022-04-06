Require Import Coqlib Floats Values Memory.
Require Import Integers.
Require Import Op Registers.
Require Import BTL_SEtheory.
Require Import BTL_SEsimuref.

Import SvalNotations.

(** Target op simplifications using "fake" values *)

Definition target_op_simplify (op: operation) (lsv: list sval): option sval :=
  None.

Definition target_cbranch_expanse (prev: ristate) (cond: condition) (args: list reg) : option (condition * list_sval) :=
  None.

(* Main proof of simplification *)

Lemma target_op_simplify_correct ctx op lsv l hlsv fsv args: forall
   (H: target_op_simplify op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
Proof.
  unfold target_op_simplify; simpl.
  intros H ? ? ?.
  congruence.
Qed.
Global Opaque target_op_simplify.

Lemma target_cbranch_expanse_nofail hrs c1 l1 ctx sis c2 l2: forall
  (TARGET: target_cbranch_expanse hrs c1 l1 = Some (c2, l2))
  (REF: ris_refines ctx hrs sis)
  (OK: ris_ok ctx hrs)
  (LMAP: lmap_sv sis l1 = None),
  False.
Proof.
  unfold target_cbranch_expanse, eval_scondition; simpl.
  intros H ? ?.
  congruence.
Qed.

Lemma target_cbranch_expanse_correct hrs c1 l1 ctx sis c2 l2 l3: forall
  (TARGET: target_cbranch_expanse hrs c1 l1 = Some (c2, l2))
  (REF: ris_refines ctx hrs sis)
  (OK: ris_ok ctx hrs)
  (LMAP: lmap_sv sis l1 = Some l3),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 l3.
Proof.
  unfold target_cbranch_expanse; simpl.
  intros H ? ?.
  congruence.
Qed.
Global Opaque target_cbranch_expanse.
