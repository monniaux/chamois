Require Import Op.
Require Import BTL_SEtheory BTL_SEsimuref BTL_SEsimplify.

Import SvalNotations.

(* Main proof of simplification *)

Lemma rewrite_ops_correct RRULES ctx op lsv iinfo l hlsv fsv pre args: forall
   (H: rewrite_ops RRULES op lsv iinfo = Some (fsv, pre))
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args)
   (PRE: Forall (eval_okclause ctx) pre),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
Proof.
  unfold rewrite_ops; simpl.
  intros H ? ? ?.
  congruence.
Qed.
Global Opaque rewrite_ops.

Theorem rewrite_cbranches_correct RRULES hrs c1 l1 iinfo ctx sis c2 l2 pre l3: forall
  (H: rewrite_cbranches RRULES hrs c1 l1 iinfo = Some ((c2, l2), pre))
  (REF: ris_refines_ok ctx hrs sis)
  (PRE: Forall (eval_okclause ctx) pre)
  (LMAP: lmap_sv sis l1 = Some l3),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 l3.
Proof.
  discriminate 1.
Qed.
Global Opaque rewrite_cbranches.
