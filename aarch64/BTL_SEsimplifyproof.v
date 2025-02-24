(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Hugo Strappazzon   VERIMAG, UGA                   *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Rozeanne Madondo   VERIMAG, UGA                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

Require Import Op.
Require Import BTL_SEtheory BTL_SEsimuref BTL_SEsimplify.
Require Import Integers Floats Op Registers Values.
Require Import Coqlib OptionMonad.
Require Import FunInd.

Import Notations.
Import IntPromotionCommon IntPromotion.
Import SvalNotations.
Import PureComparisons.

(** * Proofs for affine operations *)

(** Theory of affine values *)

Lemma mull_two_addl l:
  Val.mull (Vlong (Int64.repr 2)) (Vlong l) = Val.addl (Vlong l) (Vlong l).
Proof.
  unfold Val.addl, Val.mull, Int64.mul, Int64.add.
  rewrite Int64.unsigned_repr. 2: cbn; lia.
  replace 2 with (Z.succ 1) by auto.
  rewrite Z.mul_comm, <- Zmult_succ_r_reverse, Z.mul_1_r; reflexivity.
Qed.

Lemma addl_neutral_protected v1 v2:
  Val.addl v1 v2 = Val.addl v1 (Val.addl v2 (Vlong Int64.zero)).
Proof.
  unfold Val.addl. simplify_option;
  try rewrite (Int64.add_commut _ Int64.zero), Int64.add_zero_l; auto.
  replace (Ptrofs.of_int64 Int64.zero) with (Ptrofs.zero) by auto.
  intros; rewrite Ptrofs.add_assoc, Ptrofs.add_zero_l. reflexivity.
Qed.

Lemma mull_shll_lone v n:
  Int.ltu n Int64.iwordsize' = true ->
  Val.mull v (Vlong (Int64.shl' Int64.one n)) = Val.shll v (Vint n).
Proof.
  unfold Val.mull, Val.shll; autodestruct.
  intros _ LTU; rewrite LTU; clear LTU; f_equal.
  symmetry; apply Int64.shl'_mul.
Qed.

Local Open Scope hashlist_full.
Local Open Scope option_monad_scope.
Import ListNotations.

(** Decomposing properties about affine symbolic values *)

Remark select_op_aff64_aarch64_correct op:
    select_op_aff64_aarch64 op = true -> op = Oaddl.
Proof.
  functional inversion 1. reflexivity.
Qed.

Remark is_aff64_aarch64_correct sv op lsv sv0:
  is_aff64_aarch64 sv = Some (op, lsv, sv0) ->
  exists hid, sv = Sfoldr op lsv sv0 hid /\ select_op_aff64_aarch64 op = true.
Proof.
  functional inversion 1.
  ecase select_op_aff64_aarch64_correct; eauto.
Qed.

Remark find_subterm_aff64_aarch64_inl sv l:
  find_subterm_aff64_aarch64 sv = Some (inl l) ->
  exists h1 h2, sv = Sop ( Olongconst l) [ \ h1 ] h2.
Proof.
  functional inversion 1. eauto.
Qed.

Remark find_term_const_aff64_aarch64_correct sv1 sv2: forall l sv3,
  find_term_const_aff64_aarch64 sv1 sv2 = Some (l, sv3) ->
  exists h1 h2,
    sv1 = Sop (Olongconst l) [ \ h1 ] h2 /\ sv2 = sv3 \/
    sv2 = Sop (Olongconst l) [ \ h1 ] h2 /\ sv1 = sv3.
Proof.
  unfold find_term_const_aff64_aarch64.
  destruct (find_subterm_aff64_aarch64 sv1) as [[l1|rsv1]|] eqn:ST1.
  2,3: destruct (find_subterm_aff64_aarch64 sv2) as [[l2|rsv2]|] eqn:ST2.
  3,4,6,7: congruence.
  all: intros ? ? HI; inv HI.
  1:
    apply find_subterm_aff64_aarch64_inl in ST1 as (h1' & h2' & SV1); subst;
    do 2 eexists; left; auto.
  all:
    apply find_subterm_aff64_aarch64_inl in ST2 as (h1' & h2' & SV2); subst;
    do 2 eexists; right; auto.
Qed.

  
(** Affine accumulation properties *)

Definition accv_aff64_aarch64 v1 v2 := Val.addl v1 v2.

Remark accv_aff64_aarch64_eval: forall ctx v1 v2 op,
  select_op_aff64_aarch64 op = true ->
  eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm1 ctx) =
  Some (accv_aff64_aarch64 v1 v2).
Proof.
  intros ctx v1 v2 op. intros SEL. apply select_op_aff64_aarch64_correct in SEL. subst.
  simpl. reflexivity.
Qed.
Local Hint Resolve accv_aff64_aarch64_eval: core.

Remark accv_aff64_aarch64_commut: forall v1 v2,
  accv_aff64_aarch64 v1 v2 = accv_aff64_aarch64 v2 v1.
Proof.
  unfold accv_aff64_aarch64; intros; rewrite Val.addl_commut; auto.
Qed.
Local Hint Resolve accv_aff64_aarch64_commut: core.

Remark accv_aff64_aarch64_assoc: forall v1 v2 v3,
  accv_aff64_aarch64 v1 (accv_aff64_aarch64 v2 v3) =
  accv_aff64_aarch64 (accv_aff64_aarch64 v1 v2) v3.
Proof.
  unfold accv_aff64_aarch64. intros v1 v2 v3.
  rewrite <- Val.addl_assoc. reflexivity.
Qed.
Local Hint Resolve accv_aff64_aarch64_commut: core.

Remark accv_mul_increment ctx sv1 sv2 sv3 sv4 i:
  find_mul_aff64_aarch64 sv1 = Some (i, sv2) ->
  sv1 = sv3 /\ sv2 = sv4 \/ sv1 = sv4 /\ sv2 = sv3 ->
  eval_sval ctx (build_mul_aff64_aarch64 (build_const_aff64_aarch64 
    (Int64.add Int64.one i)) sv2) =
  (SOME v1 <- eval_sval ctx sv3
      IN SOME v2 <- eval_sval ctx sv4 IN Some (accv_aff64_aarch64 v1 v2)).
Proof.
  functional inversion 1.
  ecase find_term_const_aff64_aarch64_correct as (h5 & h6 & [C|C]). eassumption.
  all:
    decompose [and] C; subst; clear C; intros [[C1 C2]|[C1 C2]]; subst;
    simpl; repeat (autodestruct; simpl).
  all:
    intros _ _; do 2 f_equal;
    rewrite Int64.mul_add_distr_l, Int64.mul_commut, Int64.mul_one; auto;
    try rewrite (Int64.mul_commut i0 i); auto;
    rewrite Int64.add_commut; auto.
Qed.

(** Affine scale properties *)

Definition scalev_aff64_aarch64 l v := Val.mull l v.

Remark scalev_aff64_aarch64_distr: forall ctx op vl v1 scv1 v2,
  select_op_aff64_aarch64 op = true -> 
  scalev_aff64_aarch64 vl v1 = scv1 ->
  eval_operation (cge ctx) (csp ctx) op [scv1; scalev_aff64_aarch64 vl v2]
     (cm1 ctx) =
  (SOME vr <- eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm1 ctx)
     IN Some (scalev_aff64_aarch64 vl vr)).
Proof.
  intros ctx op vl v1 scv1 v2. intro SEL.
  apply select_op_aff64_aarch64_correct in SEL; subst; simpl.
  intros SCL. inv SCL.
  unfold scalev_aff64_aarch64. rewrite Val.mull_addl_distr_r.
  reflexivity.
Qed.
Local Hint Resolve scalev_aff64_aarch64_distr: core.

Remark scale_aff64_aarch64_correct: forall ctx l sv,
  eval_sval ctx (scale_aff64_aarch64 l sv) = 
  (SOME v <- eval_sval ctx sv IN Some (scalev_aff64_aarch64 (Vlong l) v)).
Proof.
  intros ctx l sv.
  unfold scale_aff64_aarch64.
  destruct (find_mul_aff64_aarch64 _) eqn: FIND1;
  [ destruct p | destruct (find_subterm_aff64_aarch64 _) as [[|]|] eqn:FIND2 ].
  - (* sv2 = mul *)
    functional inversion FIND1.
    ecase find_term_const_aff64_aarch64_correct as (h6 & h7 & [C|C]). eassumption.
    all: decompose [and] C; clear C; subst; simpl; autodestruct.
    all: intros _; f_equal; fold (Val.mull (Vlong l) (Vlong i)).
    all: rewrite Val.mull_assoc; auto.
    rewrite (Val.mull_commut v _); auto.
  - (* sv2 = const *)
    apply find_subterm_aff64_aarch64_inl in FIND2 as (h3 & h4 & SV); subst.
    simpl; f_equal.
  - (* sv2 = input *)
    functional inversion FIND2; subst; reflexivity.
  - (* sv2 = unknown *)
    simpl; autodestruct.
Qed. 
Local Hint Resolve scale_aff64_aarch64_correct: core.

(** Compare, merge, and "acc0" (addition over the constant term of Sfoldr) *)

Lemma compare_aff64_aarch64_correct ctx sv1 sv2 sv3:
  compare_aff64_aarch64 sv1 sv2 = Eq ->
  merge_aff64_aarch64 sv1 sv2 = Some sv3 ->
  eval_sval ctx (sv3) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff64_aarch64 v1 v2)).
Proof.
  unfold compare_aff64_aarch64, merge_aff64_aarch64.
  destruct (find_mul_aff64_aarch64 sv1) eqn:FIND1;
  destruct (find_mul_aff64_aarch64 sv2) eqn:FIND2;
  try destruct p; try destruct p0;
  intros FCMP HI; inv HI;
  apply fast_cmp_Eq_correct in FCMP; subst; eauto with wlp.
  2,3: eapply accv_mul_increment; eauto.
  - (* mul * mul *)
    functional inversion FIND1.
    functional inversion FIND2.
    subst.
    eapply find_term_const_aff64_aarch64_correct in H  as (h8  & h9  & SV1).
    eapply find_term_const_aff64_aarch64_correct in H2 as (h10 & h11 & SV2).
    decompose [or and] SV1; decompose [or and] SV2; clear SV1 SV2; subst; simpl.
    all:
      repeat autodestruct; intros; unfold accv_aff64_aarch64; f_equal;
      fold (Val.addl (Vlong i) (Vlong i0));
    rewrite Val.mull_addl_distr_l; trivial.
    + rewrite (Val.mull_commut (Vlong i0) v); reflexivity.
    + rewrite (Val.mull_commut (Vlong i) v); reflexivity.
    + rewrite (Val.mull_commut (Vlong i) v), (Val.mull_commut (Vlong i0) v);
      reflexivity.
  - (* general case *)
    destruct (find_subterm_aff64_aarch64 sv2) as [[|]|]eqn:FIND; try congruence.
    clear FIND; inv H0.
    simpl. repeat (autodestruct; simpl). intros _ _; f_equal.
    apply mull_two_addl.
Qed.
Local Hint Resolve compare_aff64_aarch64_correct: core.

Lemma acc0_aff64_aarch64_correct: forall ctx sv1 sv2,
  eval_sval ctx (acc0_aff64_aarch64 sv1 sv2) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff64_aarch64 v1 v2)).
Proof.
  unfold acc0_aff64_aarch64; intros.
  destruct (find_subterm_aff64_aarch64 sv1) as [[l1|rsv1]|] eqn:ST1.
  destruct (find_subterm_aff64_aarch64 sv2) as [[l2|rsv2]|] eqn:ST2.
  { apply find_subterm_aff64_aarch64_inl in ST1 as (h1 & h2 & SV1).
    apply find_subterm_aff64_aarch64_inl in ST2 as (h3 & h4 & SV2).
    subst; unfold build_const_aff64_aarch64; simpl.
    unfold accv_aff64_aarch64; simpl; reflexivity. }
  all: simpl; do 2 autodestruct.
Qed.
Local Hint Resolve acc0_aff64_aarch64_correct: core.

(** Convertion of symbolic values to affine terms *)

Remark foldrof_aff64_aarch64_break sv op lsv sv0:
  foldrof_aff64_aarch64 sv = (op, lsv, sv0) ->
  is_aff64_aarch64 sv = Some (op, lsv, sv0) \/
  (exists l, find_subterm_aff64_aarch64 sv = Some (inl l) /\
    op = op_aff64_aarch64 /\ lsv = fSnil /\ sv0 = build_const_aff64_aarch64 l) \/
  let lsv' := build_flsv_single sv in
  (op, lsv, sv0) = (op_aff64_aarch64, lsv', build_const_aff64_aarch64 Int64.zero).
Proof.
  unfold foldrof_aff64_aarch64; repeat autodestruct; intros; subst; inv H; auto.
  right; left; exists i; auto.
Qed.

Lemma foldrof_aff64_aarch64_correct ctx sv1 sv2 v1 v2 op1 op2 lsv1 lsv2 sv0_1 sv0_2:
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  foldrof_aff64_aarch64 sv1 = (op1, lsv1, sv0_1) ->
  foldrof_aff64_aarch64 sv2 = (op2, lsv2, sv0_2) ->
  exists v1' v2',
    eval_sval ctx (fSfoldr op1 lsv1 sv0_1) = Some v1' /\
    eval_sval ctx (fSfoldr op2 lsv2 sv0_2) = Some v2' /\
    accv_aff64_aarch64 v1 v2 = accv_aff64_aarch64 v1' v2'.
Proof.
  intros ESV1 ESV2 F1 F2.
  apply foldrof_aff64_aarch64_break in F1.
  apply foldrof_aff64_aarch64_break in F2.
  decompose [or] F1; decompose [or] F2; clear F1; clear F2.
  - (* foldr + foldr *)
    apply is_aff64_aarch64_correct in H as (h1 & SVA1 & _).
    apply is_aff64_aarch64_correct in H0 as (h2 & SVA2 & _).
    subst; eauto.
  - (* foldr + const *)
    apply is_aff64_aarch64_correct in H as (h1 & SVA & _).
    destruct H1 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_aarch64_inl in ST as (h2 & h3 & SVC).
    exists v1; eexists; split; subst; auto; clear ESV1.
    simpl in *; inv ESV2; split; auto.
  - (* foldr + unknown *)
    apply is_aff64_aarch64_correct in H as (h1 & SVA & _).
    simpl in H1. inv H1. exists v1; eexists; split; subst; auto; clear ESV1.
    simpl; rewrite ESV2; simpl; split; [ f_equal |].
    apply addl_neutral_protected.
  - (* const + foldr *)
    apply is_aff64_aarch64_correct in H as (h1 & SVA & _).
    destruct H0 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_aarch64_inl in ST as (h2 & h3 & SVC).
    eexists; exists v2; split; subst; auto; clear ESV2.
    simpl in *; inv ESV1; split; auto.
  - (* const + const *)
    destruct H0 as (l1 & ST1 & D1); destruct H1 as (l2 & ST2 & D2).
    decompose [and] D1; decompose [and] D2; clear D1; clear D2.
    apply find_subterm_aff64_aarch64_inl in ST1 as (h1 & h2 & SVC1).
    apply find_subterm_aff64_aarch64_inl in ST2 as (h3 & h4 & SVC2).
    subst; simpl; eauto.
  - (* const + unknown *)
    destruct H0 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_aarch64_inl in ST as (h1 & h2 & SVC).
    simpl in H1; inv H1. simpl. rewrite ESV2; simpl.
    do 2 eexists; split; [| split ]; eauto.
    apply addl_neutral_protected.
  - (* unknown + foldr *)
    apply is_aff64_aarch64_correct in H as (h1 & SVA & _).
    simpl in H0. inv H0. eexists; exists v2; split; [| split; [ auto |] ].
    simpl; rewrite ESV1; simpl; f_equal.
    rewrite (Val.addl_commut (Val.addl _ _) v2).
    rewrite Val.addl_commut. apply addl_neutral_protected.
  - (* unknown + const *)
    destruct H1 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_aarch64_inl in ST as (h1 & h2 & SVC).
    simpl in H0; inv H0. simpl. rewrite ESV1; simpl.
    do 2 eexists; split; [| split ]; eauto.
    rewrite (Val.addl_commut (Val.addl _ _) v2).
    rewrite Val.addl_commut. apply addl_neutral_protected.
  - (* unknown + unknown *)
    simpl in *; inv H0; inv H1; simpl.
    rewrite ESV1, ESV2; simpl; do 2 eexists; split; [| split ]; eauto.
    rewrite Val.addl_assoc, (Val.addl_commut (Vlong _) (Val.addl _ _)).
    rewrite (Val.addl_assoc v2 (Vlong Int64.zero)).
    apply addl_neutral_protected.
Qed.

(** Addition over affine terms *)

Theorem add_foldr_aff64_aarch64_correct sv1 sv2: forall fsv v1 v2 ctx,
  add_foldr_aff64_aarch64 sv1 sv2 = Some fsv ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx fsv = Some (Val.addl v1 v2).
Proof.
  intros until ctx. unfold add_foldr_aff64_aarch64.
  do 10 autodestruct. intros p2 p1 ST2 ST1 SEL EQO p4 F2 p3 F1 HI. inv HI.
  intros ESV1 ESV2. exploit (foldrof_aff64_aarch64_correct ctx sv1 sv2); eauto.
  intros (v1' & v2' & ESVF1 & ESVF2 & ACCEQ).
  apply find_subterm_aff64_aarch64_inl in ST1 as (h1 & h2 & SL1).
  apply find_subterm_aff64_aarch64_inl in ST2 as (h3 & h4 & SL2).
  replace (build_const_aff64_aarch64 (Int64.add i i0)) with
    (acc0_aff64_aarch64 s s0) by (subst; simpl; auto).
  replace (Val.addl v1 v2) with (accv_aff64_aarch64 v1' v2').
  erewrite (merge_correct accv_aff64_aarch64); eauto.
  intros until v4. rewrite accv_aff64_aarch64_assoc. reflexivity.
Qed.

(** Addition over affine terms *)

Lemma sr_addl_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil => add_foldr_aff64_aarch64 sv1 sv2
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Oaddl args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF X1 ELSVEQ OK; inv X1.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (add_foldr_aff64_aarch64_correct s s0); auto.
Qed.

Lemma sr_addlimm_correct (ctx: iblock_common_context) args fsv lsv l n hlsv: forall
  (H: match lsv with
      | nil => None
      | sv :: nil => add_foldr_aff64_aarch64 (build_const_aff64_aarch64 n) sv
      | sv :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oaddlimm n) args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF. intros X1. intros ELSVEQ. intros OK. inv X1.
  simpl in ELSVEQ. revert ELSVEQ. autodestruct. intros.
  rewrite <- ELSVEQ in OK. inv OK.
  rewrite Val.addl_commut.
  apply (add_foldr_aff64_aarch64_correct (build_const_aff64_aarch64 n) s); auto.
Qed.

(** Multiplication over affine terms *)

Theorem find_term_const_rescale_correct sv1 sv2: forall l sv3 v1 v2 ctx,
  find_term_const_aff64_aarch64 sv1 sv2 = Some (l, sv3) ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv3)
  = Some (Val.mull v1 v2).
Proof.
  intros until ctx; intros FIND ESV1 ESV2.
  apply find_term_const_aff64_aarch64_correct in FIND as (h1 & h2 & [C|C]);
  decompose [and] C; clear C; subst; simpl.
  all: erewrite (rescale_correct (scalev_aff64_aarch64 (Vlong l))); eauto;
       rewrite scale_aff64_aarch64_correct; rewrite ESV1 || rewrite ESV2;
       simpl in ESV1, ESV2; inv ESV1; inv ESV2; try reflexivity.
  rewrite Val.mull_commut; reflexivity.
Qed.

Lemma sr_mull_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil =>
          match find_term_const_aff64_aarch64 sv1 sv2 with
          | Some (l2, sv) => Some (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l2) sv)
          | None => None
          end
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Omull args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  do 2 autodestruct; intros p1 FIND X1 X2 ELSVEQ OK; subst; inv X1; inv X2.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (find_term_const_rescale_correct s s0); auto.
Qed.

Lemma sr_mulladd_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: op_strength_reduction Omulladd lsv  = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Omulladd args (cm1 ctx).
Proof.
simpl.
  repeat (destruct lsv; try congruence); simpl.
  do 2 autodestruct. intros p1 F1. do 2 autodestruct.
  - intros p2. intros F2. intros X1. intros X2. intros ELSVEQ. intros OK. inv X2.
    simpl in ELSVEQ. revert ELSVEQ. do 3 autodestruct. intros.
    rewrite <- ELSVEQ in OK; inv OK.
    apply find_subterm_aff64_aarch64_inl in F2 as (h1 & h2 & C).
    apply find_term_const_aff64_aarch64_correct in F1 as (h3 & h4 & [C2|C2]).
    decompose [and] C2. clear C2. subst; simpl.
    all :apply (add_foldr_aff64_aarch64_correct (build_const_aff64_aarch64 i0)
        (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 i) s2)); auto;
    simpl in EQ, EQ0, EQ1; inv EQ0.
    1: erewrite (rescale_correct (scalev_aff64_aarch64 (Vlong i))); auto;
    rewrite scale_aff64_aarch64_correct; rewrite EQ; reflexivity.
    + simpl. auto.
    + erewrite (rescale_correct (scalev_aff64_aarch64 (Vlong i))); auto.
      decompose [and] C2; clear C2; subst; simpl.
      rewrite scale_aff64_aarch64_correct. rewrite H0.
      rewrite Val.mull_commut. inv EQ. reflexivity.
  - intros p2 F2. intros X1 X2 ELSVEQ OK. inv X2.
    simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros.
    rewrite <- ELSVEQ in OK; inv OK.
    apply (add_foldr_aff64_aarch64_correct s
       (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 i) s2)); auto.
    apply find_term_const_aff64_aarch64_correct in F1 as (h3 & h4 & [C2|C2]).
    decompose [and] C2; clear C2; subst; simpl.
    all :erewrite (rescale_correct (scalev_aff64_aarch64 (Vlong i))); auto.
    inv EQ0. rewrite scale_aff64_aarch64_correct. rewrite EQ. reflexivity.
    decompose [and] C2; clear C2; subst; simpl.
    inv EQ. rewrite scale_aff64_aarch64_correct. rewrite EQ0.
    rewrite Val.mull_commut. reflexivity.
  - intros p2 F2. intros X1 X2 ELSVEQ OK. inv X2. 
    simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros.
  - intros p2 F2. intros X1 X2 ELSVEQ OK. inv X2.
    simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros.
    rewrite <- ELSVEQ in OK; inv OK.
    apply (add_foldr_aff64_aarch64_correct s
       (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 i) s2)); auto.
    apply find_term_const_aff64_aarch64_correct in F1 as (h3 & h4 & [C2|C2]).
    decompose [and] C2; clear C2; subst; simpl.
    all : erewrite (rescale_correct (scalev_aff64_aarch64 (Vlong i))); auto;
          inv EQ0; rewrite scale_aff64_aarch64_correct. rewrite EQ. reflexivity.
    decompose [and] C2; clear C2; subst. simpl in EQ. rewrite H0. inv EQ.
    rewrite Val.mull_commut. reflexivity.
Qed.

(* --work in progress-- *)


Lemma sr_addlshift_correct (ctx: iblock_common_context) args fsv lsv l sh hlsv a: forall
  (H: op_strength_reduction (Oaddlshift sh a) lsv = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oaddlshift sh a) args (cm1 ctx).
Proof.
simpl.
repeat (destruct lsv; try congruence); simpl.
destruct sh; try congruence.
autodestruct.
intros p1. do 2 autodestruct.
- intros p2. intros F2. intros X1. intros X2. intros ELSVEQ. intros OK. inv X2.
  simpl in ELSVEQ. revert ELSVEQ. do 3 autodestruct. intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply find_subterm_aff64_aarch64_inl in F2 as (h1 & h2 & C).
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  all :apply (add_foldr_aff64_aarch64_correct (build_const_aff64_aarch64 i)
       (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 (Int64.shl' Int64.one a)) s0)); auto;
  simpl in EQ0, EQ1; inv EQ1.
  subst; simpl. reflexivity. unfold eval_shiftl.
  set (l:=Int64.shl' Int64.one a.(a64_amount)).
  set (s1:=build_const_aff64_aarch64 l).
  assert (find_term_const_aff64_aarch64 s1 s0 = Some (l, s0)).
  + unfold find_term_const_aff64_aarch64. auto.
  + replace (Val.shll v0 (Vint a)) with (Val.mull v0 (Vlong l)) by (apply mull_shll_lone; auto).
    rewrite Val.mull_commut.
    apply (find_term_const_rescale_correct s1 s0); auto.
- intros p2. intros F2. intros X1. intros X2. intros ELSVEQ. intros OK. inv X2.
  simpl in ELSVEQ. revert ELSVEQ. do 3 autodestruct. intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (add_foldr_aff64_aarch64_correct s
       (rescale select_op_aff64_aarch64
          (scale_aff64_aarch64 (Int64.shl' Int64.one a)) s0));auto.
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  unfold eval_shiftl.
  set (l:=Int64.shl' Int64.one a.(a64_amount)).
  set (s1:=build_const_aff64_aarch64 l).
  assert (find_term_const_aff64_aarch64 s1 s0 = Some (l, s0)).
  + unfold find_term_const_aff64_aarch64. auto.
  + replace (Val.shll v0 (Vint a)) with (Val.mull v0 (Vlong l)) by (apply mull_shll_lone; auto).
    rewrite Val.mull_commut.
    apply (find_term_const_rescale_correct s1 s0); auto.
- intros p2. intros F2. intros X1. intros X2. intros ELSVEQ. intros OK. inv X2.
  simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros.
- intros p2. intros F2. intros X1. intros X2. intros ELSVEQ. intros OK. inv X2.
  simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (add_foldr_aff64_aarch64_correct s
       (rescale select_op_aff64_aarch64
          (scale_aff64_aarch64 (Int64.shl' Int64.one a)) s0));auto.
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  unfold eval_shiftl.
  set (l:=Int64.shl' Int64.one a.(a64_amount)).
  set (s1:=build_const_aff64_aarch64 l).
  assert (find_term_const_aff64_aarch64 s1 s0 = Some (l, s0)).
  + unfold find_term_const_aff64_aarch64. auto.
  + replace (Val.shll v2 (Vint a)) with (Val.mull v2 (Vlong l)) by (apply mull_shll_lone; auto).
    rewrite Val.mull_commut.
    apply (find_term_const_rescale_correct s1 s0); auto.
Qed.

Set Printing Projections.
Lemma sr_shiftl_correct (ctx: iblock_common_context) args fsv lsv l sh hlsv a: forall
  (H: op_strength_reduction (Oshiftl sh a) lsv = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oshiftl sh a) args (cm1 ctx).
Proof.
  simpl.
  repeat (destruct lsv; try congruence); simpl.
  destruct sh; try congruence.
  autodestruct.
  intros p1. intros X1. intros X2. intros ELSVEQ. intros OK. inv X1. inv X2.
  simpl in ELSVEQ. revert ELSVEQ. autodestruct; intros.
  unfold eval_shiftl.
  rewrite <- ELSVEQ in OK; inv OK.
  set (l:=Int64.shl' Int64.one a.(a64_amount)).
  set (s0:=build_const_aff64_aarch64 l).
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  assert (find_term_const_aff64_aarch64 s0 s = Some (l, s)).
  - unfold find_term_const_aff64_aarch64. auto.
  - replace (Val.shll v (Vint a)) with (Val.mull v (Vlong l)) by (apply mull_shll_lone; auto).
    rewrite Val.mull_commut.
    apply (find_term_const_rescale_correct s0 s); auto.
Qed.

Lemma op_strength_reduction_correct ctx op lsv l hlsv fsv args: forall
   (H: op_strength_reduction op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  unfold op_strength_reduction; simpl.
  destruct op; try congruence.
  - eapply sr_shiftl_correct; eauto.
  - eapply sr_addl_correct; eauto.
  - eapply sr_addlshift_correct; eauto.
  - eapply sr_addlimm_correct; eauto.
  - eapply sr_mull_correct; eauto.
  - eapply sr_mulladd_correct; eauto.
Qed.
Global Opaque op_strength_reduction.
Local Hint Resolve op_strength_reduction_correct: core.





Local Open Scope impure_scope.

<<<<<<< HEAD
(* Trivial proofs for expansions and pruning *)
=======
>>>>>>> chamois


(** Rewriting promotions *)

Lemma promote_sval_correct ctx sgn sv:
  eval_sval ctx (promote_sval sgn sv) = option_map (promote_val sgn) (eval_sval ctx sv).
Proof.
  case sgn; simpl; autodestruct;
  unfold eval_extend; cbn -[mk_amount64]; rewrite mk_amount64_eq by reflexivity;
  unfold promote_val; autodestruct; cbn;
  change (Int.ltu Int.zero Int64.iwordsize') with true; cbn;
  rewrite Int64.shl'_zero;
  reflexivity.
Qed.

Lemma promote_svalb_correct ctx sgn sv b:
  eval_sval ctx (promote_svalb sgn sv b) = option_map (fun v0 => promote_valb sgn (b, v0)) (eval_sval ctx sv).
Proof.
  case b. apply promote_sval_correct.
  simpl; case eval_sval; reflexivity.
Qed.

Lemma ok_cast_sgn_correct sgn ceq sgn' v
  (CEQ : ceq = true -> val_promotes_eq v)
  (OKC : ok_cast_sgn sgn ceq sgn' = true):
  promote_val sgn' v = promote_val sgn v.
Proof.
  apply orb_prop in OKC as [H|H].
  - case sgn', sgn; rewrite ?(CEQ H); reflexivity.
  - apply bool_eq_ok in H as ->; reflexivity.
Qed.

Lemma unpromote_args_length sgn args pargs cargs lsv:
  unpromote_args sgn args pargs cargs = Some lsv ->
  lsv_length lsv = length args.
Proof.
  revert pargs cargs lsv; induction args; do 3 intro; simpl;
  repeat (autodestruct; intro); injection 1 as <-; simpl; f_equal; eauto.
Qed.

Lemma unpromote_arg_correct ctx sv sgn ceq b sv0
  (CEQ : ceq = true -> if_Some (eval_sval ctx sv0) val_promotes_eq):
  unpromote_arg sgn ceq sv b = Some sv0 ->
  eval_sval ctx sv = option_map (fun v0 => promote_valb sgn (b, v0)) (eval_sval ctx sv0).
Proof.
  unfold unpromote_arg.
  case b; [repeat (autodestruct; intro)|]; injection 1 as <-; simpl;
  unfold option_map; autodestruct; subst.
  eapply ok_cast_sgn_correct in EQ5 as <-; eauto.
  case x, v; cbn; try reflexivity;
  change (Int.ltu Int.zero Int64.iwordsize') with true; cbn;
  rewrite Int64.shl'_zero;
  reflexivity.
Qed.

Lemma unpromote_args_correct ctx sgn lsv:
  forall bs cargs lsv0 lsv1
  (UNP : unpromote_args sgn lsv bs cargs = Some lsv0)
  (LSV1 : lmap_sv (fun sv => Some sv) lsv = Some lsv1)
  (CEQ : if_Some (eval_list_sval ctx lsv0) (list_val_promotes_eq cargs)),
  eval_list_sval ctx lsv1 =
  option_map (fun vs0 => map (promote_valb sgn) (combine bs vs0)) (eval_list_sval ctx lsv0).
Proof.
  induction lsv as [|sv lsv]; simpl; intros [|b0 bs] [|c0 cs]; try discriminate 1; do 2 intro.
  - do 2 injection 1 as <-. reflexivity.
  - do 2 autodestruct; injection 3 as <-.
    autodestruct; injection 2 as <-; simpl.
    autodestruct.
      2:{ intros ERR _. erewrite unpromote_arg_correct; eauto; rewrite ERR; constructor. }
    intros.
    erewrite IHlsv; eauto.
      2:{ revert CEQ; autodestruct; simpl. inversion 2; assumption. }
    destruct eval_list_sval. 2:repeat autodestruct.
    erewrite unpromote_arg_correct; eauto.
      2:{ intros ->; rewrite EQ2; simpl. inversion CEQ; assumption. }
    simpl; unfold option_map; repeat autodestruct.
Qed.


Lemma unpromote_op_correct ctx op lsv iinfo l fsv pre args
   (H: unpromote_op op lsv iinfo = Some (fsv, pre))
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (EARGS: eval_list_sval ctx l = Some args)
   (PRE: Forall (eval_okclause ctx) pre):
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  revert H; unfold unpromote_op.
  repeat (autodestruct; intro); injection 1 as ?; subst.
  inversion_clear PRE as [|? ? PROM _].
  case PROM as (args' & EARGS' & (PROM & CARGS & CRES)).
  specialize (PROM sgn); rewrite EQ1 in PROM.
  replace args with (map (promote_valb sgn) (combine prom.(op_prom_args) args')). 2:{
    exploit unpromote_args_correct; eauto.
      { rewrite EARGS'; exact CARGS. }
    rewrite EARGS, EARGS'. injection 1 as ->. reflexivity.
  }
  rewrite PROM, promote_svalb_correct.
  simpl; rewrite EARGS'.
  unfold option_map; repeat autodestruct; intros; f_equal.
  eapply ok_cast_sgn_correct; eauto.
  intros REQ. rewrite REQ in CRES. apply CRES.
Qed.
Global Opaque unpromote_op.
Local Hint Resolve unpromote_op_correct: core.

(* Trivial proofs for expansions *)
Lemma rewrite_ops_correct RRULES ctx op lsv iinfo l hlsv fsv pre args: forall
   (H: rewrite_ops RRULES op lsv iinfo = Some (fsv, pre))
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args)
   (PRE: Forall (eval_okclause ctx) pre),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  unfold rewrite_ops; simpl.
  intros H ? ? ?.
  try congruence.
  revert H; unfold rewrite_ops; repeat (autodestruct; eauto);
  try_simplify_someHyps.
Qed.
Global Opaque rewrite_ops.

Lemma unpromote_condition_correct ctx cond args iinfo cond0 args0 pre
  (UNP : unpromote_condition cond args iinfo = Some ((cond0, args0), pre))
  (PRE : Forall (eval_okclause ctx) pre):
  eval_scondition ctx cond0 args0 = eval_scondition ctx cond (lsv_of_list args).
Proof.
  revert UNP; unfold unpromote_condition.
  repeat autodestruct.
  intros UNP _ CONDP _; injection 1 as ?; subst.
  unfold eval_scondition.
  inversion_clear PRE as [|? ? PROM _]; case PROM as (argsv & EARGS & (PROM & CARGS)).
  exploit unpromote_args_correct; eauto.
    { erewrite lmap_sv_eq, map_opt_tot, map_id; reflexivity. }
    { rewrite EARGS. apply CARGS. }
  rewrite EARGS; simpl.
  intro ARGS_EQ; rewrite ARGS_EQ.
  assert (L: length argsv = length args). {
    apply eval_list_sval_length in EARGS as <-.
    apply unpromote_args_length in UNP; exact UNP.
  }
  replace (map (promote_valb sgn) (combine (map (fun _ => true) args) argsv))
     with (map (promote_val sgn) argsv). 2:{
    revert L; clear; revert args; induction argsv; intros [|]; try discriminate 1; simpl.
    - reflexivity.
    - injection 1 as ?; f_equal. apply IHargsv; auto.
  }
  specialize (PROM sgn); rewrite CONDP in PROM.
  symmetry. exact PROM.
Qed.
Global Opaque unpromote_condition.


Theorem rewrite_cbranches_correct RRULES c1 l1 iinfo ctx c2 l2 pre: forall
  (H     : rewrite_cbranches RRULES c1 l1 iinfo = Some ((c2, l2), pre))
  (PRE   : Forall (eval_okclause ctx) pre)
  (AARGS : Forall (fun sv => alive (eval_sval ctx sv)) l1),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 (lsv_of_list l1).
Proof.
  destruct RRULES; cbn; try discriminate 1.
  eauto using unpromote_condition_correct.
Qed.
Global Opaque rewrite_cbranches.

Lemma branch_pruning_no_true ctx cond lsv
  (ALIVE: alive (eval_list_sval ctx lsv)):
  WHEN branch_pruning cond lsv ~> ob THEN
  ob <> Some true.
Proof.
  wlp_simplify; try discriminate.
Qed.

Lemma branch_pruning_some_false ctx cond lsv
  (ALIVE: alive (eval_list_sval ctx lsv)):
  WHEN branch_pruning cond lsv ~> ob THEN
  ob = Some false ->
  eval_scondition ctx cond lsv = Some false.
Proof.
  wlp_simplify; try discriminate.
Qed.
Global Opaque branch_pruning.
