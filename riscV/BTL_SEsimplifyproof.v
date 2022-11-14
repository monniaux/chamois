Require Import Integers Floats Op Registers Memory Values.
Require Import Coqlib OptionMonad Lia.
Require Import Asmgen Asmgenproof1.
Require Import BTL BTL_SEtheory BTL_SEsimuref BTL_SEsimplify ImpHCons.
Require Import IntPromotionCommon.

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

Remark select_op_aff64_rv_correct op:
  select_op_aff64_rv op = true -> op = Oaddl.
Proof.
  unfold select_op_aff64_rv; autodestruct.
Qed.

Remark is_aff64_rv_correct sv op lsv sv0:
  is_aff64_rv sv = Some (op, lsv, sv0) ->
  exists hid, sv = Sfoldr op lsv sv0 hid /\ select_op_aff64_rv op = true.
Proof.
  unfold is_aff64_rv; do 2 autodestruct.
  intros SEL; apply select_op_aff64_rv_correct in SEL.
  try_simplify_someHyps.
Qed.

Remark find_subterm_aff64_rv_inl sv l:
  find_subterm_aff64_rv sv = Some (inl l) ->
  exists h1 h2, sv = Sop (Olongconst l) [ \ h1 ] h2.
Proof.
  unfold find_subterm_aff64_rv; autodestruct.
  try_simplify_someHyps.
Qed.

Remark find_term_const_aff64_rv_correct sv1 sv2: forall l sv3,
  find_term_const_aff64_rv sv1 sv2 = Some (l, sv3) ->
  exists h1 h2,
    sv1 = Sop (Olongconst l) [ \ h1 ] h2 /\ sv2 = sv3 \/
    sv2 = Sop (Olongconst l) [ \ h1 ] h2 /\ sv1 = sv3.
Proof.
  unfold find_term_const_aff64_rv.
  destruct (find_subterm_aff64_rv sv1) as [[l1|rsv1]|] eqn:ST1.
  2,3: destruct (find_subterm_aff64_rv sv2) as [[l2|rsv2]|] eqn:ST2.
  3,4,6,7: congruence.
  all: intros ? ? HI; inv HI.
  1:
    apply find_subterm_aff64_rv_inl in ST1 as (h1' & h2' & SV1); subst;
    do 2 eexists; left; auto.
  all:
    apply find_subterm_aff64_rv_inl in ST2 as (h1' & h2' & SV2); subst;
    do 2 eexists; right; auto.
Qed.

(** Affine accumulation properties *)

Definition accv_aff64_rv v1 v2 := Val.addl v1 v2.

Remark accv_aff64_rv_eval: forall ctx v1 v2 op,
  select_op_aff64_rv op = true ->
  eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm0 ctx) =
  Some (accv_aff64_rv v1 v2).
Proof.
  intros until op; intros SEL; apply select_op_aff64_rv_correct in SEL; subst.
  simpl; auto.
Qed.
Local Hint Resolve accv_aff64_rv_eval: core.

Remark accv_aff64_rv_commut: forall v1 v2,
  accv_aff64_rv v1 v2 = accv_aff64_rv v2 v1.
Proof.
  unfold accv_aff64_rv; intros; rewrite Val.addl_commut; auto.
Qed.
Local Hint Resolve accv_aff64_rv_commut: core.

Remark accv_aff64_rv_assoc: forall v1 v2 v3,
  accv_aff64_rv v1 (accv_aff64_rv v2 v3) =
  accv_aff64_rv (accv_aff64_rv v1 v2) v3.
Proof.
  unfold accv_aff64_rv; intros; rewrite Val.addl_assoc; auto.
Qed.
Local Hint Resolve accv_aff64_rv_assoc: core.

Remark accv_mul_increment ctx sv1 sv2 sv3 sv4 i:
  find_mul_aff64_rv sv1 = Some (i, sv2) ->
  sv1 = sv3 /\ sv2 = sv4 \/ sv1 = sv4 /\ sv2 = sv3 ->
  eval_sval ctx (build_mul_aff64_rv (build_const_aff64_rv
    (Int64.add Int64.one i)) sv2) =
  (SOME v1 <- eval_sval ctx sv3
    IN SOME v2 <- eval_sval ctx sv4 IN Some (accv_aff64_rv v1 v2)).
Proof.
  unfold find_mul_aff64_rv; autodestruct; intros X FIND; inv X.
  apply find_term_const_aff64_rv_correct in FIND as (h5 & h6 & [C|C]);
  decompose [and] C; subst; clear C; intros [[C1 C2]|[C1 C2]]; subst;
  simpl; repeat (autodestruct; simpl).
  all:
    intros _ _; do 2 f_equal;
    rewrite Int64.mul_add_distr_l, Int64.mul_commut, Int64.mul_one; auto;
    try rewrite (Int64.mul_commut i0 i); auto;
    rewrite Int64.add_commut; auto.
Qed.

(** Affine scale properties *)

Definition scalev_aff64_rv l v := Val.mull l v.

Remark scalev_aff64_rv_distr: forall ctx op vl v1 scv1 v2,
  select_op_aff64_rv op = true ->
  scalev_aff64_rv vl v1 = scv1 ->
  eval_operation (cge ctx) (csp ctx) op [scv1; scalev_aff64_rv vl v2]
    (cm0 ctx) =
  (SOME vr <- eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm0 ctx)
     IN Some (scalev_aff64_rv vl vr)).
Proof.
  intros until v2; intros SEL.
  apply select_op_aff64_rv_correct in SEL; subst; simpl.
  intros X; inv X; unfold scalev_aff64_rv; f_equal.
  rewrite Val.mull_addl_distr_r; reflexivity.
Qed.
Local Hint Resolve scalev_aff64_rv_distr: core.

Remark scale_aff64_rv_correct: forall ctx l sv,
  eval_sval ctx (scale_aff64_rv l sv) =
  (SOME v <- eval_sval ctx sv IN Some (scalev_aff64_rv (Vlong l) v)).
Proof.
  intros until sv; unfold scale_aff64_rv.
  destruct (find_mul_aff64_rv _) eqn:FIND1;
  [ destruct p | destruct (find_subterm_aff64_rv _) as [[|]|] eqn:FIND2 ].
  - (* sv2 = mul *)
    revert FIND1; unfold find_mul_aff64_rv; autodestruct.
    intros X FIND1; inv X.
    apply find_term_const_aff64_rv_correct in FIND1 as (h6 & h7 & [C|C]);
    decompose [and] C; clear C; subst; simpl; autodestruct.
    all: intros _; f_equal; fold (Val.mull (Vlong l) (Vlong i)).
    all: rewrite Val.mull_assoc; auto.
    rewrite (Val.mull_commut v _); auto.
  - (* sv2 = const *)
    apply find_subterm_aff64_rv_inl in FIND2 as (h3 & h4 & SV); subst.
    simpl; f_equal.
  - (* sv2 = input *)
    revert FIND2; unfold find_subterm_aff64_rv; autodestruct.
  - (* sv2 = unknown *)
    simpl; autodestruct. 
Qed.
Local Hint Resolve scale_aff64_rv_correct: core.

(* TODO remove the _aff64 and make a section *)

(** Compare, merge, and "acc0" (addition over the constant term of Sfoldr) *)

Lemma compare_aff64_rv_correct: forall ctx sv1 sv2 sv3,
  compare_aff64_rv sv1 sv2 = Eq ->
  merge_aff64_rv sv1 sv2 = Some sv3 ->
  eval_sval ctx (sv3) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff64_rv v1 v2)).
Proof.
  unfold compare_aff64_rv, merge_aff64_rv; intros ctx sv1 sv2.
  destruct (find_mul_aff64_rv sv1) eqn:FIND1;
  destruct (find_mul_aff64_rv sv2) eqn:FIND2;
  try destruct p; try destruct p0;
  intros sv3 FCMP HI; inv HI;
  apply fast_cmp_Eq_correct in FCMP; subst.
  2,3: eapply accv_mul_increment; eauto.
  - (* mul * mul *)
    revert FIND1 FIND2; unfold find_mul_aff64_rv; do 2 autodestruct.
    intros X1 X2 FIND1 FIND2; inv X1; inv X2.
    apply find_term_const_aff64_rv_correct in FIND1.
    destruct FIND1 as (h8 & h9 & SV1).
    apply find_term_const_aff64_rv_correct in FIND2.
    destruct FIND2 as (h10 & h11 & SV2).
    decompose [or and] SV1; decompose [or and] SV2; clear SV1 SV2; subst; simpl.
    all:
      repeat autodestruct; intros; unfold accv_aff64_rv; f_equal;
      fold (Val.addl (Vlong i) (Vlong i0));
    rewrite Val.mull_addl_distr_l; trivial.
    + rewrite (Val.mull_commut (Vlong i0) v); reflexivity.
    + rewrite (Val.mull_commut (Vlong i) v); reflexivity.
    + rewrite (Val.mull_commut (Vlong i) v), (Val.mull_commut (Vlong i0) v);
      reflexivity.
  - (* general case *)
    destruct (find_subterm_aff64_rv sv2) as [[|]|]eqn:FIND; try congruence.
    clear FIND; inv H0.
    simpl. repeat (autodestruct; simpl). intros _ _; f_equal.
    apply mull_two_addl.
Qed.
Local Hint Resolve compare_aff64_rv_correct: core.

Lemma acc0_aff64_rv_correct: forall ctx sv1 sv2,
  eval_sval ctx (acc0_aff64_rv sv1 sv2) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff64_rv v1 v2)).
Proof.
  unfold acc0_aff64_rv; intros.
  destruct (find_subterm_aff64_rv sv1) as [[l1|rsv1]|] eqn:ST1.
  destruct (find_subterm_aff64_rv sv2) as [[l2|rsv2]|] eqn:ST2.
  { apply find_subterm_aff64_rv_inl in ST1 as (h1 & h2 & SV1).
    apply find_subterm_aff64_rv_inl in ST2 as (h3 & h4 & SV2).
    subst; unfold build_const_aff64_rv; simpl.
    unfold accv_aff64_rv; simpl; reflexivity. }
  all: simpl; do 2 autodestruct.
Qed.
Local Hint Resolve acc0_aff64_rv_correct: core.

(** Convertion of symbolic values to affine terms *)

Remark foldrof_aff64_rv_break sv op lsv sv0:
  foldrof_aff64_rv sv = (op, lsv, sv0) ->
  is_aff64_rv sv = Some (op, lsv, sv0) \/
  (exists l, find_subterm_aff64_rv sv = Some (inl l) /\
    op = op_aff64_rv /\ lsv = fSnil /\ sv0 = build_const_aff64_rv l) \/
  let lsv' := build_flsv_single sv in
  (op, lsv, sv0) = (op_aff64_rv, lsv', build_const_aff64_rv Int64.zero).
Proof.
  unfold foldrof_aff64_rv; repeat autodestruct; intros; subst; inv H; auto.
  right; left; exists i; auto.
Qed.

Lemma foldrof_aff64_rv_correct ctx sv1 sv2 v1 v2 op1 op2 lsv1 lsv2 sv0_1 sv0_2:
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  foldrof_aff64_rv sv1 = (op1, lsv1, sv0_1) ->
  foldrof_aff64_rv sv2 = (op2, lsv2, sv0_2) ->
  exists v1' v2',
    eval_sval ctx (fSfoldr op1 lsv1 sv0_1) = Some v1' /\
    eval_sval ctx (fSfoldr op2 lsv2 sv0_2) = Some v2' /\
    accv_aff64_rv v1 v2 = accv_aff64_rv v1' v2'.
Proof.
  intros ESV1 ESV2 F1 F2.
  apply foldrof_aff64_rv_break in F1.
  apply foldrof_aff64_rv_break in F2.
  decompose [or] F1; decompose [or] F2; clear F1; clear F2.
  - (* foldr + foldr *)
    apply is_aff64_rv_correct in H as (h1 & SVA1 & _).
    apply is_aff64_rv_correct in H0 as (h2 & SVA2 & _).
    subst; eauto.
  - (* foldr + const *)
    apply is_aff64_rv_correct in H as (h1 & SVA & _).
    destruct H1 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_rv_inl in ST as (h2 & h3 & SVC).
    exists v1; eexists; split; subst; auto; clear ESV1.
    simpl in *; inv ESV2; split; auto.
  - (* foldr + unknown *)
    apply is_aff64_rv_correct in H as (h1 & SVA & _).
    simpl in H1. inv H1. exists v1; eexists; split; subst; auto; clear ESV1.
    simpl; rewrite ESV2; simpl; split; [ f_equal |].
    apply addl_neutral_protected.
  - (* const + foldr *)
    apply is_aff64_rv_correct in H as (h1 & SVA & _).
    destruct H0 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_rv_inl in ST as (h2 & h3 & SVC).
    eexists; exists v2; split; subst; auto; clear ESV2.
    simpl in *; inv ESV1; split; auto.
  - (* const + const *)
    destruct H0 as (l1 & ST1 & D1); destruct H1 as (l2 & ST2 & D2).
    decompose [and] D1; decompose [and] D2; clear D1; clear D2.
    apply find_subterm_aff64_rv_inl in ST1 as (h1 & h2 & SVC1).
    apply find_subterm_aff64_rv_inl in ST2 as (h3 & h4 & SVC2).
    subst; simpl; eauto.
  - (* const + unknown *)
    destruct H0 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_rv_inl in ST as (h1 & h2 & SVC).
    simpl in H1; inv H1. simpl. rewrite ESV2; simpl.
    do 2 eexists; split; [| split ]; eauto.
    apply addl_neutral_protected.
  - (* unknown + foldr *)
    apply is_aff64_rv_correct in H as (h1 & SVA & _).
    simpl in H0. inv H0. eexists; exists v2; split; [| split; [ auto |] ].
    simpl; rewrite ESV1; simpl; f_equal.
    rewrite (Val.addl_commut (Val.addl _ _) v2).
    rewrite Val.addl_commut. apply addl_neutral_protected.
  - (* unknown + const *)
    destruct H1 as (l & ST & D); decompose [and] D; clear D; subst.
    apply find_subterm_aff64_rv_inl in ST as (h1 & h2 & SVC).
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

Theorem add_foldr_aff64_rv_correct sv1 sv2: forall fsv v1 v2 ctx,
  add_foldr_aff64_rv sv1 sv2 = Some fsv ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx fsv = Some (Val.addl v1 v2).
Proof.
  intros until ctx. unfold add_foldr_aff64_rv.
  do 10 autodestruct. intros p2 p1 ST2 ST1 SEL EQO p4 F2 p3 F1 HI; inv HI.
  intros ESV1 ESV2; exploit (foldrof_aff64_rv_correct ctx sv1 sv2); eauto.
  intros (v1' & v2' & ESVF1 & ESVF2 & ACCEQ).
  apply find_subterm_aff64_rv_inl in ST1 as (h1 & h2 & SL1).
  apply find_subterm_aff64_rv_inl in ST2 as (h3 & h4 & SL2).
  replace (build_const_aff64_rv (Int64.add i i0)) with
    (acc0_aff64_rv s s0) by (subst; simpl; auto).
  replace (Val.addl v1 v2) with (accv_aff64_rv v1' v2').
  erewrite (merge_correct accv_aff64_rv); eauto.
Qed.

Lemma sr_addl_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil => add_foldr_aff64_rv sv1 sv2
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Oaddl args (cm0 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF X1 ELSVEQ OK; inv X1.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (add_foldr_aff64_rv_correct s s0); auto.
Qed.

Lemma sr_addlimm_correct (ctx: iblock_common_context) args fsv lsv l hlsv n: forall
  (H: match lsv with
      | nil => None
      | sv :: nil => add_foldr_aff64_rv (build_const_aff64_rv n) sv
      | sv :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oaddlimm n) args (cm0 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF X1 ELSVEQ OK; inv X1.
  simpl in ELSVEQ; revert ELSVEQ; autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  rewrite Val.addl_commut.
  apply (add_foldr_aff64_rv_correct (build_const_aff64_rv n) s); auto.
Qed.

(** Multiplication over affine terms *)

Theorem find_term_const_rescale_correct sv1 sv2: forall l sv3 v1 v2 ctx,
  find_term_const_aff64_rv sv1 sv2 = Some (l, sv3) ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx (rescale select_op_aff64_rv (scale_aff64_rv l) sv3)
  = Some (Val.mull v1 v2).
Proof.
  intros until ctx; intros FIND ESV1 ESV2.
  apply find_term_const_aff64_rv_correct in FIND as (h1 & h2 & [C|C]);
  decompose [and] C; clear C; subst; simpl.
  all: erewrite (rescale_correct (scalev_aff64_rv (Vlong l))); eauto;
       rewrite scale_aff64_rv_correct; rewrite ESV1 || rewrite ESV2;
       simpl in ESV1, ESV2; inv ESV1; inv ESV2; try reflexivity.
  rewrite Val.mull_commut; reflexivity.
Qed.

Lemma sr_mull_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil =>
          match find_term_const_aff64_rv sv1 sv2 with
          | Some (l2, sv) => Some (rescale select_op_aff64_rv (scale_aff64_rv l2) sv)
          | None => None
          end
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Omull args (cm0 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  do 2 autodestruct; intros p1 FIND X1 X2 ELSVEQ OK; subst; inv X1; inv X2.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (find_term_const_rescale_correct s s0); auto.
Qed.

Lemma sr_shllimm_correct (ctx: iblock_common_context) args fsv lsv l n hlsv: forall
  (H: match lsv with
      | nil => None
      | sv :: nil =>
          if negb (Int.ltu n Int64.iwordsize')
          then None
          else
            Some (rescale select_op_aff64_rv
              (scale_aff64_rv (Int64.shl' Int64.one n)) sv)
      | sv :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oshllimm n) args (cm0 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  autodestruct; intros p1 X1 X2 ELSVEQ OK; subst; inv X1; inv X2.
  simpl in ELSVEQ; revert ELSVEQ; autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  set (l:=Int64.shl' Int64.one n).
  set (s0:=build_const_aff64_rv l).
  assert (find_term_const_aff64_rv s0 s = Some (l, s)) by auto.
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  replace (Val.shll v (Vint n)) with (Val.mull v (Vlong l)) by (apply mull_shll_lone; auto).
  rewrite Val.mull_commut.
  apply (find_term_const_rescale_correct s0 s); auto.
Qed.

(** * Auxiliary lemmas on comparisons *)

(** ** Signed ints *)

Lemma xor_neg_ltle_cmp: forall v1 v2,
  Some (Val.xor (Val.cmp Clt v1 v2) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmp_bool Cle v2 v1)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  unfold Val.cmp; simpl;
  try rewrite Int.eq_sym;
  try destruct (Int.eq _ _); try destruct (Int.lt _ _) eqn:ELT ; simpl;
  try rewrite Int.xor_one_one; try rewrite Int.xor_zero_one;
  auto.
Qed.
Local Hint Resolve xor_neg_ltle_cmp: core.

(** ** Unsigned ints *)

Lemma xor_neg_ltle_cmpu: forall mptr v1 v2,
  Some (Val.xor (Val.cmpu (Mem.valid_pointer mptr) Clt v1 v2) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmpu_bool (Mem.valid_pointer mptr) Cle v2 v1)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  unfold Val.cmpu; simpl;
  try rewrite Int.eq_sym;
  try destruct (Int.eq _ _); try destruct (Int.ltu _ _) eqn:ELT ; simpl;
  try rewrite Int.xor_one_one; try rewrite Int.xor_zero_one;
  auto.
  1,2:
    unfold Val.cmpu, Val.cmpu_bool;
    destruct Archi.ptr64; try destruct (_ && _); try destruct (_ || _);
    try destruct (eq_block _ _); auto.
  unfold Val.cmpu, Val.cmpu_bool; simpl;
  destruct Archi.ptr64; try destruct (_ || _); simpl; auto;
  destruct (eq_block b b0); destruct (eq_block b0 b);
  try congruence;
  try destruct (_ || _); simpl; try destruct (Ptrofs.ltu _ _);
  simpl; auto;
  repeat destruct (_ && _); simpl; auto.
Qed.
Local Hint Resolve xor_neg_ltle_cmpu: core.

Remark ltu_12_wordsize:
  Int.ltu (Int.repr 12) Int.iwordsize = true.
Proof.
  unfold Int.iwordsize, Int.zwordsize. simpl.
  unfold Int.ltu. apply zlt_true.
  rewrite !Int.unsigned_repr; try cbn; try lia.
Qed.
Local Hint Resolve ltu_12_wordsize: core.

(** ** Signed longs *)

Lemma xor_neg_ltle_cmpl: forall v1 v2,
  Some (Val.xor (Val.maketotal (Val.cmpl Clt v1 v2)) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmpl_bool Cle v2 v1)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  destruct (Int64.lt _ _); auto.
Qed.
Local Hint Resolve xor_neg_ltle_cmpl: core.

Lemma xor_neg_ltge_cmpl: forall v1 v2,
  Some (Val.xor (Val.maketotal (Val.cmpl Clt v1 v2)) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmpl_bool Cge v1 v2)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  destruct (Int64.lt _ _); auto.
Qed.
Local Hint Resolve xor_neg_ltge_cmpl: core.

Lemma xorl_zero_eq_cmpl: forall c v1 v2,
  c = Ceq \/ c = Cne ->
  Some
    (Val.maketotal
     (option_map Val.of_bool
       (Val.cmpl_bool c (Val.xorl v1 v2) (Vlong Int64.zero)))) =
  Some (Val.of_optbool (Val.cmpl_bool c v1 v2)).
Proof.
  intros. destruct c; inv H; try discriminate;
  destruct v1, v2; simpl; auto;
  destruct (Int64.eq i i0) eqn:EQ0.
  1,3:
    apply Int64.same_if_eq in EQ0; subst;
    rewrite Int64.xor_idem;
    rewrite Int64.eq_true; trivial.
  1,2:
    destruct (Int64.eq (Int64.xor i i0) Int64.zero) eqn:EQ1; simpl; try congruence;
    rewrite Int64.xor_is_zero in EQ1; congruence.
Qed.
Local Hint Resolve xorl_zero_eq_cmpl: core.

Lemma cmp_ltle_add_one: forall v n,
  Int.eq n (Int.repr Int.max_signed) = false ->
  Some (Val.of_optbool (Val.cmp_bool Clt v (Vint (Int.add n Int.one)))) =
  Some (Val.of_optbool (Val.cmp_bool Cle v (Vint n))).
Proof.
  intros v n EQMAX. unfold Val.cmp_bool; destruct v; simpl; auto.
  unfold Int.lt. replace (Int.signed (Int.add n Int.one)) with (Int.signed n + 1).
  destruct (zlt (Int.signed n) (Int.signed i)).
  rewrite zlt_false by lia. auto.
  rewrite zlt_true by lia. auto.
  rewrite Int.add_signed. symmetry; apply Int.signed_repr. 
  specialize (Int.eq_spec n (Int.repr Int.max_signed)).
  rewrite EQMAX; simpl; intros.
  assert (Int.signed n <> Int.max_signed).
  { red; intros E. elim H. rewrite <- (Int.repr_signed n). rewrite E. auto. }
  generalize (Int.signed_range n); lia.
Qed.
Local Hint Resolve cmp_ltle_add_one: core.

Lemma cmpl_ltle_add_one: forall v n,
  Int64.eq n (Int64.repr Int64.max_signed) = false ->
  Some (Val.of_optbool (Val.cmpl_bool Clt v (Vlong (Int64.add n Int64.one)))) =
  Some (Val.of_optbool (Val.cmpl_bool Cle v (Vlong n))).
Proof.
  intros v n EQMAX. unfold Val.cmpl_bool; destruct v; simpl; auto.
  unfold Int64.lt. replace (Int64.signed (Int64.add n Int64.one)) with (Int64.signed n + 1).
  destruct (zlt (Int64.signed n) (Int64.signed i)).
  rewrite zlt_false by lia. auto.
  rewrite zlt_true by lia. auto.
  rewrite Int64.add_signed. symmetry; apply Int64.signed_repr. 
  specialize (Int64.eq_spec n (Int64.repr Int64.max_signed)).
  rewrite EQMAX; simpl; intros.
  assert (Int64.signed n <> Int64.max_signed).
  { red; intros E. elim H. rewrite <- (Int64.repr_signed n). rewrite E. auto. }
  generalize (Int64.signed_range n); lia.
Qed.
Local Hint Resolve cmpl_ltle_add_one: core.

Remark lt_maxsgn_false_int: forall i,
  Int.lt (Int.repr Int.max_signed) i = false.
Proof.
  intros; unfold Int.lt.
  specialize  Int.signed_range with i; intros.
  rewrite zlt_false; auto. destruct H.
  rewrite Int.signed_repr; try (cbn; lia).
  apply Z.le_ge. trivial.
Qed.
Local Hint Resolve lt_maxsgn_false_int: core.

Remark lt_maxsgn_false_long: forall i,
  Int64.lt (Int64.repr Int64.max_signed) i = false.
Proof.
  intros; unfold Int64.lt.
  specialize  Int64.signed_range with i; intros.
  rewrite zlt_false; auto. destruct H.
  rewrite Int64.signed_repr; try (cbn; lia).
  apply Z.le_ge. trivial.
Qed.
Local Hint Resolve lt_maxsgn_false_long: core.

(** ** Unsigned longs *)

Lemma xor_neg_ltle_cmplu: forall mptr v1 v2,
  Some (Val.xor (Val.maketotal (Val.cmplu (Mem.valid_pointer mptr) Clt v1 v2)) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmplu_bool (Mem.valid_pointer mptr) Cle v2 v1)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  destruct (Int64.ltu _ _); auto.
  1,2: unfold Val.cmplu; simpl; auto;
  destruct (Archi.ptr64); simpl;
  try destruct (eq_block _ _); simpl;
  try destruct (_ && _); simpl;
  try destruct (Ptrofs.cmpu _ _);
  try destruct cmp; simpl; auto.
  unfold Val.cmplu; simpl;
  destruct Archi.ptr64; try destruct (_ || _); simpl; auto;
  destruct (eq_block b b0); destruct (eq_block b0 b);
  try congruence;
  try destruct (_ || _); simpl; try destruct (Ptrofs.ltu _ _);
  simpl; auto;
  repeat destruct (_ && _); simpl; auto.
Qed.
Local Hint Resolve xor_neg_ltle_cmplu: core.

Lemma xor_neg_ltge_cmplu: forall mptr v1 v2,
  Some (Val.xor (Val.maketotal (Val.cmplu (Mem.valid_pointer mptr) Clt v1 v2)) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmplu_bool (Mem.valid_pointer mptr) Cge v1 v2)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence.
  destruct (Int64.ltu _ _); auto.
  1,2: unfold Val.cmplu; simpl; auto;
  destruct (Archi.ptr64); simpl;
  try destruct (eq_block _ _); simpl;
  try destruct (_ && _); simpl;
  try destruct (Ptrofs.cmpu _ _);
  try destruct cmp; simpl; auto.
  unfold Val.cmplu; simpl;
  destruct Archi.ptr64; try destruct (_ || _); simpl; auto;
  destruct (eq_block b b0); destruct (eq_block b0 b);
  try congruence;
  try destruct (_ || _); simpl; try destruct (Ptrofs.ltu _ _);
  simpl; auto;
  repeat destruct (_ && _); simpl; auto.
Qed.
Local Hint Resolve xor_neg_ltge_cmplu: core.

(** ** Floats *)

Lemma xor_neg_eqne_cmpf: forall v1 v2,
  Some (Val.xor (Val.cmpf Ceq v1 v2) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmpf_bool Cne v1 v2)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence;
  unfold Val.cmpf; simpl.
  rewrite Float.cmp_ne_eq.
  destruct (Float.cmp _ _ _); simpl; auto.
Qed.
Local Hint Resolve xor_neg_eqne_cmpf: core.

(** ** Singles *)

Lemma xor_neg_eqne_cmpfs: forall v1 v2,
  Some (Val.xor (Val.cmpfs Ceq v1 v2) (Vint Int.one)) =
  Some (Val.of_optbool (Val.cmpfs_bool Cne v1 v2)).
Proof.
  intros. eapply f_equal.
  destruct v1, v2; simpl; try congruence;
  unfold Val.cmpfs; simpl.
  rewrite Float32.cmp_ne_eq.
  destruct (Float32.cmp _ _ _); simpl; auto.
Qed.
Local Hint Resolve xor_neg_eqne_cmpfs: core.

(** ** More useful lemmas *)

Lemma xor_neg_optb: forall v,
  Some (Val.xor (Val.of_optbool (option_map negb v))
    (Vint Int.one)) = Some (Val.of_optbool v).
Proof.
  intros.
  destruct v; simpl; trivial.
  destruct b; simpl; auto.
Qed.
Local Hint Resolve xor_neg_optb: core.

Lemma xor_neg_optb': forall v,
  Some (Val.xor (Val.of_optbool v) (Vint Int.one)) =
  Some (Val.of_optbool (option_map negb v)).
Proof.
  intros.
  destruct v; simpl; trivial.
  destruct b; simpl; auto.
Qed.
Local Hint Resolve xor_neg_optb': core.

Lemma optbool_mktotal: forall v,
  Val.maketotal (option_map Val.of_bool v) =
  Val.of_optbool v.
Proof.
  intros.
  destruct v; simpl; auto.
Qed.
Local Hint Resolve optbool_mktotal: core.

(** * Intermediates lemmas on each expanded instruction *)

Lemma simplify_ccomp_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx (cond_int32s c (make_lfsv_cmp (is_inv_cmp_int c) s s0) None) =
  Some (Val.of_optbool (Val.cmp_bool c v v0)).
Proof.
  intros.
  unfold cond_int32s in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmp.
  - replace (Clt) with (swap_comparison Cgt) by auto;
    rewrite Val.swap_cmp_bool; trivial.
  - replace (Clt) with (negate_comparison Cge) by auto;
    rewrite Val.negate_cmp_bool; eauto.
Qed.

Lemma simplify_ccompu_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (cond_int32u c (make_lfsv_cmp (is_inv_cmp_int c) s s0) None) =
  Some (Val.of_optbool (Val.cmpu_bool (Mem.valid_pointer (cm0 ctx)) c v v0)).
Proof.
  intros.
  unfold cond_int32u in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpu.
  - replace (Clt) with (swap_comparison Cgt) by auto;
    rewrite Val.swap_cmpu_bool; trivial.
  - replace (Clt) with (negate_comparison Cge) by auto;
    rewrite Val.negate_cmpu_bool; eauto.
Qed.

Lemma simplify_ccompimm_correct (ctx: iblock_common_context) c s v n: forall
  (OKv1 : eval_sval ctx s = Some v),
  eval_sval ctx (expanse_condimm_int32s c s n) =
  Some (Val.of_optbool (Val.cmp_bool c v (Vint n))).
Proof.
  intros.
  unfold expanse_condimm_int32s, cond_int32s in *; destruct c;
  intros; destruct (Int.eq n Int.zero) eqn:EQIMM; simpl;
  try apply Int.same_if_eq in EQIMM; subst;
  unfold loadimm32, sltimm32, xorimm32, opimm32, load_hilo32;
  try rewrite OKv1;
  unfold Val.cmp, zero32.
  all:
    try apply xor_neg_ltle_cmp; 
    try apply xor_neg_ltge_cmp; trivial.
  4: 
    try destruct (Int.eq n (Int.repr Int.max_signed)) eqn:EQMAX; subst;
    try apply Int.same_if_eq in EQMAX; subst; simpl.
  4:
    intros; try (specialize make_immed32_sound with (Int.one);
    destruct (make_immed32 Int.one) eqn:EQMKI_A1); intros; simpl.
  6:
    intros; try (specialize make_immed32_sound with (Int.add n Int.one);
    destruct (make_immed32 (Int.add n Int.one)) eqn:EQMKI_A2); intros; simpl.
  1,2,3,8,9:
    intros; try (specialize make_immed32_sound with (n);
    destruct (make_immed32 n) eqn:EQMKI); intros; simpl.
  all: 
    try destruct (Int.eq lo Int.zero) eqn:EQLO32;
    try apply Int.same_if_eq in EQLO32; subst;
    try rewrite OKv1;
    try rewrite (Int.add_commut _ Int.zero), Int.add_zero_l in H; subst; simpl;
    unfold Val.cmp, eval_may_undef, zero32, Val.add; simpl;
    destruct v; auto.
  all:
    try rewrite ltu_12_wordsize;
    try rewrite <- H;
    try (apply cmp_ltle_add_one; auto);
    try rewrite Int.add_commut, Int.add_zero_l in *;
    try (
    simpl; trivial;
    try rewrite Int.xor_is_zero;
    try destruct (Int.lt _ _) eqn:EQLT; trivial;
    try rewrite lt_maxsgn_false_int in EQLT;
    simpl; trivial; try discriminate; fail).
Qed.

Lemma simplify_ccompuimm_correct (ctx: iblock_common_context) c s v n: forall
  (OKv1 : eval_sval ctx s = Some v),
  eval_sval ctx (expanse_condimm_int32u c s n) =
  Some (Val.of_optbool (Val.cmpu_bool (Mem.valid_pointer (cm0 ctx)) c v (Vint n))).
Proof.
  intros.
  unfold expanse_condimm_int32u, cond_int32u in *; destruct c;
  intros; destruct (Int.eq n Int.zero) eqn:EQIMM; simpl;
  try apply Int.same_if_eq in EQIMM; subst;
  unfold loadimm32, sltuimm32, opimm32, load_hilo32;
  try rewrite OKv1; trivial;
  try rewrite xor_neg_ltle_cmpu;
  unfold Val.cmpu, zero32.
  all:
    try (specialize make_immed32_sound with n;
    destruct (make_immed32 n) eqn:EQMKI);
    try destruct (Int.eq lo Int.zero) eqn:EQLO;
    try apply Int.same_if_eq in EQLO; subst;
    intros; subst; simpl;
    try rewrite OKv1;
    unfold eval_may_undef, Val.cmpu;
    destruct v; simpl; auto;
    try rewrite EQIMM; try destruct (Archi.ptr64) eqn:EQARCH; simpl;
    try rewrite ltu_12_wordsize; trivial;
    try rewrite Int.add_commut, Int.add_zero_l in *;
    try destruct (Int.ltu _ _) eqn:EQLTU; simpl;
    try rewrite EQLTU; simpl; try rewrite EQIMM;
    try rewrite EQARCH; trivial.
Qed.

Lemma simplify_ccompl_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (cond_int64s c (make_lfsv_cmp (is_inv_cmp_int c) s s0) None) =
  Some (Val.of_optbool (Val.cmpl_bool c v v0)).
Proof.
  intros.
  unfold cond_int64s in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpl.
  1,2,3: rewrite optbool_mktotal; trivial.
  replace (Clt) with (swap_comparison Cgt) by auto;
  rewrite Val.swap_cmpl_bool; trivial.
  rewrite optbool_mktotal; trivial.
Qed.

Lemma simplify_ccomplu_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (cond_int64u c (make_lfsv_cmp (is_inv_cmp_int c) s s0) None) =
  Some (Val.of_optbool (Val.cmplu_bool (Mem.valid_pointer (cm0 ctx)) c v v0)).
Proof.
  intros.
  unfold cond_int64u in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmplu.
  1,2,3: rewrite optbool_mktotal; trivial; eauto.
  replace (Clt) with (swap_comparison Cgt) by auto;
  rewrite Val.swap_cmplu_bool; trivial.
  rewrite optbool_mktotal; trivial.
Qed.

Lemma simplify_ccomplimm_correct (ctx: iblock_common_context) c s v n: forall
  (OKv1 : eval_sval ctx s = Some v),
  eval_sval ctx (expanse_condimm_int64s c s n) =
  Some (Val.of_optbool (Val.cmpl_bool c v (Vlong n))).
Proof.
  intros.
  unfold expanse_condimm_int64s, cond_int64s in *; destruct c;
  intros; destruct (Int64.eq n Int64.zero) eqn:EQIMM; simpl;
  try apply Int64.same_if_eq in EQIMM; subst;
  unfold loadimm32, loadimm64, sltimm64, xorimm64, opimm64, load_hilo32, load_hilo64;
  try rewrite OKv1;
  unfold Val.cmpl, zero64.
  all:
    try apply xor_neg_ltle_cmpl; 
    try apply xor_neg_ltge_cmpl;
    try rewrite optbool_mktotal; trivial.
  4: 
    try destruct (Int64.eq n (Int64.repr Int64.max_signed)) eqn:EQMAX; subst;
    try apply Int64.same_if_eq in EQMAX; subst; simpl.
  4:
    intros; try (specialize make_immed32_sound with (Int.one);
    destruct (make_immed32 Int.one) eqn:EQMKI_A1); intros; simpl.
  6:
    intros; try (specialize make_immed64_sound with (Int64.add n Int64.one);
    destruct (make_immed64 (Int64.add n Int64.one)) eqn:EQMKI_A2); intros; simpl.
  1,2,3,9,10:
    intros; try (specialize make_immed64_sound with (n);
    destruct (make_immed64 n) eqn:EQMKI); intros; simpl.
  all: 
    try destruct (Int.eq lo Int.zero) eqn:EQLO32;
    try apply Int.same_if_eq in EQLO32; subst;
    try destruct (Int64.eq lo Int64.zero) eqn:EQLO64;
    try apply Int64.same_if_eq in EQLO64; subst; simpl;
    try rewrite OKv1;
    try rewrite (Int64.add_commut _ Int64.zero), Int64.add_zero_l in H; subst;
    unfold Val.cmpl, Val.addl;
    try rewrite optbool_mktotal; trivial;
    destruct v; auto.
  all:
    try rewrite <- optbool_mktotal; trivial;
    try rewrite Int64.add_commut, Int64.add_zero_l in *;
    try fold (Val.cmpl Clt (Vlong i) (Vlong imm));
    try fold (Val.cmpl Clt (Vlong i) (Vlong (Int64.sign_ext 32 (Int64.shl hi (Int64.repr 12)))));
    try fold (Val.cmpl Clt (Vlong i) (Vlong (Int64.add (Int64.sign_ext 32 (Int64.shl hi (Int64.repr 12))) lo))).
  all:
    try rewrite <- cmpl_ltle_add_one; auto;
    try rewrite ltu_12_wordsize;
    try rewrite Int.add_commut, Int.add_zero_l in *;
    simpl; try rewrite lt_maxsgn_false_long;
    try (rewrite <- H; trivial; fail);
    simpl; trivial.
Qed.

Lemma simplify_ccompluimm_correct (ctx: iblock_common_context) c s v n: forall
  (OKv1 : eval_sval ctx s = Some v),
  eval_sval ctx (expanse_condimm_int64u c s n) =
  Some (Val.of_optbool
     (Val.cmplu_bool (Mem.valid_pointer (cm0 ctx)) c v (Vlong n))).
Proof.
  intros.
  unfold expanse_condimm_int64u, cond_int64u in *; destruct c;
  intros; destruct (Int64.eq n Int64.zero) eqn:EQIMM; simpl;
  unfold loadimm64, sltuimm64, opimm64, load_hilo64;
  try rewrite OKv1;
  unfold Val.cmplu, zero64.
  (* Simplify make immediate and decompose subcases *)
  all:
    try (specialize make_immed64_sound with n;
    destruct (make_immed64 n) eqn:EQMKI);
    try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
    try rewrite OKv1.
  (* Ceq, Cne, Clt = itself *)
  all: intros; try apply Int64.same_if_eq in EQIMM; subst; trivial.
  (* Cle = xor (Clt) *)
  all: try apply xor_neg_ltle_cmplu; trivial.
  (* Others subcases with swap/negation *)
  all:
    unfold Val.cmplu, eval_may_undef, zero64, Val.addl;
    try apply Int64.same_if_eq in EQLO; subst;
    try rewrite Int64.add_commut, Int64.add_zero_l in *; trivial;
    try (rewrite <- xor_neg_ltle_cmplu; unfold Val.cmplu;
    trivial; fail);
    try rewrite optbool_mktotal; trivial.
  all:
    try destruct v; simpl; auto;
    try destruct (Archi.ptr64); simpl;
    try rewrite EQIMM;
    try destruct (Int64.ltu _ _);
    try rewrite <- optbool_mktotal; trivial.
Qed.

Lemma simplify_ccompf_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (REG_EQ : forall r : positive, eval_sval ctx s = eval_sval ctx s)
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (expanse_cond_fp false cond_float c
       (make_lfsv_cmp (is_inv_cmp_float c) s s0)) =
  Some (Val.of_optbool (Val.cmpf_bool c v v0)).
Proof.
  intros.
  unfold expanse_cond_fp in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpf.
  - replace (Clt) with (swap_comparison Cgt) by auto;
    rewrite Val.swap_cmpf_bool; trivial.
  - replace (Cle) with (swap_comparison Cge) by auto;
    rewrite Val.swap_cmpf_bool; trivial.
Qed.

Lemma simplify_cnotcompf_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (REG_EQ : forall r : positive, eval_sval ctx s = eval_sval ctx s)
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (expanse_cond_fp true cond_float c
       (make_lfsv_cmp (is_inv_cmp_float c) s s0)) =
  Some (Val.of_optbool (option_map negb (Val.cmpf_bool c v v0))).
Proof.
  intros.
  unfold expanse_cond_fp in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpf.
  1,3,4: apply xor_neg_optb'.
  all: destruct v, v0; simpl; trivial.
  rewrite Float.cmp_ne_eq; rewrite negb_involutive; trivial.
  1: replace (Clt) with (swap_comparison Cgt) by auto; rewrite <- Float.cmp_swap; simpl.
  2: replace (Cle) with (swap_comparison Cge) by auto; rewrite <- Float.cmp_swap; simpl.
  all: destruct (Float.cmp _ _ _); trivial.
Qed.

Lemma simplify_ccompfs_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (REG_EQ : forall r : positive, eval_sval ctx s = eval_sval ctx s)
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),  eval_sval ctx
    (expanse_cond_fp false cond_single c
       (make_lfsv_cmp (is_inv_cmp_float c) s s0)) =
  Some (Val.of_optbool (Val.cmpfs_bool c v v0)).
Proof.
  intros.
  unfold expanse_cond_fp in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpfs.
  - replace (Clt) with (swap_comparison Cgt) by auto;
    rewrite Val.swap_cmpfs_bool; trivial.
  - replace (Cle) with (swap_comparison Cge) by auto;
    rewrite Val.swap_cmpfs_bool; trivial.
Qed.

Lemma simplify_cnotcompfs_correct (ctx: iblock_common_context) c s s0 v v0: forall
  (REG_EQ : forall r : positive, eval_sval ctx s = eval_sval ctx s)
  (OKv1 : eval_sval ctx s = Some v)
  (OKv2 : eval_sval ctx s0 = Some v0),
  eval_sval ctx
    (expanse_cond_fp true cond_single c
       (make_lfsv_cmp (is_inv_cmp_float c) s s0)) =
  Some (Val.of_optbool (option_map negb (Val.cmpfs_bool c v v0))).
Proof.
  intros.
  unfold expanse_cond_fp in *; destruct c; simpl;
  rewrite OKv1, OKv2; trivial;
  unfold Val.cmpfs.
  1,3,4: apply xor_neg_optb'.
  all: destruct v, v0; simpl; trivial.
  rewrite Float32.cmp_ne_eq; rewrite negb_involutive; trivial.
  1: replace (Clt) with (swap_comparison Cgt) by auto; rewrite <- Float32.cmp_swap; simpl.
  2: replace (Cle) with (swap_comparison Cge) by auto; rewrite <- Float32.cmp_swap; simpl.
  all: destruct (Float32.cmp _ _ _); trivial.
Qed.

Lemma simplify_intconst_correct (ctx: iblock_common_context) args l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) nil = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (loadimm32 n) =
  eval_operation (cge ctx) (csp ctx) (Ointconst n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold loadimm32, load_hilo32, make_lfsv_single; simpl.
  specialize make_immed32_sound with (n).
  destruct (make_immed32 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int.eq lo Int.zero) eqn:EQLO; simpl;
  try apply Int.same_if_eq in EQLO; subst;
  try rewrite Int.add_commut, Int.add_zero_l;
  try rewrite ltu_12_wordsize; try rewrite H; trivial.
Qed.

Lemma simplify_longconst_correct (ctx: iblock_common_context) args l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) nil = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (loadimm64 n) =
  eval_operation (cge ctx) (csp ctx) (Olongconst n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold loadimm64, load_hilo64, make_lfsv_single; simpl.
  specialize make_immed64_sound with (n).
  destruct (make_immed64 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
  try apply Int64.same_if_eq in EQLO; subst;
  try rewrite Int64.add_commut, Int64.add_zero_l;
  try rewrite Int64.add_commut;
  try rewrite ltu_12_wordsize; try rewrite H; trivial.
Qed.

Lemma simplify_floatconst_correct (ctx: iblock_common_context) args l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) nil = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (fSop Ofloat_of_bits
                (make_lfsv_single (loadimm64 (Float.to_bits n)))) =
  eval_operation (cge ctx) (csp ctx) (Ofloatconst n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold loadimm64, load_hilo64; simpl.
  specialize make_immed64_sound with (Float.to_bits n).
  destruct (make_immed64 (Float.to_bits n)) eqn:EQMKI; intros;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO;
  simpl.
  - try rewrite Int64.add_commut, Int64.add_zero_l; inv H;
    try rewrite Float.of_to_bits; trivial.
  - apply Int64.same_if_eq in EQLO; subst.
    try rewrite Int64.add_commut, Int64.add_zero_l in H.
    rewrite <- H; try rewrite Float.of_to_bits; trivial.
  - rewrite <- H; try rewrite Float.of_to_bits; trivial.
  - rewrite <- H; try rewrite Float.of_to_bits; trivial.
Qed.

Lemma simplify_singleconst_correct (ctx: iblock_common_context) args l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) nil = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (fSop Osingle_of_bits
                (make_lfsv_single (loadimm32 (Float32.to_bits n)))) =
  eval_operation (cge ctx) (csp ctx) (Osingleconst n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold loadimm32, load_hilo32; simpl.
  specialize make_immed32_sound with (Float32.to_bits n).
  destruct (make_immed32 (Float32.to_bits n)) eqn:EQMKI; intros;
  try destruct (Int.eq lo Int.zero) eqn:EQLO;
  simpl.
  { try rewrite Int.add_commut, Int.add_zero_l; inv H;
    try rewrite Float32.of_to_bits; trivial. }
  all:
    try apply Int.same_if_eq in EQLO; subst;
    try rewrite Int.add_commut, Int.add_zero_l in H; simpl;
    rewrite ltu_12_wordsize; simpl; try rewrite <- H;
    try rewrite Float32.of_to_bits; trivial.
Qed.

Lemma simplify_cast8signed_correct (ctx: iblock_common_context) args sv1 l hlsv: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (fSop (Oshrimm (Int.repr 24))
                (make_lfsv_single
                   (fSop (Oshlimm (Int.repr 24)) (make_lfsv_single sv1)))) =
  eval_operation (cge ctx) (csp ctx) Ocast8signed args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ.
  unfold Val.shr, Val.shl, Val.sign_ext;
  destruct v; simpl; auto.
  assert (A: Int.ltu (Int.repr 24) Int.iwordsize = true) by auto.
  rewrite A. rewrite Int.sign_ext_shr_shl; simpl; trivial. cbn; lia.
Qed.

Lemma simplify_cast16signed_correct (ctx: iblock_common_context) args sv1 l hlsv: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (fSop (Oshrimm (Int.repr 16))
                (make_lfsv_single
                   (fSop (Oshlimm (Int.repr 16)) (make_lfsv_single sv1)))) =
  eval_operation (cge ctx) (csp ctx) Ocast16signed args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ.
  unfold Val.shr, Val.shl, Val.sign_ext;
  destruct v; simpl; auto.
  assert (A: Int.ltu (Int.repr 16) Int.iwordsize = true) by auto.
  rewrite A. rewrite Int.sign_ext_shr_shl; simpl; trivial. cbn; lia.
Qed.

Lemma simplify_addimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (addimm32 sv1 n None) =
  eval_operation (cge ctx) (csp ctx) (Oaddimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold addimm32, opimm32, load_hilo32, make_lfsv_cmp; simpl;
  specialize make_immed32_sound with (n);
  destruct (make_immed32 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int.eq lo Int.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  apply Int.same_if_eq in EQLO; subst;
  rewrite Int.add_commut, Int.add_zero_l;
  rewrite ltu_12_wordsize; trivial.
Qed.

Lemma simplify_andimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (andimm32 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oandimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold andimm32, opimm32, load_hilo32, make_lfsv_cmp; simpl;
  specialize make_immed32_sound with (n);
  destruct (make_immed32 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int.eq lo Int.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  fold (Val.and (Vint imm) v); rewrite Val.and_commut; trivial.
  apply Int.same_if_eq in EQLO; subst;
  rewrite Int.add_commut, Int.add_zero_l;
  rewrite ltu_12_wordsize; trivial.
Qed.

Lemma simplify_orimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (orimm32 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oorimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold orimm32, opimm32, load_hilo32, make_lfsv_cmp; simpl;
  specialize make_immed32_sound with (n);
  destruct (make_immed32 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int.eq lo Int.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  fold (Val.or (Vint imm) v); rewrite Val.or_commut; trivial.
  apply Int.same_if_eq in EQLO; subst;
  rewrite Int.add_commut, Int.add_zero_l;
  rewrite ltu_12_wordsize; trivial.
Qed.

Lemma simplify_xorimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (xorimm32 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oxorimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold xorimm32, opimm32, load_hilo32, make_lfsv_cmp; simpl;
  specialize make_immed32_sound with (n);
  destruct (make_immed32 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int.eq lo Int.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  apply Int.same_if_eq in EQLO; subst;
  rewrite Int.add_commut, Int.add_zero_l;
  rewrite ltu_12_wordsize; trivial.
Qed.

Lemma simplify_shrximm_correct (ctx: iblock_common_context) args fsv sv1 l hlsv n: forall
  (H : (if Int.eq n Int.zero
       then
        Some
          (fSop (OEmayundef (MUshrx n))
             (make_lfsv_cmp false sv1 sv1))
       else
        if Int.eq n Int.one
        then
         Some
           (fSop (OEmayundef (MUshrx n))
              (make_lfsv_cmp false
                 (fSop (Oshrimm Int.one)
                    (make_lfsv_single
                       (fSop Oadd
                          (make_lfsv_cmp false sv1
                             (fSop (Oshruimm (Int.repr 31))
                                (make_lfsv_single sv1))))))
                 (fSop (Oshrimm Int.one)
                    (make_lfsv_single
                       (fSop Oadd
                          (make_lfsv_cmp false sv1
                             (fSop (Oshruimm (Int.repr 31))
                                (make_lfsv_single sv1))))))))
        else
         Some
           (fSop (OEmayundef (MUshrx n))
              (make_lfsv_cmp false
                 (fSop (Oshrimm n)
                    (make_lfsv_single
                       (fSop Oadd
                          (make_lfsv_cmp false sv1
                             (fSop (Oshruimm (Int.sub Int.iwordsize n))
                                (make_lfsv_single
                                   (fSop (Oshrimm (Int.repr 31))
                                      (make_lfsv_single sv1))))))))
                 (fSop (Oshrimm n)
                    (make_lfsv_single
                       (fSop Oadd
                          (make_lfsv_cmp false sv1
                             (fSop (Oshruimm (Int.sub Int.iwordsize n))
                                (make_lfsv_single
                                   (fSop (Oshrimm (Int.repr 31))
                                      (make_lfsv_single sv1)))))))))))
       = Some fsv)
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv =
  eval_operation (cge ctx) (csp ctx) (Oshrximm n) args (cm0 ctx).
Proof.
  intros.
  assert (A: Int.ltu Int.zero (Int.repr 31) = true) by auto.
  assert (B: Int.ltu (Int.repr 31) Int.iwordsize = true) by auto.
  assert (C: Int.ltu Int.one Int.iwordsize = true) by auto.
  destruct (Int.eq n Int.zero) eqn:EQ0;
  destruct (Int.eq n Int.one) eqn:EQ1.
  { apply Int.same_if_eq in EQ0.
    apply Int.same_if_eq in EQ1; subst. discriminate. }
  all:
    simpl in LMAP; inv LMAP; simpl in *; inv H;
    destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv OK;
    destruct (Val.shrx v (Vint n)) eqn:TOTAL; cbn;
    unfold eval_may_undef; rewrite OKv1; rewrite <- ELSVEQ in H0; inv H0.
  2,4,6:
    unfold Val.shrx in TOTAL;
    destruct v; simpl in TOTAL; simpl; auto;
    try rewrite B; simpl; try rewrite C; simpl;
    try destruct (Val.shr _ _);
    destruct (Int.ltu n (Int.repr 31)); simpl; try congruence.
  - destruct v; simpl in TOTAL; simpl; auto.
    apply Int.same_if_eq in EQ0; subst.
    rewrite A, Int.shrx_zero;
    [ try_simplify_someHyps | cbn; lia].
  - apply Int.same_if_eq in EQ1; subst;
    unfold Val.shr, Val.shru, Val.shrx, Val.add; simpl;
    destruct v; simpl in TOTAL; simpl; auto.
    rewrite B, C. rewrite Int.shrx1_shr; auto.
  - exploit Val.shrx_shr_2; eauto. rewrite EQ0.
    intros; subst.
    destruct v; simpl in TOTAL; simpl; auto.
    rewrite B in *.
    destruct Int.ltu eqn:EQN0 in TOTAL; try discriminate.
    simpl in *.
    destruct Int.ltu eqn:EQN1 in TOTAL; try discriminate.
    replace Int.iwordsize with (Int.repr 32) in * by auto.
    rewrite !EQN1. simpl in *.
    destruct Int.ltu eqn:EQN2 in TOTAL; try discriminate.
    rewrite !EQN2. rewrite EQN0. simpl. rewrite TOTAL.
    reflexivity.
Qed.

Lemma simplify_cast32unsigned_correct (ctx: iblock_common_context) args sv1 l hlsv: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (fSop (Oshrluimm (Int.repr 32))
                (make_lfsv_single
                   (fSop (Oshllimm (Int.repr 32))
                      (make_lfsv_single
                         (fSop Ocast32signed (make_lfsv_single sv1)))))) =
  eval_operation (cge ctx) (csp ctx) Ocast32unsigned args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ.
  unfold Val.shrlu, Val.shll, Val.longofint, Val.longofintu.
  destruct v; simpl; auto.
  assert (A: Int.ltu (Int.repr 32) Int64.iwordsize' = true) by auto.
  rewrite A; simpl. rewrite Int64.shru'_shl'; auto.
  replace (Int.ltu (Int.repr 32) (Int.repr 32)) with (false) by auto.
  rewrite cast32unsigned_from_cast32signed.
  replace Int64.zwordsize with 64 by auto.
  rewrite Int.unsigned_repr; cbn; try lia.
  replace (Int.sub (Int.repr 32) (Int.repr 32)) with (Int.zero) by auto.
  rewrite Int64.shru'_zero. reflexivity.
Qed.

Lemma simplify_addlimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (addimm64 sv1 n None) =
  eval_operation (cge ctx) (csp ctx) (Oaddlimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold addimm64, opimm64, load_hilo64, make_lfsv_cmp; simpl;
  specialize make_immed64_sound with (n);
  destruct (make_immed64 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  apply Int64.same_if_eq in EQLO; subst.
  rewrite Int64.add_commut, Int64.add_zero_l; trivial.
Qed.

Lemma simplify_andlimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (andimm64 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oandlimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold andimm64, opimm64, load_hilo64, make_lfsv_cmp; simpl;
  specialize make_immed64_sound with (n);
  destruct (make_immed64 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  fold (Val.andl (Vlong imm) v); rewrite Val.andl_commut; trivial.
  apply Int64.same_if_eq in EQLO; subst;
  rewrite Int64.add_commut, Int64.add_zero_l; trivial.
Qed.

Lemma simplify_orlimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (orimm64 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oorlimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold orimm64, opimm64, load_hilo64, make_lfsv_cmp; simpl;
  specialize make_immed64_sound with (n);
  destruct (make_immed64 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  fold (Val.orl (Vlong imm) v); rewrite Val.orl_commut; trivial.
  apply Int64.same_if_eq in EQLO; subst;
  rewrite Int64.add_commut, Int64.add_zero_l; trivial.
Qed.

Lemma simplify_xorlimm_correct (ctx: iblock_common_context) args sv1 l hlsv n: forall
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx (xorimm64 sv1 n) =
  eval_operation (cge ctx) (csp ctx) (Oxorlimm n) args (cm0 ctx).
Proof.
  intros.
  try_simplify_someHyps; intros.
  unfold xorimm64, opimm64, load_hilo64, make_lfsv_cmp; simpl;
  specialize make_immed64_sound with (n);
  destruct (make_immed64 (n)) eqn:EQMKI; intros; simpl;
  try destruct (Int64.eq lo Int64.zero) eqn:EQLO; simpl;
  destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv ELSVEQ; trivial.
  apply Int64.same_if_eq in EQLO; subst;
  rewrite Int64.add_commut, Int64.add_zero_l; trivial.
Qed.

Lemma simplify_shrxlimm_correct (ctx: iblock_common_context) args fsv sv1 l hlsv n: forall
  (H : (if Int.eq n Int.zero
       then
        Some
          (fSop (OEmayundef (MUshrxl n))
             (make_lfsv_cmp false sv1 sv1))
       else
        if Int.eq n Int.one
        then
         Some
           (fSop (OEmayundef (MUshrxl n))
              (make_lfsv_cmp false
                 (fSop (Oshrlimm Int.one)
                    (make_lfsv_single
                       (fSop Oaddl
                          (make_lfsv_cmp false sv1
                             (fSop (Oshrluimm (Int.repr 63))
                                (make_lfsv_single sv1))))))
                 (fSop (Oshrlimm Int.one)
                    (make_lfsv_single
                       (fSop Oaddl
                          (make_lfsv_cmp false sv1
                             (fSop (Oshrluimm (Int.repr 63))
                                (make_lfsv_single sv1))))))))
        else
         Some
           (fSop (OEmayundef (MUshrxl n))
              (make_lfsv_cmp false
                 (fSop (Oshrlimm n)
                    (make_lfsv_single
                       (fSop Oaddl
                          (make_lfsv_cmp false sv1
                             (fSop (Oshrluimm (Int.sub Int64.iwordsize' n))
                                (make_lfsv_single
                                   (fSop (Oshrlimm (Int.repr 63))
                                      (make_lfsv_single sv1))))))))
                 (fSop (Oshrlimm n)
                    (make_lfsv_single
                       (fSop Oaddl
                          (make_lfsv_cmp false sv1
                             (fSop (Oshrluimm (Int.sub Int64.iwordsize' n))
                                (make_lfsv_single
                                   (fSop (Oshrlimm (Int.repr 63))
                                      (make_lfsv_single sv1)))))))))))
       = Some fsv)
  (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
  (ELSVEQ: list_sval_equiv ctx l hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv =
  eval_operation (cge ctx) (csp ctx) (Oshrxlimm n) args (cm0 ctx).
Proof.
  intros.
  assert (A: Int.ltu Int.zero (Int.repr 63) = true) by auto.
  assert (B: Int.ltu (Int.repr 63) Int64.iwordsize' = true) by auto.
  assert (C: Int.ltu Int.one Int64.iwordsize' = true) by auto.
  destruct (Int.eq n Int.zero) eqn:EQ0;
  destruct (Int.eq n Int.one) eqn:EQ1.
  { apply Int.same_if_eq in EQ0.
    apply Int.same_if_eq in EQ1; subst. discriminate. }
  all:
    simpl in LMAP; inv LMAP; simpl in *; inv H;
    destruct (eval_sval ctx sv1) eqn:OKv1; try congruence; inv OK;
    destruct (Val.shrxl v (Vint n)) eqn:TOTAL; cbn;
    unfold eval_may_undef; rewrite OKv1; rewrite <- ELSVEQ in H0; inv H0.
  2,4,6:
    unfold Val.shrxl in TOTAL;
    destruct v; simpl in TOTAL; simpl; auto;
    try rewrite B; simpl; try rewrite C; simpl;
    try destruct (Val.shrl _ _);
    destruct (Int.ltu n (Int.repr 63)); simpl; try congruence.
  - destruct v; simpl in TOTAL; simpl; auto;
    apply Int.same_if_eq in EQ0; subst;
    rewrite A, Int64.shrx'_zero in *.
    inv TOTAL; simpl; reflexivity.
  - apply Int.same_if_eq in EQ1; subst;
    unfold Val.shrl, Val.shrlu, Val.shrxl, Val.addl; simpl;
    destruct v; simpl in *; try discriminate; trivial.
    rewrite B, C.
    rewrite Int64.shrx'1_shr'; auto.
  - exploit Val.shrxl_shrl_2; eauto. rewrite EQ0.
    intros; subst.
    destruct v; simpl in *; simpl; auto.
    rewrite B in *.
    destruct Int.ltu eqn:EQN0 in TOTAL; try discriminate.
    simpl in *.
    destruct Int.ltu eqn:EQN1 in TOTAL; try discriminate.
    replace Int64.iwordsize' with (Int.repr 64) in * by auto.
    rewrite !EQN1. simpl in *.
    destruct Int.ltu eqn:EQN2 in TOTAL; try discriminate.
    rewrite !EQN2. rewrite EQN0. rewrite TOTAL.
    reflexivity.
Qed.

(** * Main proof of simplification *)

Lemma target_op_expanse_correct ctx op lsv l hlsv fsv args: forall
   (H: target_op_expanse op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
Proof.
  unfold target_op_expanse; simpl.
  destruct target_op_expanse_match; try congruence.
  1-12:
    try_simplify_someHyps;
    try (destruct (eval_sval ctx sv1) eqn:OKv1; try congruence);
    try (destruct (eval_sval ctx sv2) eqn:OKv2; try congruence);
    intros; inv ELSVEQ.
  13-29: intros H; inv H.
  (* Ocmp expansions *)
  - eapply simplify_ccomp_correct; eauto.
  - eapply simplify_ccompu_correct; eauto.
  - eapply simplify_ccompimm_correct; eauto.
  - eapply simplify_ccompuimm_correct; eauto.
  - eapply simplify_ccompl_correct; eauto.
  - eapply simplify_ccomplu_correct; eauto.
  - eapply simplify_ccomplimm_correct; eauto.
  - eapply simplify_ccompluimm_correct; eauto.
  - eapply simplify_ccompf_correct; eauto.
  - eapply simplify_cnotcompf_correct; eauto.
  - eapply simplify_ccompfs_correct; eauto.
  - eapply simplify_cnotcompfs_correct; eauto.
  (* Op expansions *)
  - eapply simplify_floatconst_correct; eauto. 
  - eapply simplify_singleconst_correct; eauto. 
  - eapply simplify_intconst_correct; eauto.
  - eapply simplify_longconst_correct; eauto.
  - eapply simplify_addimm_correct; eauto.
  - eapply simplify_addlimm_correct; eauto.
  - eapply simplify_andimm_correct; eauto.
  - eapply simplify_andlimm_correct; eauto.
  - eapply simplify_orimm_correct; eauto.
  - eapply simplify_orlimm_correct; eauto.
  - eapply simplify_xorimm_correct; eauto.
  - eapply simplify_xorlimm_correct; eauto.
  - eapply simplify_cast8signed_correct; eauto.
  - eapply simplify_cast16signed_correct; eauto.
  - eapply simplify_cast32unsigned_correct; eauto.
  - eapply simplify_shrximm_correct; eauto.
  - eapply simplify_shrxlimm_correct; eauto.
  Qed.
Global Opaque target_op_expanse.
Local Hint Resolve target_op_expanse_correct: core.

Lemma op_strength_reduction_correct ctx op lsv l hlsv fsv args: forall
   (H: op_strength_reduction op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
Proof.
  unfold op_strength_reduction; simpl.
  destruct op; try congruence.
  - eapply sr_addl_correct; eauto.
  - eapply sr_addlimm_correct; eauto.
  - eapply sr_mull_correct; eauto.
  - eapply sr_shllimm_correct; eauto.
Qed.
Global Opaque op_strength_reduction.
Local Hint Resolve op_strength_reduction_correct: core.


(** Rewriting promotions *)

Lemma promote_sval_correct ctx sgn sv:
  eval_sval ctx (promote_sval sgn sv) = option_map (promote_val sgn) (eval_sval ctx sv).
Proof.
  case sgn; simpl; autodestruct; reflexivity.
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
  unfold option_map; autodestruct;
  eapply ok_cast_sgn_correct in EQ3 as ->; eauto.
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
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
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


Theorem rewrite_ops_correct RRULES ctx op lsv iinfo l hlsv fsv pre args
   (H: rewrite_ops RRULES op lsv iinfo = Some (fsv, pre))
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args)
   (PRE: Forall (eval_okclause ctx) pre):
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm0 ctx).
Proof.
  assert (eval_list_sval ctx l = Some args) by congruence.
  revert H; unfold rewrite_ops; autodestruct; eauto;
  autodestruct; injection 3 as ?; subst; eauto.
Qed.

Lemma target_cbranch_expanse_nofail hrs c1 l1 ctx sis c2 l2: forall
  (TARGET: target_cbranch_expanse hrs c1 l1 = Some (c2, l2))
  (REF: ris_refines_ok ctx hrs sis)
  (LMAP: lmap_sv sis l1 = None),
  False.
Proof.
  unfold target_cbranch_expanse, eval_scondition; simpl.
  intros H ? ?. inversion REF.
  destruct c1; try congruence;
  repeat (destruct l1; simpl in H; try congruence);
  revert H; repeat autodestruct; intros; revert LMAP; simpl;
  repeat (destruct (sis _) eqn:GETR; try rewrite <- ALIVE_EQ in GETR; try congruence; clear GETR).
Qed.

Lemma target_cbranch_expanse_correct hrs c1 l1 ctx sis c2 l2 l3: forall
  (TARGET: target_cbranch_expanse hrs c1 l1 = Some (c2, l2))
  (REF: ris_refines_ok ctx hrs sis)
  (LMAP: lmap_sv sis l1 = Some l3),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 l3.
Proof.
  unfold target_cbranch_expanse, eval_scondition; simpl.
  destruct (target_cbranch_expanse_match _ _); simpl; intros.
  (*do 2 autodestruct; simpl; intros; inv TARGET.*)
  (*intros H ? ?. inversion REF.*)
  (*repeat (destruct l1; simpl in H; try congruence); simpl.*)
  1,2,5,6:
    destruct (sis a1) eqn:SIS1; try congruence;
    destruct (sis a2) eqn:SIS2; try congruence;
    destruct (hrs a1) eqn:HRS1 in TARGET; try congruence;
    destruct (hrs a2) eqn:HRS2 in TARGET; try congruence;
    destruct c; inv TARGET; simpl; intros; inv LMAP; simpl;
    fold (eval_osv ctx (Some s1)); fold (eval_osv ctx (Some s2));
    fold (eval_osv ctx (Some s)); fold (eval_osv ctx (Some s0));
    rewrite <- SIS1; rewrite <- SIS2; rewrite <- HRS1; rewrite <- HRS2;
    erewrite !REG_EQ; eauto; repeat autodestruct;
    try replace (Cle) with (swap_comparison Cge) by auto;
    try replace (Clt) with (swap_comparison Cgt) by auto;
    try rewrite Val.swap_cmp_bool; trivial;
    try rewrite Val.swap_cmpu_bool; trivial;
    try rewrite Val.swap_cmpl_bool; trivial;
    try rewrite Val.swap_cmplu_bool; trivial.
  1,2,3,4:
    destruct (sis a1) eqn:SIS1; try congruence;
    destruct (hrs a1) eqn:HRS1 in TARGET; try congruence;
    intros; inv LMAP; simpl;
    try destruct (Int.eq n Int.zero) eqn: EQIMM;
    try apply Int.same_if_eq in EQIMM;
    try destruct (Int64.eq n Int64.zero) eqn: EQIMM;
    try apply Int64.same_if_eq in EQIMM;
    destruct c; inv TARGET; simpl;
    unfold loadimm32, load_hilo32, Val.cmp, Val.cmpu, zero32;
    unfold loadimm64, load_hilo64, Val.cmpl, Val.cmplu, zero64;
    fold (eval_osv ctx (Some s)); fold (eval_osv ctx (Some s0));
    rewrite <- SIS1; rewrite <- HRS1;
    erewrite !REG_EQ; eauto; destruct (eval_osv _ _) eqn:OKv1; try congruence;
    intros; try (specialize make_immed32_sound with (n);
    destruct (make_immed32 n) eqn:EQMKI); intros; simpl;
    intros; try (specialize make_immed64_sound with (n);
    destruct (make_immed64 n) eqn:EQMKI); intros; simpl;
    try rewrite EQLO; simpl;
    try destruct (Int.eq lo Int.zero) eqn:EQLO;
    try destruct (Int64.eq lo Int64.zero) eqn:EQLO;
    try apply Int.same_if_eq in EQLO; simpl; trivial;
    try apply Int64.same_if_eq in EQLO; simpl; trivial;
    unfold eval_may_undef; 
    try erewrite !fsi_sreg_get_correct; eauto;
    try rewrite OKv1; simpl; trivial;
    try destruct v; try rewrite H;
    try rewrite ltu_12_wordsize; try rewrite EQLO;
    try rewrite Int.add_commut, Int.add_zero_l;
    try rewrite Int64.add_commut, Int64.add_zero_l;
    try rewrite Int64.add_commut;
    try rewrite Int.add_zero_l; try rewrite Int64.add_zero_l;
    auto; simpl;
    try rewrite H in EQIMM;
    try rewrite EQLO in EQIMM;
    try rewrite Int.add_commut, Int.add_zero_l in EQIMM;
    try rewrite Int64.add_commut, Int64.add_zero_l in EQIMM;
    try rewrite EQIMM; simpl;
    try destruct (Archi.ptr64); trivial.
  1,2,3,4:
    destruct (sis a1) eqn:SIS1; try congruence;
    destruct (sis a2) eqn:SIS2; try congruence;
    destruct (hrs a1) eqn:HRS1 in TARGET; try congruence;
    destruct (hrs a2) eqn:HRS2 in TARGET; try congruence;
    destruct c; inv TARGET; simpl; intros; inv LMAP; simpl;
    fold (eval_osv ctx (Some s1)); fold (eval_osv ctx (Some s2));
    fold (eval_osv ctx (Some s)); fold (eval_osv ctx (Some s0));
    rewrite <- SIS1; rewrite <- SIS2; rewrite <- HRS1; rewrite <- HRS2;
    erewrite !REG_EQ; eauto; repeat autodestruct;
    unfold zero32, zero64, Val.cmpf, Val.cmpfs;
    destruct v, v0; simpl; trivial;
    try rewrite Float.cmp_ne_eq;
    try rewrite Float32.cmp_ne_eq;
    try rewrite <- Float.cmp_swap; simpl;
    try rewrite <- Float32.cmp_swap; simpl;
    try destruct (Float.cmp _ _); simpl;
    try destruct (Float32.cmp _ _); simpl;
    try rewrite Int.eq_true; simpl;
    try rewrite Int.eq_false; try apply Int.one_not_zero;
    simpl; trivial.
  congruence.
Qed.
Global Opaque target_cbranch_expanse.
Local Hint Resolve target_cbranch_expanse_nofail
  target_cbranch_expanse_correct: core.

Lemma unpromote_condition_correct ctx hrs sis cond argsr args iinfo cond0 args0 pre
  (UNP : unpromote_condition hrs cond argsr iinfo = Some ((cond0, args0), pre))
  (RR  : ris_refines_ok ctx hrs sis)
  (PRE: Forall (eval_okclause ctx) pre)
  (LMAP: lmap_sv sis argsr = Some args):
  eval_scondition ctx cond0 args0 = eval_scondition ctx cond args.
Proof.
  revert UNP; unfold unpromote_condition.
  repeat autodestruct.
  intros UNP MAP_OPT _ CONDP _; injection 1 as ?; subst.
  unfold eval_scondition.
  assert (exists args1, lmap_sv (fun sv => Some sv) l = Some args1 /\ list_sval_equiv ctx args args1)
      as (args1 & ? & ->). {
    revert RR MAP_OPT LMAP; clear; intro RR; revert l args.
    induction argsr as [|r rs]; simpl.
    - do 2 injection 1 as <-; simpl; eauto.
    - do 2 intro; do 2 (do 2 autodestruct; injection 3 as <-); simpl.
      ecase IHrs as (args1s & -> & ->); eauto.
      repeat esplit; simpl.
      apply REG_EQ with (r:=r) in RR as EQ_S0; revert EQ_S0.
      rewrite EQ0, EQ2; simpl; intros ->; reflexivity.
  }
  inversion_clear PRE as [|? ? PROM _]; case PROM as (argsv & EARGS & (PROM & CARGS)).
  exploit unpromote_args_correct; eauto.
    { rewrite EARGS. apply CARGS. }
  rewrite EARGS; simpl. intros ARGS_EQ; rewrite ARGS_EQ.
  assert (L: length argsv = length l). {
    apply eval_list_sval_length in EARGS as <-.
    apply unpromote_args_length in UNP; exact UNP.
  }
  replace (map (promote_valb sgn) (combine (map (fun _ => true) l) argsv)) with (map (promote_val sgn) argsv). 2:{
    revert L; clear; revert l; induction argsv; intros [|]; try discriminate 1; simpl.
    - reflexivity.
    - injection 1 as ?; f_equal. apply IHargsv; auto.
  }
  specialize (PROM sgn); rewrite CONDP in PROM.
  symmetry. exact PROM.
Qed.
Global Opaque unpromote_condition.


Theorem rewrite_cbranches_correct RRULES hrs c1 l1 iinfo ctx sis c2 l2 pre l3: forall
  (H: rewrite_cbranches RRULES hrs c1 l1 iinfo = Some ((c2, l2), pre))
  (REF: ris_refines_ok ctx hrs sis)
  (PRE: Forall (eval_okclause ctx) pre)
  (LMAP: lmap_sv sis l1 = Some l3),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 l3.
Proof.
  unfold rewrite_cbranches; autodestruct.
  - case target_cbranch_expanse as [(cond', args')|] eqn:?. 2:discriminate.
    injection 2 as ?; subst. eauto.
  - eauto using unpromote_condition_correct.
Qed.
