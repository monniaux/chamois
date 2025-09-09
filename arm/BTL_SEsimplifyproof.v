(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Alexandre Bérard   VERIMAG, UGA                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

Require Import Coqlib.
Require Import Op.
Require Import OptionMonad.
Require Import BTL_SEtheory BTL_SEsimuref BTL_SEsimplify.
Require Import FunInd.
Require Import Integers.
Require Import Values.
Require Import Compopts.
Import Notations.
Import SvalNotations.
Import PureComparisons.

(** Validating properties about expansions *)

Lemma decompose_int_arm_or:
  forall N n p x, List.fold_left Int.or (decompose_int_arm N n p) x = Int.or x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  - apply Int.same_if_eq in EQ. rewrite EQ. rewrite Int.or_zero.
    reflexivity.
  - simpl. rewrite IHN. rewrite Int.or_assoc. f_equal.
    rewrite <- Int.and_or_distrib.
    rewrite Int.or_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_arm_xor:
  forall N n p x, List.fold_left Int.xor (decompose_int_arm N n p) x = Int.xor x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  - apply Int.same_if_eq in EQ. rewrite EQ. rewrite Int.xor_zero. auto.
  - rewrite IHN. rewrite Int.xor_assoc. f_equal. rewrite <- Int.and_xor_distrib.
    rewrite Int.xor_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_arm_add:
  forall N n p x, List.fold_left Int.add (decompose_int_arm N n p) x = Int.add x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  - apply Int.same_if_eq in EQ. rewrite EQ. rewrite Int.add_zero. reflexivity.
  - rewrite IHN. rewrite Int.add_assoc. f_equal. rewrite Int.add_and.
    * rewrite Int.or_not_self. apply Int.and_mone.
    * apply Int.and_not_self.
Qed.

Remark decompose_int_arm_nil:
  forall N n p, decompose_int_arm N n p = nil -> n = Int.zero.
Proof.
  intros. generalize (decompose_int_arm_or N n p Int.zero). rewrite H. simpl.
  rewrite Int.or_commut; rewrite Int.or_zero; auto.
Qed.

Lemma decompose_int_thumb_or:
  forall N n p x, List.fold_left Int.or (decompose_int_thumb N n p) x = Int.or x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  + apply Int.same_if_eq in EQ. rewrite EQ. rewrite Int.or_zero.
    reflexivity.
  + rewrite IHN. rewrite Int.or_assoc. f_equal.
    rewrite <- Int.and_or_distrib.
    rewrite Int.or_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_thumb_xor:
  forall N n p x, List.fold_left Int.xor (decompose_int_thumb N n p) x = Int.xor x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  - apply Int.same_if_eq in EQ. rewrite EQ.
    rewrite Int.xor_zero. reflexivity.
  - rewrite IHN. rewrite Int.xor_assoc. f_equal. rewrite <- Int.and_xor_distrib.
    rewrite Int.xor_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_thumb_add:
  forall N n p x, List.fold_left Int.add (decompose_int_thumb N n p) x = Int.add x n.
Proof.
  induction N; intros; simpl; autodestruct; try_simplify_someHyps; intros.
  - apply Int.same_if_eq in EQ. rewrite EQ. rewrite Int.add_zero. reflexivity.
  - rewrite IHN. rewrite Int.add_assoc. f_equal. rewrite Int.add_and.
    * rewrite Int.or_not_self. apply Int.and_mone.
    * apply Int.and_not_self.
Qed.

Remark decompose_int_thumb_nil:
  forall N n p, decompose_int_thumb N n p = nil -> n = Int.zero.
Proof.
  intros. generalize (decompose_int_thumb_or N n p Int.zero). rewrite H. simpl.
  rewrite Int.or_commut; rewrite Int.or_zero; auto.
Qed.

Lemma decompose_int_general:
  forall (f: val -> int -> val) (g: int -> int -> int),
  (forall v1 n2 n3, f (f v1 n2) n3 = f v1 (g n2 n3)) ->
  (forall n1 n2 n3, g (g n1 n2) n3 = g n1 (g n2 n3)) ->
  (forall n, g Int.zero n = n) ->
  (forall N n p x, List.fold_left g (decompose_int_arm N n p) x = g x n) ->
  (forall N n p x, List.fold_left g (decompose_int_thumb N n p) x = g x n) ->
  forall n v,
  List.fold_left f (decompose_int n) v = f v n.
Proof.
  intros f g DISTR ASSOC ZERO DECOMP1 DECOMP2.
  assert (A: forall l x y, g x (fold_left g l y) = fold_left g l (g x y)).
    induction l; intros; simpl. auto. rewrite IHl. f_equal. rewrite ASSOC; auto.
  assert (B: forall l v n, fold_left f l (f v n) = f v (fold_left g l n)).
    induction l; intros; simpl.
    auto.
    rewrite IHl. rewrite DISTR. repeat f_equal. auto.
  intros. unfold decompose_int, decompose_int_base.
  destruct (thumb tt); [destruct (is_immed_arith_thumb_special n)|].
- reflexivity.
- destruct (decompose_int_thumb 24%nat n Int.zero) eqn:DB.
  + simpl. exploit decompose_int_thumb_nil; eauto. congruence.
  + simpl. rewrite B. f_equal.
    generalize (DECOMP2 24%nat n Int.zero Int.zero).
    rewrite DB; simpl. rewrite ! ZERO. auto.
- destruct (decompose_int_arm 12%nat n Int.zero) eqn:DB.
  + simpl. exploit decompose_int_arm_nil; eauto. congruence.
  + simpl. rewrite B. f_equal.
    generalize (DECOMP1 12%nat n Int.zero Int.zero).
    rewrite DB; simpl. rewrite ! ZERO. auto.
Qed.

Lemma decompose_int_bic:
  forall n v,
  List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int n) v = Val.and v (Vint (Int.not n)).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.and v (Vint (Int.not n))) (g := Int.or).
  intros. rewrite Val.and_assoc. simpl. f_equal. rewrite Int.not_or_and_not. auto.
  apply Int.or_assoc.
  intros. rewrite Int.or_commut. apply Int.or_zero.
  apply decompose_int_arm_or. apply decompose_int_thumb_or.
Qed.

Lemma decompose_int_or:
  forall n v,
  List.fold_left (fun v i => Val.or v (Vint i)) (decompose_int n) v = Val.or v (Vint n).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.or v (Vint n)) (g := Int.or).
  intros. rewrite Val.or_assoc. auto.
  apply Int.or_assoc.
  intros. rewrite Int.or_commut. apply Int.or_zero.
  apply decompose_int_arm_or. apply decompose_int_thumb_or.
Qed.

Lemma decompose_int_xor:
  forall n v,
  List.fold_left (fun v i => Val.xor v (Vint i)) (decompose_int n) v = Val.xor v (Vint n).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.xor v (Vint n)) (g := Int.xor).
  intros. rewrite Val.xor_assoc. auto.
  apply Int.xor_assoc.
  intros. rewrite Int.xor_commut. apply Int.xor_zero.
  apply decompose_int_arm_xor. apply decompose_int_thumb_xor.
Qed.

Lemma decompose_int_add:
  forall n v,
  List.fold_left (fun v i => Val.add v (Vint i)) (decompose_int n) v = Val.add v (Vint n).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.add v (Vint n)) (g := Int.add).
  intros. rewrite Val.add_assoc. auto.
  apply Int.add_assoc.
  intros. rewrite Int.add_commut. apply Int.add_zero.
  apply decompose_int_arm_add. apply decompose_int_thumb_add.
Qed.

Lemma decompose_int_sub:
  forall n v,
  List.fold_left (fun v i => Val.sub v (Vint i)) (decompose_int n) v = Val.sub v (Vint n).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.sub v (Vint n)) (g := Int.add).
  intros. repeat rewrite Val.sub_add_opp. rewrite Val.add_assoc. repeat f_equal.
  rewrite Int.neg_add_distr; auto.
  apply Int.add_assoc.
  intros. rewrite Int.add_commut. apply Int.add_zero.
  apply decompose_int_arm_add. apply decompose_int_thumb_add.
Qed.

Lemma iterate_op_correct v v0 f ctx lfsv op1 op2:
forall
  (H1: eval_list_sval ctx lfsv = Some v)
  (H2: forall k,
       eval_operation (cge ctx) (csp ctx) (op1 k) v (cm1 ctx) =
       Some (f v0 k))
  (H3: forall k v',
       eval_operation (cge ctx) (csp ctx) (op2 k) (v' :: nil) (cm1 ctx) =
       Some (f v' k)),
  forall n,
  eval_sval ctx (iterate_op op1 op2 (decompose_int n) lfsv) =
  Some (List.fold_left f (decompose_int n) v0).
Proof.
  intros. simpl.
  unfold iterate_op. destruct (decompose_int n) eqn:DI.
  unfold decompose_int in DI. destruct (decompose_int_base n); congruence.
  pattern l. apply List.rev_ind; simpl; intros.
  repeat (rewrite List.fold_left_app). simpl. rewrite H1.
  - rewrite H2. reflexivity.
  - repeat (rewrite List.fold_left_app). simpl. rewrite H.
    rewrite H3. reflexivity.
Qed.

Lemma decompose_int_nil: forall n, decompose_int n <> nil.
Proof.
  intros n. destruct (decompose_int n) eqn:DI.
  unfold decompose_int in DI. destruct (decompose_int_base n); congruence.
  congruence.
Qed.

Lemma simplify_loadimm_correct (ctx: iblock_common_context) args l hlsv n:
  forall
   (LMAP: lmap_sv (fun sv => Some sv) nil = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (loadimm n) =
   eval_operation (cge ctx) (csp ctx) (Ointconst n) args (cm1 ctx).
Proof.
  unfold loadimm.
  set (l1 := length (decompose_int n)).
  set (l2 := length (decompose_int (Int.not n))).
  destruct (Nat.leb l1 1%nat).
  (* single mov *)
  - try_simplify_someHyps.
  - destruct (Nat.leb l2 1%nat).
    (* single movn *)
    + try_simplify_someHyps. rewrite Int.not_involutive. reflexivity.
    + destruct Archi.thumb2_support.
      (* unchanged case *)
      * try_simplify_someHyps.
      * destruct (Nat.leb l1 l2).
        (* mov - orr* *)
        -- repeat (try_simplify_someHyps; try autodestruct). intros.
           replace (Vint n) with (List.fold_left (fun v i => Val.or v (Vint i)) (decompose_int n) Vzero).
           ++ apply (iterate_op_correct nil); intros; auto.
              simpl. rewrite Int.or_zero_l. reflexivity.
           ++ rewrite decompose_int_or. simpl. rewrite Int.or_zero_l. reflexivity.
        (* mvn - bic* *)
        -- repeat (try_simplify_someHyps; try autodestruct). intros.
           replace (Vint n) with (List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int (Int.not n)) (Vint Int.mone)).
           ++ apply (iterate_op_correct nil); intros; auto.
              simpl. rewrite Int.and_mone_l. reflexivity.
           ++ rewrite decompose_int_bic. rewrite Int.not_involutive.
              simpl. rewrite Int.and_mone_l. reflexivity.
Qed.

Lemma simplify_addimm_correct (ctx: iblock_common_context) args sv1 l hlsv n:
  forall
   (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (addimm sv1 n) =
   eval_operation (cge ctx) (csp ctx) (Oaddimm n) args (cm1 ctx).
Proof.
  unfold addimm.
  destruct (Int.ltu (Int.repr (Zneg 256)) n).
  (* sub *)
  - repeat (try_simplify_someHyps; try autodestruct). rewrite Val.sub_opp_add.
    reflexivity.
  - repeat (try_simplify_someHyps; try autodestruct).
    (* add - add* *)
    + intros. replace (Val.add v (Vint n)) with
      (fold_left (fun v i => Val.add v (Vint i)) (decompose_int n) v).
      * apply (iterate_op_correct (v :: nil)); auto.
        try_simplify_someHyps.
      * apply decompose_int_add.
    (* sub - sub* *)
    + repeat (try_simplify_someHyps; try autodestruct). intros.
      replace (Val.add v (Vint n)) with
      (fold_left (fun v i => Val.sub v (Vint i)) (decompose_int (Int.neg n)) v).
      * apply (iterate_op_correct (v :: nil)); auto.
        try_simplify_someHyps.
      * rewrite decompose_int_sub. apply Val.sub_opp_add.
Qed.

Lemma simplify_rsubimm_correct (ctx: iblock_common_context) args sv1 l hlsv n:
forall
   (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (rsubimm sv1 n) =
   eval_operation (cge ctx) (csp ctx) (Orsubimm n) args (cm1 ctx).
Proof.
  unfold rsubimm. unfold eval_operation.
  destruct args. 2: destruct args.
  1,3: repeat (try_simplify_someHyps; try autodestruct).
  - intros. replace (Val.sub (Vint n) v) with
    (List.fold_left (fun v i => Val.add v (Vint i)) (decompose_int n) (Val.neg v)).
    + apply (iterate_op_correct (v :: nil));
      repeat (try_simplify_someHyps; try autodestruct).
      intros. rewrite Int.sub_add_opp. rewrite Int.add_commut. reflexivity.
    + rewrite decompose_int_add.
      destruct v; simpl; auto. rewrite Int.sub_add_opp. rewrite Int.add_commut.
      reflexivity.
Qed.

Lemma simplify_andimm_correct (ctx: iblock_common_context) args sv1 l hlsv n:
forall
   (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (andimm sv1 n) =
   eval_operation (cge ctx) (csp ctx) (Oandimm n) args (cm1 ctx).
Proof.
  unfold andimm. destruct (is_immed_arith n);
  repeat (try_simplify_someHyps; try autodestruct).
  intros. replace (Val.and v (Vint n)) with
  (List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int (Int.not n)) v).
  - apply (iterate_op_correct (v :: nil)); try_simplify_someHyps.
  - rewrite decompose_int_bic. rewrite Int.not_involutive. reflexivity.
Qed.

Lemma simplify_orimm_correct (ctx: iblock_common_context) args sv1 l hlsv n:
forall
   (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (orimm sv1 n) =
   eval_operation (cge ctx) (csp ctx) (Oorimm n) args (cm1 ctx).
Proof.
  unfold orimm.
  repeat (try_simplify_someHyps; try autodestruct).
  intros. replace (Val.or v (Vint n)) with
  (List.fold_left (fun v i => Val.or v (Vint i)) (decompose_int n) v).
  - apply (iterate_op_correct (v :: nil)); try_simplify_someHyps.
  - rewrite decompose_int_or. reflexivity.
Qed.

Lemma simplify_xorimm_correct (ctx: iblock_common_context) args sv1 l hlsv n:
forall
   (LMAP: lmap_sv (fun sv => Some sv) (sv1 :: nil) = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx (xorimm sv1 n) =
   eval_operation (cge ctx) (csp ctx) (Oxorimm n) args (cm1 ctx).
Proof.
  unfold xorimm.
  repeat (try_simplify_someHyps; try autodestruct).
  intros. replace (Val.xor v (Vint n)) with
  (List.fold_left (fun v i => Val.xor v (Vint i)) (decompose_int n) v).
  - apply (iterate_op_correct (v :: nil)); try_simplify_someHyps.
  - rewrite decompose_int_xor. reflexivity.
Qed.

Local Open Scope hashlist_full.
Local Open Scope option_monad_scope.
Import ListNotations.

(** Decomposing properties about affine symbolic values *)

Remark select_op_aff32_arm_correct op:
    select_op_aff32_arm op = true -> op = Oadd.
Proof.
  functional inversion 1. reflexivity.
Qed.

Remark is_aff32_arm_correct sv op lsv sv0:
  is_aff32_arm sv = Some (op, lsv, sv0) ->
  exists hid, sv = Sfoldr op lsv sv0 hid /\ select_op_aff32_arm op = true.
Proof.
  functional inversion 1.
  ecase select_op_aff32_arm_correct; eauto.
Qed.

Remark find_subterm_aff32_arm_inl sv l:
  find_subterm_aff32_arm sv = Some (inl l) ->
  exists h1 h2, sv = Sop (Ointconst l) [ \ h1 ] h2.
Proof.
  functional inversion 1. eauto.
Qed.

Remark find_term_const_aff32_arm_correct sv1 sv2: forall l sv3,
  find_term_const_aff32_arm sv1 sv2 = Some (l, sv3) ->
  exists h1 h2,
    sv1 = Sop (Ointconst l) [ \ h1 ] h2 /\ sv2 = sv3 \/
    sv2 = Sop (Ointconst l) [ \ h1 ] h2 /\ sv1 = sv3.
Proof.
  unfold find_term_const_aff32_arm.
  destruct (find_subterm_aff32_arm sv1) as [[l1|rsv1]|] eqn:ST1.
  2,3: destruct (find_subterm_aff32_arm sv2) as [[l2|rsv2]|] eqn:ST2.
  3,4,6,7: congruence.
  all: intros ? ? HI; inv HI.
  1:
    apply find_subterm_aff32_arm_inl in ST1 as (h1' & h2' & SV1); subst;
    do 2 eexists; left; auto.
  all:
    apply find_subterm_aff32_arm_inl in ST2 as (h1' & h2' & SV2); subst;
    do 2 eexists; right; auto.
Qed.

(** * Proofs for affine operations *)
(* The work below is an adaptation from Aarch64 to ARM of Gourdin's work on affine transformations *)

(** Theory of affine values *)

Lemma mul_two_add l:
  Val.mul (Vint (Int.repr 2)) (Vint l) = Val.add (Vint l) (Vint l).
Proof.
  unfold Val.add, Val.mul, Int.mul, Int.add.
  rewrite Int.unsigned_repr. 2: cbn; lia.
  replace 2 with (Z.succ 1) by auto.
  rewrite Z.mul_comm, <- Zmult_succ_r_reverse, Z.mul_1_r; reflexivity.
Qed.

Lemma add_neutral_protected v1 v2:
  Val.add v1 v2 = Val.add v1 (Val.add v2 (Vint Int.zero)).
Proof.
  unfold Val.add. simplify_option;
  try rewrite (Int.add_commut _ Int.zero), Int.add_zero_l; auto.
  replace (Ptrofs.of_int Int.zero) with (Ptrofs.zero) by auto.
  intros; rewrite Ptrofs.add_assoc, Ptrofs.add_zero_l. reflexivity.
Qed.

Lemma mul_shl_one v n:
  Int.ltu n Int.iwordsize = true ->
  Val.mul v (Vint (Int.shl Int.one n)) = Val.shl v (Vint n).
Proof.
  unfold Val.mul, Val.shl; autodestruct.
  intros _ LTU; rewrite LTU; clear LTU; f_equal.
  symmetry; apply Int.shl_mul.
Qed.

(** Affine accumulation properties *)

Definition accv_aff32_arm v1 v2 := Val.add v1 v2.

Remark accv_aff32_arm_eval: forall ctx v1 v2 op,
  select_op_aff32_arm op = true ->
  eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm1 ctx) =
  Some (accv_aff32_arm v1 v2).
Proof.
  intros ctx v1 v2 op. intros SEL. apply select_op_aff32_arm_correct in SEL. subst.
  simpl. reflexivity.
Qed.
Local Hint Resolve accv_aff32_arm_eval: core.

Remark accv_aff32_arm_commut: forall v1 v2,
  accv_aff32_arm v1 v2 = accv_aff32_arm v2 v1.
Proof.
  unfold accv_aff32_arm; intros; rewrite Val.add_commut; auto.
Qed.
Local Hint Resolve accv_aff32_arm_commut: core.

Remark accv_aff32_arm_assoc: forall v1 v2 v3,
  accv_aff32_arm v1 (accv_aff32_arm v2 v3) =
  accv_aff32_arm (accv_aff32_arm v1 v2) v3.
Proof.
  unfold accv_aff32_arm. intros v1 v2 v3.
  rewrite <- Val.add_assoc. reflexivity.
Qed.
Local Hint Resolve accv_aff32_arm_assoc: core.

Remark accv_mul_increment ctx sv1 sv2 sv3 sv4 i:
  find_mul_aff32_arm sv1 = Some (i, sv2) ->
  sv1 = sv3 /\ sv2 = sv4 \/ sv1 = sv4 /\ sv2 = sv3 ->
  eval_sval ctx (build_mul_aff32_arm (build_const_aff32_arm
    (Int.add Int.one i)) sv2) =
  (SOME v1 <- eval_sval ctx sv3
      IN SOME v2 <- eval_sval ctx sv4 IN Some (accv_aff32_arm v1 v2)).
Proof.
  functional inversion 1.
  ecase find_term_const_aff32_arm_correct as (h5 & h6 & [C|C]). eassumption.
  all:
    decompose [and] C; subst; clear C; intros [[C1 C2]|[C1 C2]]; subst;
    simpl; repeat (autodestruct; simpl).
  all:
    intros _ _; do 2 f_equal;
    rewrite Int.mul_add_distr_l, Int.mul_commut, Int.mul_one; auto;
    try rewrite (Int.mul_commut i0 i); auto;
    rewrite Int.add_commut; auto.
Qed.

(** Affine scale properties *)

Definition scalev_aff32_arm l v := Val.mul l v.

Remark scalev_aff32_arm_distr: forall ctx op vl v1 scv1 v2,
  select_op_aff32_arm op = true ->
  scalev_aff32_arm vl v1 = scv1 ->
  eval_operation (cge ctx) (csp ctx) op [scv1; scalev_aff32_arm vl v2]
     (cm1 ctx) =
  (SOME vr <- eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm1 ctx)
     IN Some (scalev_aff32_arm vl vr)).
Proof.
  intros ctx op vl v1 scv1 v2. intro SEL.
  apply select_op_aff32_arm_correct in SEL; subst; simpl.
  intros SCL. inv SCL.
  unfold scalev_aff32_arm. rewrite Val.mul_add_distr_r.
  reflexivity.
Qed.
Local Hint Resolve scalev_aff32_arm_distr: core.

Remark scale_aff32_arm_correct: forall ctx l sv,
  eval_sval ctx (scale_aff32_arm l sv) =
  (SOME v <- eval_sval ctx sv IN Some (scalev_aff32_arm (Vint l) v)).
Proof.
  intros ctx l sv.
  unfold scale_aff32_arm.
  destruct (find_mul_aff32_arm _) eqn:FIND1;
  [ destruct p | destruct (find_subterm_aff32_arm _) as [[|]|] eqn:FIND2 ].
  - (* sv2 = mul *)
    functional inversion FIND1.
    ecase find_term_const_aff32_arm_correct as (h6 & h7 & [C|C]). eassumption.
    all: decompose [and] C; clear C; subst; simpl; autodestruct.
    all: intros _; f_equal; fold (Val.mul (Vint l) (Vint i)).
    all: rewrite Val.mul_assoc; auto.
    rewrite (Val.mul_commut v _); auto.
  - (* sv2 = const *)
    apply find_subterm_aff32_arm_inl in FIND2 as (h3 & h4 & SV); subst.
    simpl; f_equal.
  - (* sv2 = input *)
    functional inversion FIND2; subst; reflexivity.
  - (* sv2 = unknown *)
    simpl; autodestruct.
Qed.
Local Hint Resolve scale_aff32_arm_correct: core.

(** Compare, merge, and "acc0" (addition over the constant term of Sfoldr) *)

Lemma compare_aff32_arm_correct ctx sv1 sv2 sv3:
  compare_aff32_arm sv1 sv2 = Eq ->
  merge_aff32_arm sv1 sv2 = Some sv3 ->
  eval_sval ctx (sv3) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff32_arm v1 v2)).
Proof.
  unfold compare_aff32_arm, merge_aff32_arm.
  destruct (find_mul_aff32_arm sv1) eqn:FIND1;
  destruct (find_mul_aff32_arm sv2) eqn:FIND2;
  try destruct p; try destruct p0;
  intros FCMP HI; inv HI;
  apply fast_cmp_Eq_correct in FCMP; subst; eauto with wlp.
  2,3: eapply accv_mul_increment; eauto.
  - (* mul * mul *)
    functional inversion FIND1.
    functional inversion FIND2.
    subst.
    eapply find_term_const_aff32_arm_correct in H  as (h8  & h9  & SV1).
    eapply find_term_const_aff32_arm_correct in H2 as (h10 & h11 & SV2).
    decompose [or and] SV1; decompose [or and] SV2; clear SV1 SV2; subst; simpl.
    all:
      repeat autodestruct; intros; unfold accv_aff32_arm; f_equal;
      fold (Val.add (Vint i) (Vint i0));
      rewrite Val.mul_add_distr_l; trivial.
    + rewrite (Val.mul_commut (Vint i0) v); reflexivity.
    + rewrite (Val.mul_commut (Vint i) v); reflexivity.
    + rewrite (Val.mul_commut (Vint i) v), (Val.mul_commut (Vint i0) v);
      reflexivity.
  - (* general case *)
    destruct (find_subterm_aff32_arm sv2) as [[|]|] eqn:FIND; try congruence.
    clear FIND; inv H0.
    simpl. repeat (autodestruct; simpl). intros _ _; f_equal.
    apply mul_two_add.
Qed.
Local Hint Resolve compare_aff32_arm_correct: core.

Lemma acc0_aff32_arm_correct: forall ctx sv1 sv2,
  eval_sval ctx (acc0_aff32_arm sv1 sv2) =
  (SOME v1 <- eval_sval ctx sv1
     IN SOME v2 <- eval_sval ctx sv2 IN Some (accv_aff32_arm v1 v2)).
Proof.
  unfold acc0_aff32_arm; intros.
  destruct (find_subterm_aff32_arm sv1) as [[l1|rsv1]|] eqn:ST1.
  destruct (find_subterm_aff32_arm sv2) as [[l2|rsv2]|] eqn:ST2.
  { apply find_subterm_aff32_arm_inl in ST1 as (h1 & h2 & SV1).
    apply find_subterm_aff32_arm_inl in ST2 as (h3 & h4 & SV2).
    subst; unfold build_const_aff32_arm; simpl.
    unfold accv_aff32_arm; simpl; reflexivity. }
  all: simpl; do 2 autodestruct.
Qed.
Local Hint Resolve acc0_aff32_arm_correct: core.

(** Convertion of symbolic values to affine terms *)

Remark foldrof_aff32_arm_break sv op lsv sv0:
  foldrof_aff32_arm sv = (op, lsv, sv0) ->
  is_aff32_arm sv = Some (op, lsv, sv0) \/
  (exists l, find_subterm_aff32_arm sv = Some (inl l) /\
    op = op_aff32_arm /\ lsv = fSnil /\ sv0 = build_const_aff32_arm l) \/
  let lsv' := build_flsv_single sv in
  (op, lsv, sv0) = (op_aff32_arm, lsv', build_const_aff32_arm Int.zero).
Proof.
  unfold foldrof_aff32_arm. repeat autodestruct; intros; subst; inv H; auto.
  right. left. exists i. auto.
Qed.

Lemma foldrof_aff32_arm_correct ctx sv1 sv2 v1 v2 op1 op2 lsv1 lsv2 sv0_1 sv0_2:
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  foldrof_aff32_arm sv1 = (op1, lsv1, sv0_1) ->
  foldrof_aff32_arm sv2 = (op2, lsv2, sv0_2) ->
  exists v1' v2',
    eval_sval ctx (fSfoldr op1 lsv1 sv0_1) = Some v1' /\
    eval_sval ctx (fSfoldr op2 lsv2 sv0_2) = Some v2' /\
    accv_aff32_arm v1 v2 = accv_aff32_arm v1' v2'.
Proof.
  intros ESV1 ESV2 F1 F2.
  apply foldrof_aff32_arm_break in F1.
  apply foldrof_aff32_arm_break in F2.
  decompose [or] F1; decompose [or] F2; clear F1; clear F2.
  (* foldr + foldr *)
  - apply is_aff32_arm_correct in H as (h1 & SVA1 & _).
    apply is_aff32_arm_correct in H0 as (h2 & SVA2 & _).
    subst; eauto.
  (* foldr + const *)
  - apply is_aff32_arm_correct in H as (h1 & SVA1 & _).
    destruct H1 as (l & ST & D). decompose [and] D. clear D. subst.
    apply find_subterm_aff32_arm_inl in ST as (h2 & h3 & SVC).
    exists v1. eexists. split; subst; auto. clear ESV1.
    simpl in *. inv ESV2. split; auto.
  (* foldr + unknown *)
  - apply is_aff32_arm_correct in H as (h1 & SVA & _).
    simpl in H1. inv H1. exists v1. eexists. split. subst. auto. clear ESV1.
    simpl. rewrite ESV2. simpl. split. f_equal.
    apply add_neutral_protected.
  (* const + foldr *)
  - apply is_aff32_arm_correct in H as (h1 & SVA & _).
    destruct H0 as (l & ST & D). decompose [and] D. clear D. subst.
    apply find_subterm_aff32_arm_inl in ST as (h2 & h3 & SVC).
    eexists. exists v2. split; subst; auto. clear ESV2.
    simpl in *. inv ESV1. reflexivity.
  (* const + const *)
  - destruct H0 as (l1 & ST1 & D1). destruct H1 as (l2 & ST2 & D2).
    decompose [and] D1. decompose [and] D2. clear D1. clear D2.
    apply find_subterm_aff32_arm_inl in ST1 as (h1 & h2 & SVC1).
    apply find_subterm_aff32_arm_inl in ST2 as (h3 & h4 & SVC2).
    subst. simpl. eauto.
  (* const + unknown *)
  - destruct H0 as (l & ST & D). decompose [and] D. clear D. subst.
    apply find_subterm_aff32_arm_inl in ST as (h1 & h2 & SVC).
    simpl in H1. inv H1. simpl. rewrite ESV2. simpl.
    do 2 eexists. split; [| split ]; eauto.
    apply add_neutral_protected.
  (* unknown + foldr *)
  - apply is_aff32_arm_correct in H as (h1 & SVA & _).
    simpl in H0. inv H0. eexists. exists v2. split; [| split; [ auto |] ].
    simpl. rewrite ESV1. simpl. f_equal.
    rewrite (Val.add_commut (Val.add _ _) v2).
    rewrite Val.add_commut. apply add_neutral_protected.
  (* unknown + const *)
  - destruct H1 as (l & ST & D). decompose [and] D. clear D. subst.
    apply find_subterm_aff32_arm_inl in ST as (h1 & h2 & SVC).
    simpl in H0. inv H0. simpl. rewrite ESV1. simpl.
    do 2 eexists. split; [| split ]; eauto.
    rewrite (Val.add_commut (Val.add _ _) v2).
    rewrite Val.add_commut. apply add_neutral_protected.
  (* unknown + unknown *)
  - simpl in *. inv H0. inv H1. simpl.
    rewrite ESV1, ESV2. simpl. do 2 eexists. split; [| split ]; eauto.
    rewrite Val.add_assoc, (Val.add_commut (Vint _) (Val.add _ _)).
    rewrite (Val.add_assoc v2 (Vint Int.zero)).
    apply add_neutral_protected.
Qed.

Theorem add_foldr_aff32_arm_correct sv1 sv2: forall fsv v1 v2 ctx,
  add_foldr_aff32_arm sv1 sv2 = Some fsv ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx fsv = Some (Val.add v1 v2).
Proof.
  intros until ctx. unfold add_foldr_aff32_arm.
  do 10 autodestruct. intros p2 p1 ST2 ST1 SEL EQO p4 F2 p3 F1 HI. inv HI.
  intros ESV1 ESV2. exploit (foldrof_aff32_arm_correct ctx sv1 sv2); eauto.
  intros (v1' & v2' & ESVF1 & ESVF2 & ASSEQ).
  apply find_subterm_aff32_arm_inl in ST1 as (h1 & h2 & SL1).
  apply find_subterm_aff32_arm_inl in ST2 as (h3 & h4 & SL2).
  replace (build_const_aff32_arm (Int.add i i0)) with (acc0_aff32_arm s s0)
  by (subst; simpl; auto).
  replace (Val.add v1 v2) with (accv_aff32_arm v1' v2').
  erewrite (merge_correct accv_aff32_arm); eauto.
Qed.

(** Addition over affine forms *)

Lemma sr_add_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil => add_foldr_aff32_arm sv1 sv2
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Oadd args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF X1 ELSVEQ OK; inv X1.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (add_foldr_aff32_arm_correct s s0); auto.
Qed.

Lemma sr_addimm_correct (ctx: iblock_common_context) args fsv lsv l n hlsv: forall
  (H: match lsv with
      | nil => None
      | sv :: nil => add_foldr_aff32_arm (build_const_aff32_arm n) sv
      | sv :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oaddimm n) args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  intros AFF X1 ELSVEQ OK. inv X1.
  simpl in ELSVEQ; revert ELSVEQ. autodestruct. intros.
  rewrite <- ELSVEQ in OK. inv OK.
  rewrite Val.add_commut.
  apply (add_foldr_aff32_arm_correct (build_const_aff32_arm n) s); auto.
Qed.

(** Multiplication over affine forms *)

Theorem find_term_const_rescale_correct sv1 sv2: forall l sv3 v1 v2 ctx,
  find_term_const_aff32_arm sv1 sv2 = Some (l, sv3) ->
  eval_sval ctx sv1 = Some v1 ->
  eval_sval ctx sv2 = Some v2 ->
  eval_sval ctx (rescale select_op_aff32_arm (scale_aff32_arm l) sv3)
  = Some (Val.mul v1 v2).
Proof.
  intros until ctx; intros FIND ESV1 ESV2.
  apply find_term_const_aff32_arm_correct in FIND as (h1 & h2 & [C|C]);
  decompose [and] C; clear C; subst; simpl.
  all: erewrite (rescale_correct (scalev_aff32_arm (Vint l))); eauto;
       rewrite scale_aff32_arm_correct; rewrite ESV1 || rewrite ESV2;
       simpl in ESV1, ESV2; inv ESV1; inv ESV2; try reflexivity.
  rewrite Val.mul_commut; reflexivity.
Qed.

Lemma sr_mul_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: match lsv with
      | nil => None
      | sv1 :: nil => None
      | sv1 :: sv2 :: nil =>
          match find_term_const_aff32_arm sv1 sv2 with
          | Some (l2, sv) => Some (rescale select_op_aff32_arm (scale_aff32_arm l2) sv)
          | None => None
          end
      | sv1 :: sv2 :: _ :: _ => None
      end = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Omul args (cm1 ctx).
Proof.
  repeat (destruct lsv; try congruence); simpl.
  do 2 autodestruct; intros p1 FIND X1 X2 ELSVEQ OK; subst; inv X1; inv X2.
  simpl in ELSVEQ; revert ELSVEQ; do 2 autodestruct; intros.
  rewrite <- ELSVEQ in OK; inv OK.
  apply (find_term_const_rescale_correct s s0); auto.
Qed.

Lemma sr_shift_correct (ctx: iblock_common_context) args fsv lsv l sa hlsv: forall
  (H: op_strength_reduction (Oshift sa) lsv = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oshift sa) args (cm1 ctx).
Proof.
  simpl.
  repeat (destruct lsv; try congruence); simpl.
  destruct sa as [a| | |]; try congruence.
  autodestruct.
  intros p1. intros X1. intros X2. intros ELSVEQ. intros OK. inv X1. inv X2.
  simpl in ELSVEQ. revert ELSVEQ. autodestruct; intros.
  unfold eval_shift.
  rewrite <- ELSVEQ in OK; inv OK.
  set (l := Int.shl Int.one a.(s_amount)).
  set (s0 := build_const_aff32_arm l).
  symmetry in p1; apply negb_sym in p1; simpl in p1.
  assert (find_term_const_aff32_arm s0 s = Some (l, s)).
  - unfold find_term_const_aff32_arm. auto.
  - replace (Val.shl v (Vint a)) with (Val.mul v (Vint l)) by (apply mul_shl_one; auto).
    rewrite Val.mul_commut.
    apply (find_term_const_rescale_correct s0 s); auto.
Qed.

Lemma sr_muladd_correct (ctx: iblock_common_context) args fsv lsv l hlsv: forall
  (H: op_strength_reduction Omla lsv = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) Omla args (cm1 ctx).
Proof.
  simpl.
  repeat (destruct lsv; try congruence); simpl.
  do 2 autodestruct. intros p1 F1. do 2 autodestruct;
  intros p2 F2 X1 X2 ELSVEQ OK; inv X2;
  simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros;
  rewrite <- ELSVEQ in OK; inv OK.
  - apply find_subterm_aff32_arm_inl in F2 as (h1 & h2 & C).
    apply find_term_const_aff32_arm_correct in F1 as (h3 & h4 & [C2|C2]);
    decompose [and] C2; clear C2; subst;
    rewrite Val.add_commut;
    apply (add_foldr_aff32_arm_correct (build_const_aff32_arm i0)
           (rescale select_op_aff32_arm (scale_aff32_arm i) s2)); auto;
    simpl in EQ, EQ0, EQ1;
    erewrite (rescale_correct (scalev_aff32_arm (Vint i))); auto;
    rewrite scale_aff32_arm_correct.
    + rewrite EQ0. inv EQ1. reflexivity.
    + rewrite EQ1. inv EQ0. rewrite Val.mul_commut. reflexivity.
  - apply find_term_const_aff32_arm_correct in F1 as (h1 & h2 & [C|C]);
    decompose [and] C; clear C; subst;
    rewrite Val.add_commut;
    apply (add_foldr_aff32_arm_correct s1
           (rescale select_op_aff32_arm (scale_aff32_arm i) s2)); auto;
    simpl in EQ1, EQ0;
    erewrite (rescale_correct (scalev_aff32_arm (Vint i))); auto;
    rewrite scale_aff32_arm_correct.
    + rewrite EQ0. inv EQ1. reflexivity.
    + rewrite EQ1. inv EQ0. rewrite Val.mul_commut. reflexivity.
  - apply find_term_const_aff32_arm_correct in F1 as (h1 & h2 & [C|C]);
    decompose [and] C; clear C; subst;
    rewrite Val.add_commut;
    apply (add_foldr_aff32_arm_correct s1
           (rescale select_op_aff32_arm (scale_aff32_arm i) s2)); auto;
    simpl in EQ1, EQ0;
    erewrite (rescale_correct (scalev_aff32_arm (Vint i))); auto;
    rewrite scale_aff32_arm_correct.
    + rewrite EQ0. inv EQ1. reflexivity.
    + rewrite EQ1. inv EQ0. rewrite Val.mul_commut. reflexivity.
Qed.

Lemma sr_addshift_correct (ctx: iblock_common_context) args fsv lsv l sa hlsv: forall
  (H: op_strength_reduction (Oaddshift sa) lsv = Some fsv)
  (LMAP: lmap_sv (fun sv : sval => Some sv) lsv = Some l)
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx hlsv)
  (OK: eval_list_sval ctx hlsv = Some args),
  eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) (Oaddshift sa) args (cm1 ctx).
Proof.
  simpl.
  repeat (destruct lsv; try congruence); simpl.
  destruct sa as [a| | |]; try congruence.
  autodestruct. intros p1. do 2 autodestruct;
  intros p2 F2 X1 X2 ELSVEQ OK; inv X2;
  simpl in ELSVEQ; revert ELSVEQ; do 3 autodestruct; intros;
  rewrite <- ELSVEQ in OK; inv OK.
  - apply find_subterm_aff32_arm_inl in F2 as (h1 & h2 & C).
    symmetry in p1; apply negb_sym in p1; simpl in p1.
    all:
    apply (add_foldr_aff32_arm_correct (build_const_aff32_arm i)
           (rescale select_op_aff32_arm
            (scale_aff32_arm (Int.shl Int.one a)) s0)); auto;
    simpl in EQ0, EQ1; inv EQ1.
    subst; simpl. reflexivity. unfold eval_shift.
    set (l := Int.shl Int.one a.(s_amount)).
    set (s1 := build_const_aff32_arm l).
    assert (find_term_const_aff32_arm s1 s0 = Some (l, s0)).
    + unfold find_term_const_aff32_arm. auto.
    + replace (Val.shl v0 (Vint a)) with (Val.mul v0 (Vint l))
      by (apply mul_shl_one; auto).
      rewrite Val.mul_commut.
      apply (find_term_const_rescale_correct s1 s0); auto.
  - apply (add_foldr_aff32_arm_correct s
           (rescale select_op_aff32_arm
            (scale_aff32_arm (Int.shl Int.one a)) s0)); auto.
    symmetry in p1; apply negb_sym in p1; simpl in p1.
    unfold eval_shift.
    set (l := Int.shl Int.one a.(s_amount)).
    set (s1 := build_const_aff32_arm l).
    assert (find_term_const_aff32_arm s1 s0 = Some (l, s0)).
    + unfold find_term_const_aff32_arm. auto.
    + replace (Val.shl v0 (Vint a)) with (Val.mul v0 (Vint l))
      by (apply mul_shl_one; auto).
      rewrite Val.mul_commut.
      apply (find_term_const_rescale_correct s1 s0); auto.
  - apply (add_foldr_aff32_arm_correct s
           (rescale select_op_aff32_arm
            (scale_aff32_arm (Int.shl Int.one a)) s0)); auto.
    symmetry in p1; apply negb_sym in p1; simpl in p1.
    unfold eval_shift.
    set (l := Int.shl Int.one a.(s_amount)).
    set (s1 := build_const_aff32_arm l).
    assert (find_term_const_aff32_arm s1 s0 = Some (l, s0)).
    + unfold find_term_const_aff32_arm. auto.
    + replace (Val.shl v2 (Vint a)) with (Val.mul v2 (Vint l))
      by (apply mul_shl_one; auto).
      rewrite Val.mul_commut.
      apply (find_term_const_rescale_correct s1 s0); auto.
Qed.

(* Main proof of simplification *)
Lemma target_op_expanse_correct ctx op lsv l hlsv fsv args: forall
   (H: target_op_expanse op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  functional inversion 1.
  - eapply simplify_loadimm_correct; eauto.
  - eapply simplify_addimm_correct; eauto.
  - eapply simplify_rsubimm_correct; eauto.
  - eapply simplify_andimm_correct; eauto.
  - eapply simplify_orimm_correct; eauto.
  - eapply simplify_xorimm_correct; eauto.
Qed.
Global Opaque target_op_expanse.
Local Hint Resolve target_op_expanse_correct: core.

Lemma op_strength_reduction_correct ctx op lsv l hlsv fsv args: forall
   (H: op_strength_reduction op lsv = Some fsv)
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  unfold op_strength_reduction.
  destruct op; try congruence.
  - eapply sr_add_correct; eauto.
  - eapply sr_addshift_correct; eauto.
  - eapply sr_addimm_correct; eauto.
  - eapply sr_mul_correct; eauto.
  - eapply sr_muladd_correct; eauto.
  - eapply sr_shift_correct; eauto.
Qed.
Global Opaque op_strength_reduction.
Local Hint Resolve op_strength_reduction_correct: core.

Theorem rewrite_ops_correct RRULES ctx op lsv iinfo l hlsv fsv pre args: forall
   (H: rewrite_ops RRULES op lsv iinfo = Some (fsv, pre))
   (LMAP: lmap_sv (fun sv => Some sv) lsv = Some l)
   (ELSVEQ: list_sval_equiv ctx l hlsv)
   (OK: eval_list_sval ctx hlsv = Some args)
   (PRE: Forall (eval_okclause ctx) pre),
   eval_sval ctx fsv = eval_operation (cge ctx) (csp ctx) op args (cm1 ctx).
Proof.
  intros.
  revert H; unfold rewrite_ops; repeat (autodestruct; eauto);
  try_simplify_someHyps.
Qed.
Global Opaque rewrite_ops.

Theorem rewrite_cbranches_correct RRULES c1 l1 iinfo ctx c2 l2 pre: forall
  (H     : rewrite_cbranches RRULES c1 l1 iinfo = Some ((c2, l2), pre))
  (PRE   : Forall (eval_okclause ctx) pre)
  (AARGS : Forall (fun sv => alive (eval_sval ctx sv)) l1),
  eval_scondition ctx c2 l2 =
  eval_scondition ctx c1 (lsv_of_list l1).
Proof.
  discriminate.
Qed.
Global Opaque rewrite_cbranches.

Local Open Scope impure_scope.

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
