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

Require Import Op.
Require Import OptionMonad.
Require Import BTL_SEtheory BTL_SEsimuref BTL_SEsimplify.
Require Import FunInd.
Require Import Integers.
Require Import Values.
Require Import Compopts.

Import SvalNotations.

Search Int.or.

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
