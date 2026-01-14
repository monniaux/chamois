(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           Xavier Leroy       INRIA Paris-Rocquencourt       *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** * Proof of correctness for individual instructions *)

Require Import Coqlib Errors Maps Zbits.
Require Import AST Integers Floats Values Memory Globalenvs Linking Compopts Events.
Require Import Op Locations Machblock Conventions Lia.
Require Import Asmblock Asmblockgen Asmblockgenproof0 Asmblockprops.
Require Import OptionMonad.
Require Import MemcpyTypes.

Module MB := Machblock.
Module AB := Asmblock.

Local Open Scope option_monad_scope.
Local Opaque PregEq.eq.

(** Useful properties of special registers. *)
Lemma preg_of_not_R13:
  forall r, preg_of r <> IR13.
Proof.
  destruct r; simpl; discriminate.
Qed.

Lemma ireg_of_not_R13:
  forall m r, ireg_of m = OK r -> r <> IR13.
Proof.
  unfold ireg_of. intros. destruct (preg_of m) eqn:E; inv H.
  red. intros. elim (preg_of_not_R13 m).
  destruct d. destruct i; inv H1; auto.
  all: try discriminate.
Qed.

Lemma ireg_of_not_R13':
  forall m r, ireg_of m = OK r -> DR (IR r) <> IR13.
Proof.
  intros. generalize (ireg_of_not_R13 _ _ H). congruence.
Qed.
Global Hint Resolve preg_of_not_R13 ireg_of_not_R13 ireg_of_not_R13': asmgen.

Lemma preg_of_not_R14:
  forall r, preg_of r <> IR14.
Proof.
  destruct r; simpl; discriminate.
Qed.

Lemma ireg_of_not_R14:
  forall m r, ireg_of m = OK r -> IR r <> IR IR14.
Proof.
  unfold ireg_of. intros. destruct (preg_of m) eqn:E; inv H.
  red. intros. elim (preg_of_not_R14 m).
  destruct d. destruct i; inv H1; auto.
  all: try discriminate.
Qed.

Lemma ireg_of_not_R14':
  forall m r, ireg_of m = OK r -> DR (IR r) <> IR14.
Proof.
  intros. generalize (ireg_of_not_R14 _ _ H). congruence.
Qed.
Global Hint Resolve preg_of_not_R14 ireg_of_not_R14 ireg_of_not_R14': asmgen.

Definition if_preg (r: preg) : bool :=
  match r with
  | IR _ => true
  | FR _ => true
  | CR _ => false
  | PC   => false
  end.

Lemma data_if_preg: forall r, data_preg r = true -> if_preg r = true.
Proof.
  intros. destruct r. destruct d.
  all: reflexivity || discriminate.
Qed.

Lemma data_preg_not_R14: forall r, data_preg r = true -> r <> IR14.
Proof.
  intros. destruct r. destruct d. destruct i.
  all: simpl in *; congruence.
Qed.

Lemma if_preg_not_PC: forall r, if_preg r = true -> r <> PC.
Proof.
  intros; red; intros; subst; discriminate.
Qed.
Global Hint Resolve data_if_preg if_preg_not_PC: asmgen.

Lemma undef_flags_rs_eq: forall rs r,
  if_preg r = true -> undef_flags rs r = rs  r.
Proof.
  intros. destruct r; reflexivity || discriminate.
Qed.

Lemma undef_flags_rs_eq': forall rs (r: ireg),
  undef_flags rs r = rs  r.
Proof.
  intros. destruct r; reflexivity || discriminate.
Qed.

(** Useful simplification tactic *)

Ltac Simplif :=
  ((rewrite undef_flags_rs_eq by eauto with asmgen)
  || (rewrite undef_flags_rs_eq' by eauto with asmgen)
  || (rewrite Pregmap.gss)
  || (rewrite Pregmap.gso by eauto with asmgen)); auto with asmgen.

Ltac Simpl := repeat Simplif.

(** * Correctness of ARM constructor functions *)

Section CONSTRUCTORS.

Variable ge: genv.

Local Transparent Archi.ptr64.

(** Decomposition of an integer constant *)

Lemma decompose_int_arm_or:
  forall N n p x, List.fold_left Int.or (decompose_int_arm N n p) x = Int.or x n.
Proof.
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.or_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl (Int.repr 3) p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.or_assoc. decEq. rewrite <- Int.and_or_distrib.
  rewrite Int.or_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_arm_xor:
  forall N n p x, List.fold_left Int.xor (decompose_int_arm N n p) x = Int.xor x n.
Proof.
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.xor_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl (Int.repr 3) p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.xor_assoc. decEq. rewrite <- Int.and_xor_distrib.
  rewrite Int.xor_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_arm_add:
  forall N n p x, List.fold_left Int.add (decompose_int_arm N n p) x = Int.add x n.
Proof.
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.add_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl (Int.repr 3) p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.add_assoc. decEq. rewrite Int.add_and.
  rewrite Int.or_not_self. apply Int.and_mone. apply Int.and_not_self.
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
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.or_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl Int.one p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.or_assoc. decEq. rewrite <- Int.and_or_distrib.
  rewrite Int.or_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_thumb_xor:
  forall N n p x, List.fold_left Int.xor (decompose_int_thumb N n p) x = Int.xor x n.
Proof.
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.xor_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl Int.one p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.xor_assoc. decEq. rewrite <- Int.and_xor_distrib.
  rewrite Int.xor_not_self. apply Int.and_mone.
Qed.

Lemma decompose_int_thumb_add:
  forall N n p x, List.fold_left Int.add (decompose_int_thumb N n p) x = Int.add x n.
Proof.
  induction N; intros; simpl.
  predSpec Int.eq Int.eq_spec n Int.zero; simpl.
  subst n. rewrite Int.add_zero. auto.
  auto.
  predSpec Int.eq Int.eq_spec (Int.and n (Int.shl Int.one p)) Int.zero.
  auto.
  simpl. rewrite IHN. rewrite Int.add_assoc. decEq. rewrite Int.add_and.
  rewrite Int.or_not_self. apply Int.and_mone. apply Int.and_not_self.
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
    induction l; intros; simpl. auto. rewrite IHl. decEq. rewrite ASSOC; auto.
  assert (B: forall l v n, fold_left f l (f v n) = f v (fold_left g l n)).
    induction l; intros; simpl.
    auto.
    rewrite IHl. rewrite DISTR. decEq. decEq. auto.
  intros. unfold decompose_int, decompose_int_base.
  destruct (thumb tt); [destruct (is_immed_arith_thumb_special n)|].
- reflexivity.
- destruct (decompose_int_thumb 24%nat n Int.zero) eqn:DB.
  + simpl. exploit decompose_int_thumb_nil; eauto. congruence.
  + simpl. rewrite B. decEq.
    generalize (DECOMP2 24%nat n Int.zero Int.zero).
    rewrite DB; simpl. rewrite ! ZERO. auto.
- destruct (decompose_int_arm 12%nat n Int.zero) eqn:DB.
  + simpl. exploit decompose_int_arm_nil; eauto. congruence.
  + simpl. rewrite B. decEq.
    generalize (DECOMP1 12%nat n Int.zero Int.zero).
    rewrite DB; simpl. rewrite ! ZERO. auto.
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

Lemma decompose_int_bic:
  forall n v,
  List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int n) v = Val.and v (Vint (Int.not n)).
Proof.
  intros. apply decompose_int_general with (f := fun v n => Val.and v (Vint (Int.not n))) (g := Int.or).
  intros. rewrite Val.and_assoc. simpl. decEq. decEq. rewrite Int.not_or_and_not. auto.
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
  intros. repeat rewrite Val.sub_add_opp. rewrite Val.add_assoc. decEq. simpl. decEq.
  rewrite Int.neg_add_distr; auto.
  apply Int.add_assoc.
  intros. rewrite Int.add_commut. apply Int.add_zero.
  apply decompose_int_arm_add. apply decompose_int_thumb_add.
Qed.

Lemma iterate_op_correct:
  forall op1 op2 (f: val -> int -> val) (rs: regset) (r: ireg) m v0 n k,
  (forall (rs:regset) n,
    exec_basic ge (op2 (SOimm n)) rs m =
    Next (undef_flags rs#r <- (f (rs#r) n)) m) ->
  (forall n,
    exec_basic ge (op1 (SOimm n)) rs m =
    Next (undef_flags rs#r <- (f v0 n)) m) ->
  exists rs',
     exec_straight ge (iterate_op op1 op2 (decompose_int n) k) rs m  k rs' m
  /\ rs'#r = List.fold_left f (decompose_int n) v0
  /\ forall r': preg, r' <> r -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros until k; intros SEM2 SEM1.
  unfold iterate_op.
  destruct (decompose_int n) as [ | i tl] eqn:DI.
  unfold decompose_int in DI. destruct (decompose_int_base n); congruence.
  revert k. pattern tl. apply List.rev_ind.
  (* base case *)
  intros; simpl. econstructor.
  split. apply exec_straight_one. rewrite SEM1. reflexivity. intuition Simpl.
  (* inductive case *)
  intros.
  rewrite List.map_app. simpl. rewrite app_ass. simpl.
  destruct (H (op2 (SOimm x) :: k)) as [rs' [A [B C]]].
  econstructor.
  split. eapply exec_straight_trans. eexact A. apply exec_straight_one.
  rewrite SEM2. reflexivity.
  split. rewrite fold_left_app; simpl. Simpl. rewrite B. auto.
  intros; Simpl.
Qed.

(** Loading a constant. *)

Lemma loadimm_correct:
  forall r n k rs m,
  exists rs',
     exec_straight ge (loadimm r n k) rs m  k rs' m
  /\ rs'#r = Vint n
  /\ forall r': preg, r' <> r -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold loadimm.
  set (l1 := length (decompose_int n)).
  set (l2 := length (decompose_int (Int.not n))).
  destruct (Nat.leb l1 1%nat).
{ (* single mov *)
  econstructor; split. apply exec_straight_one. simpl; reflexivity. auto.
  split; intros; Simpl. }
  destruct (Nat.leb l2 1%nat).
{ (* single movn *)
  econstructor; split. apply exec_straight_one.
  simpl. rewrite Int.not_involutive. reflexivity. auto.
  split; intros; Simpl. }
  destruct Archi.thumb2_support.
{ (* movw / movt *)
  unfold loadimm_word.
  destruct (Int.eq (Int.shru n (Int.repr 16)) Int.zero).
  { econstructor; split. 
    apply exec_straight_one. simpl; eauto. auto. split; intros; Simpl. }
  { econstructor; split.
    eapply exec_straight_two. simpl; reflexivity. simpl; reflexivity. auto. auto.
    split; intros; Simpl. simpl. f_equal. rewrite Int.zero_ext_and by lia.
    rewrite Int.and_assoc. change 65535 with (two_p 16 - 1). rewrite Int.and_idem.
    apply Int.same_bits_eq; intros.
    rewrite Int.bits_or, Int.bits_and, Int.bits_shl, Int.testbit_repr by auto.
    rewrite Ztestbit_two_p_m1 by lia. change (Int.unsigned (Int.repr 16)) with 16.
    destruct (zlt i 16).
    rewrite andb_true_r, orb_false_r; auto.
    rewrite andb_false_r; simpl. rewrite Int.bits_shru by lia.
    change (Int.unsigned (Int.repr 16)) with 16. rewrite zlt_true by lia. f_equal; lia.
  }
}
  destruct (Nat.leb l1 l2).
{ (* mov - orr* *)
  replace (Vint n) with (List.fold_left (fun v i => Val.or v (Vint i)) (decompose_int n) Vzero).
  apply iterate_op_correct. simpl.
  reflexivity.
  intros; simpl. rewrite Int.or_commut; rewrite Int.or_zero; auto.
  rewrite decompose_int_or. simpl. rewrite Int.or_commut; rewrite Int.or_zero; auto.
}
{ (* mvn - bic* *)
  replace (Vint n) with (List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int (Int.not n)) (Vint Int.mone)).
  apply iterate_op_correct.
  auto.
  intros. simpl. rewrite Int.and_commut; rewrite Int.and_mone; auto.
  rewrite decompose_int_bic. simpl. rewrite Int.not_involutive. rewrite Int.and_commut. rewrite Int.and_mone; auto.
}
Qed.

(** Add integer immediate. *)

Lemma addimm_correct:
  forall r1 r2 n k rs m,
  exists rs',
     exec_straight ge (addimm r1 r2 n k) rs m  k rs' m
  /\ rs'#r1 = Val.add rs#r2 (Vint n)
  /\ forall r': preg, r' <> r1 -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold addimm.
  destruct (Int.ltu (Int.repr (-256)) n).
  (* sub *)
  econstructor; split. apply exec_straight_one; simpl; auto.
  split; intros; Simpl. apply Val.sub_opp_add.
  destruct (Nat.leb (length (decompose_int n)) (length (decompose_int (Int.neg n)))).
  (* add - add* *)
  replace (Val.add (rs r2) (Vint n))
     with (List.fold_left (fun v i => Val.add v (Vint i)) (decompose_int n) (rs r2)).
  apply iterate_op_correct.
  auto.
  auto.
  apply decompose_int_add.
  (* sub - sub* *)
  replace (Val.add (rs r2) (Vint n))
     with (List.fold_left (fun v i => Val.sub v (Vint i)) (decompose_int (Int.neg n)) (rs r2)).
  apply iterate_op_correct.
  auto.
  auto.
  rewrite decompose_int_sub. apply Val.sub_opp_add.
Qed.

(* And integer immediate *)

Lemma andimm_correct:
  forall r1 r2 n k rs m,
  exists rs',
     exec_straight ge (andimm r1 r2 n k) rs m  k rs' m
  /\ rs'#r1 = Val.and rs#r2 (Vint n)
  /\ forall r': preg, r' <> r1 -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold andimm. destruct (is_immed_arith n).
  (* andi *)
  exists (undef_flags rs#r1 <- (Val.and rs#r2 (Vint n))).
  split. apply exec_straight_one; auto. split; intros; Simpl.
  (* bic - bic* *)
  replace (Val.and (rs r2) (Vint n))
     with (List.fold_left (fun v i => Val.and v (Vint (Int.not i))) (decompose_int (Int.not n)) (rs r2)).
  apply iterate_op_correct.
  auto. auto.
  rewrite decompose_int_bic. rewrite Int.not_involutive. auto.
Qed.

(** Reverse sub immediate *)

Lemma rsubimm_correct:
  forall r1 r2 n k rs m,
  exists rs',
     exec_straight ge (rsubimm r1 r2 n k) rs m  k rs' m
  /\ rs'#r1 = Val.sub (Vint n) rs#r2
  /\ forall r': preg, r' <> r1 -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold rsubimm.
  (* rsb - add* *)
  replace (Val.sub (Vint n) (rs r2))
     with (List.fold_left (fun v i => Val.add v (Vint i)) (decompose_int n) (Val.neg (rs r2))).
  apply iterate_op_correct.
  auto.
  intros. simpl. destruct (rs r2); auto. simpl. rewrite Int.sub_add_opp.
  rewrite Int.add_commut; auto.
  rewrite decompose_int_add.
  destruct (rs r2); simpl; auto. rewrite Int.sub_add_opp. rewrite Int.add_commut; auto.
Qed.

(** Or immediate *)

Lemma orimm_correct:
  forall r1 r2 n k rs m,
  exists rs',
     exec_straight ge (orimm r1 r2 n k) rs m  k rs' m
  /\ rs'#r1 = Val.or rs#r2 (Vint n)
  /\ forall r': preg, r' <> r1 -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold orimm.
  (* ori - ori* *)
  replace (Val.or (rs r2) (Vint n))
     with (List.fold_left (fun v i => Val.or v (Vint i)) (decompose_int n) (rs r2)).
  apply iterate_op_correct.
  auto.
  auto.
  apply decompose_int_or.
Qed.

(** Xor immediate *)

Lemma xorimm_correct:
  forall r1 r2 n k rs m,
  exists rs',
     exec_straight ge (xorimm r1 r2 n k) rs m  k rs' m
  /\ rs'#r1 = Val.xor rs#r2 (Vint n)
  /\ forall r': preg, r' <> r1 -> if_preg r' = true -> rs'#r' = rs#r'.
Proof.
  intros. unfold xorimm.
  (* xori - xori* *)
  replace (Val.xor (rs r2) (Vint n))
     with (List.fold_left (fun v i => Val.xor v (Vint i)) (decompose_int n) (rs r2)).
  apply iterate_op_correct.
  auto.
  auto.
  apply decompose_int_xor.
Qed.

(** Indexed memory loads. *)

Lemma indexed_memory_access_correct:
  forall (P: regset -> Prop) (mk_instr: ireg -> int -> basic)
         (mk_immed: int -> int) (base: ireg) n k (rs: regset) m m',
  (forall (r1: ireg) (rs1: regset) n1 k,
    Val.add rs1#r1 (Vint n1) = Val.add rs#base (Vint n) ->
    (forall (r: preg), if_preg r = true -> r <> IR14 -> rs1 r = rs r) ->
    exists rs',
    exec_straight ge (mk_instr r1 n1 :: k) rs1 m k rs' m' /\ P rs') ->
  exists rs',
     exec_straight ge
        (indexed_memory_access mk_instr mk_immed base n k) rs m
        k rs' m'
  /\ P rs'.
Proof.
  intros until m'; intros SEM.
  unfold indexed_memory_access.
  destruct (Int.eq n (mk_immed n)).
- apply SEM; auto.
- destruct (addimm_correct IR14 base (Int.sub n (mk_immed n)) (mk_instr IR14 (mk_immed n) :: k) rs m)
  as (rs1 & A & B & C).
  destruct (SEM IR14 rs1 (mk_immed n) k) as (rs2 & D & E).
  rewrite B. rewrite Val.add_assoc. f_equal. simpl.
  rewrite Int.sub_add_opp. rewrite Int.add_assoc.
  rewrite (Int.add_commut (Int.neg (mk_immed n))).
  rewrite Int.add_neg_zero. rewrite Int.add_zero. auto.
  auto with asmgen.
  exists rs2; split; auto. eapply exec_straight_trans; eauto.
Qed.

Lemma loadind_int_correct:
  forall (base: ireg) ofs dst (rs: regset) m v k,
  Mem.loadv Mint32 m (Val.offset_ptr rs#base ofs) = Some v ->
  exists rs',
     exec_straight ge (loadind_int base ofs dst k) rs m k rs' m
  /\ rs'#dst = v
  /\ forall r, if_preg r = true -> r <> IR14 -> r <> dst -> rs'#r = rs#r.
Proof.
  intros; unfold loadind_int.
  assert (Val.offset_ptr (rs base) ofs = Val.add (rs base) (Vint (Ptrofs.to_int ofs))).
  { destruct (rs base); try discriminate. simpl. f_equal; f_equal. symmetry; auto with ptrofs. }
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_load. rewrite H1, <- H0.
  unfold exec_load_aux. rewrite H. reflexivity.
  split; intros; Simpl.
Qed.

Lemma loadind_correct:
  forall (base: ireg) ofs ty dst k c (rs: regset) m v,
  loadind base ofs ty dst k = OK c ->
  Mem.loadv (chunk_of_type ty) m (Val.offset_ptr rs#base ofs) = Some v ->
  exists rs',
     exec_straight ge c rs m k rs' m
  /\ rs'#(preg_of dst) = v
  /\ forall r, if_preg r = true -> r <> IR14 -> r <> preg_of dst -> rs'#r = rs#r.
Proof.
  unfold loadind; intros.
  assert (Val.offset_ptr (rs base) ofs = Val.add (rs base) (Vint (Ptrofs.to_int ofs))).
  { destruct (rs base); try discriminate. simpl. f_equal; f_equal. symmetry; auto with ptrofs. }
  destruct ty; destruct (preg_of dst); try destruct d; inv H; simpl in H0.
- (* int *)
  apply loadind_int_correct; auto.
- (* float *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_load. rewrite H, <- H1.
  unfold exec_load_aux. rewrite H0. eauto. auto.
  split; intros; Simpl.
- (* single *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_load. rewrite H, <- H1.
  unfold exec_load_aux. rewrite H0. eauto. auto.
  split; intros; Simpl.
- (* any32 *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_load. rewrite H, <- H1.
  unfold exec_load_aux. rewrite H0. eauto. auto.
  split; intros; Simpl.
- (* any64 *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_load. rewrite H, <- H1.
  unfold exec_load_aux. rewrite H0. eauto. auto.
  split; intros; Simpl.
Qed.

(** Indexed memory stores. *)

Lemma storeind_correct:
  forall (base: ireg) ofs ty src k c (rs: regset) m m',
  storeind src base ofs ty k = OK c ->
  Mem.storev (chunk_of_type ty) m (Val.offset_ptr rs#base ofs) (rs#(preg_of src)) = Some m' ->
  exists rs',
     exec_straight ge c rs m k rs' m'
  /\ forall r, if_preg r = true -> r <> IR14 -> rs'#r = rs#r.
Proof.
  unfold storeind; intros.
  assert (DATA: data_preg (preg_of src) = true) by eauto with asmgen.
  assert (Val.offset_ptr (rs base) ofs = Val.add (rs base) (Vint (Ptrofs.to_int ofs))).
  { destruct (rs base); try discriminate. simpl. f_equal; f_equal. symmetry; auto with ptrofs. }
  destruct ty; destruct (preg_of src); try destruct d; inv H; simpl in H0.
- (* int *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_store. rewrite H, <- H1.
  unfold exec_store_aux. rewrite H2, H0 by auto with asmgen; eauto. auto.
- (* float *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_store. rewrite H, <- H1.
  unfold exec_store_aux. rewrite H2, H0 by auto with asmgen; eauto. auto.
- (* single *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_store. rewrite H, <- H1.
  unfold exec_store_aux. rewrite H2, H0 by auto with asmgen; eauto. auto.
- (* any32 *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_store. rewrite H, <- H1.
  unfold exec_store_aux. rewrite H2, H0 by auto with asmgen; eauto. auto.
- (* any64 *)
  apply indexed_memory_access_correct; intros.
  econstructor; split.
  apply exec_straight_one. simpl. unfold exec_store. rewrite H, <- H1.
  unfold exec_store_aux. rewrite H2, H0 by auto with asmgen; eauto. auto.
Qed.

(** Saving the link register *)

Lemma save_lr_correct:
  forall ofs k (rs: regset) m m',
  Mem.storev Mint32 m (Val.offset_ptr rs#IR13 ofs) (rs#IR14) = Some m' ->
  exists rs',
     exec_straight ge (save_lr ofs k) rs m k rs' m'
  /\ (forall r, if_preg r = true -> r <> IR12 -> rs'#r = rs#r)
  /\ (save_lr_preserves_R12 ofs = true -> rs'#IR12 = rs#IR12).
Proof.
  intros; unfold save_lr, save_lr_preserves_R12.
  set (n := Ptrofs.to_int ofs). set (n1 := mk_immed_mem_word n).
  assert (EQ: Val.offset_ptr rs#IR13 ofs = Val.add rs#IR13 (Vint n)).
  { destruct rs#IR13; try discriminate. simpl. f_equal; f_equal. unfold n; symmetry; auto with ptrofs. }
  destruct (Int.eq n n1).
- econstructor; split. apply exec_straight_one. simpl; unfold exec_store. rewrite <- EQ.
  unfold exec_store_aux. rewrite H; reflexivity. auto.
- destruct (addimm_correct IR12 IR13 (Int.sub n n1) (Pstr IR14 IR12 (SOimm n1) ::bi k) rs m)
  as (rs1 & A & B & C).
  econstructor; split.
  eapply exec_straight_trans. eexact A. 
  apply exec_straight_one. simpl; unfold exec_store.
  rewrite B. rewrite Val.add_assoc. simpl.
  rewrite Int.sub_add_opp. rewrite Int.add_assoc.
  rewrite (Int.add_commut (Int.neg n1)).
  rewrite Int.add_neg_zero. rewrite Int.add_zero. 
  rewrite <- EQ. unfold exec_store_aux. rewrite C by eauto with asmgen. rewrite H. reflexivity.
  auto.
  split. intros; Simpl. apply C. exact H1. exact H0. congruence.
Qed.

(** Translation of shift immediates *)

Lemma transl_shift_correct:
  forall s (r: ireg) (rs: regset),
  eval_shift_op (transl_shift s r) rs = eval_shift s (rs#r).
Proof.
  intros. destruct s; simpl; auto.
Qed.

(** Translation of conditions *)

Lemma compare_int_spec:
  forall rs v1 v2 m,
  let rs1 := compare_int rs v1 v2 m in
     rs1#CN = Val.negative (Val.sub v1 v2)
  /\ rs1#CZ = Val.cmpu (Mem.valid_pointer m) Ceq v1 v2
  /\ rs1#CC = Val.cmpu (Mem.valid_pointer m) Cge v1 v2
  /\ rs1#CV = Val.sub_overflow v1 v2.
Proof.
  intros. unfold rs1. intuition.
Qed.

Lemma compare_int_inv:
  forall rs v1 v2 m,
  let rs1 := compare_int rs v1 v2 m in
  forall r', data_preg r' = true -> rs1#r' = rs#r'.
Proof.
  intros. unfold rs1, compare_int.
  repeat Simplif.
Qed.

Lemma int_signed_eq:
  forall x y, Int.eq x y = zeq (Int.signed x) (Int.signed y).
Proof.
  intros. unfold Int.eq. unfold proj_sumbool.
  destruct (zeq (Int.unsigned x) (Int.unsigned y));
  destruct (zeq (Int.signed x) (Int.signed y)); auto.
  elim n. unfold Int.signed. rewrite e; auto.
  elim n. apply Int.eqm_small_eq; auto with ints.
  eapply Int.eqm_trans. apply Int.eqm_sym. apply Int.eqm_signed_unsigned.
  rewrite e. apply Int.eqm_signed_unsigned.
Qed.

Lemma int_not_lt:
  forall x y, negb (Int.lt y x) = (Int.lt x y || Int.eq x y).
Proof.
  intros. unfold Int.lt. rewrite int_signed_eq. unfold proj_sumbool.
  destruct (zlt (Int.signed y) (Int.signed x)).
  rewrite zlt_false. rewrite zeq_false. auto. lia. lia.
  destruct (zeq (Int.signed x) (Int.signed y)).
  rewrite zlt_false. auto. lia.
  rewrite zlt_true. auto. lia.
Qed.

Lemma int_lt_not:
  forall x y, Int.lt y x = negb (Int.lt x y) && negb (Int.eq x y).
Proof.
  intros. rewrite <- negb_orb. rewrite <- int_not_lt. rewrite negb_involutive. auto.
Qed.

Lemma int_not_ltu:
  forall x y, negb (Int.ltu y x) = (Int.ltu x y || Int.eq x y).
Proof.
  intros. unfold Int.ltu, Int.eq.
  destruct (zlt (Int.unsigned y) (Int.unsigned x)).
  rewrite zlt_false. rewrite zeq_false. auto. lia. lia.
  destruct (zeq (Int.unsigned x) (Int.unsigned y)).
  rewrite zlt_false. auto. lia.
  rewrite zlt_true. auto. lia.
Qed.

Lemma int_ltu_not:
  forall x y, Int.ltu y x = negb (Int.ltu x y) && negb (Int.eq x y).
Proof.
  intros. rewrite <- negb_orb. rewrite <- int_not_ltu. rewrite negb_involutive. auto.
Qed.

Lemma cond_for_signed_cmp_correct:
  forall c v1 v2 rs m b,
  Val.cmp_bool c v1 v2 = Some b ->
  eval_testcond (cond_for_signed_cmp c)
                (compare_int rs v1 v2 m) = Some b.
Proof.
  intros. generalize (compare_int_spec rs v1 v2 m).
  set (rs' := (compare_int rs v1 v2 m)).
  intros [A [B [C D]]].
  destruct v1; destruct v2; simpl in H; inv H.
  unfold eval_testcond. rewrite A; rewrite B; rewrite C; rewrite D.
  simpl. unfold Val.cmp, Val.cmpu.
  rewrite Int.lt_sub_overflow.
  destruct c; simpl.
  destruct (Int.eq i i0); auto.
  destruct (Int.eq i i0); auto.
  destruct (Int.lt i i0); auto.
  rewrite int_not_lt. destruct (Int.lt i i0); simpl; destruct (Int.eq i i0); auto.
  rewrite (int_lt_not i i0). destruct (Int.lt i i0); destruct (Int.eq i i0); reflexivity.
  destruct (Int.lt i i0); reflexivity.
Qed.

Lemma cond_for_unsigned_cmp_correct:
  forall c v1 v2 rs m b,
  Val.cmpu_bool (Mem.valid_pointer m) c v1 v2 = Some b ->
  eval_testcond (cond_for_unsigned_cmp c)
                (compare_int rs v1 v2 m) = Some b.
Proof.
  intros. generalize (compare_int_spec rs v1 v2 m).
  set (rs' := compare_int rs v1 v2 m).
  intros [A [B [C D]]].
  unfold eval_testcond. rewrite B; rewrite C. unfold Val.cmpu, Val.cmp.
  destruct v1; destruct v2; simpl in H; inv H.
(* int int *)
  destruct c; simpl; auto.
  destruct (Int.eq i i0); reflexivity.
  destruct (Int.eq i i0); auto.
  destruct (Int.ltu i i0); auto.
  rewrite (int_not_ltu i i0).  destruct (Int.ltu i i0); destruct (Int.eq i i0); auto.
  rewrite (int_ltu_not i i0). destruct (Int.ltu i i0); destruct (Int.eq i i0); reflexivity.
  destruct (Int.ltu i i0); reflexivity.
(* int ptr *)
  destruct (Int.eq i Int.zero &&
    (Mem.valid_pointer m b0 (Ptrofs.unsigned i0) || Mem.valid_pointer m b0 (Ptrofs.unsigned i0 - 1))) eqn:?; try discriminate.
  destruct c; simpl in *; inv H1.
  rewrite Heqb1; reflexivity.
  rewrite Heqb1; reflexivity.
(* ptr int *)
  destruct (Int.eq i0 Int.zero &&
    (Mem.valid_pointer m b0 (Ptrofs.unsigned i) || Mem.valid_pointer m b0 (Ptrofs.unsigned i - 1))) eqn:?; try discriminate.
  destruct c; simpl in *; inv H1.
  rewrite Heqb1; reflexivity.
  rewrite Heqb1; reflexivity.
(* ptr ptr *)
  simpl.
  fold (Mem.weak_valid_pointer m b0 (Ptrofs.unsigned i)) in *.
  fold (Mem.weak_valid_pointer m b1 (Ptrofs.unsigned i0)) in *.
  destruct (eq_block b0 b1).
  destruct (Mem.weak_valid_pointer m b0 (Ptrofs.unsigned i) &&
            Mem.weak_valid_pointer m b1 (Ptrofs.unsigned i0)); inversion H1.
  destruct c; simpl; auto.
  destruct (Ptrofs.eq i i0); reflexivity.
  destruct (Ptrofs.eq i i0); auto.
  destruct (Ptrofs.ltu i i0); auto.
  rewrite (Ptrofs.not_ltu i i0). destruct (Ptrofs.ltu i i0); simpl; destruct (Ptrofs.eq i i0); auto.
  rewrite (Ptrofs.ltu_not i i0). destruct (Ptrofs.ltu i i0); destruct (Ptrofs.eq i i0); reflexivity.
  destruct (Ptrofs.ltu i i0); reflexivity.
  destruct (Mem.valid_pointer m b0 (Ptrofs.unsigned i) &&
            Mem.valid_pointer m b1 (Ptrofs.unsigned i0)); try discriminate.
  destruct c; simpl in *; inv H1; reflexivity.
Qed.

Lemma compare_float_spec:
  forall rs f1 f2,
  let rs1 := compare_float rs (Vfloat f1) (Vfloat f2) in
     rs1#CN = Val.of_bool (Float.cmp Clt f1 f2)
  /\ rs1#CZ = Val.of_bool (Float.cmp Ceq f1 f2)
  /\ rs1#CC = Val.of_bool (negb (Float.cmp Clt f1 f2))
  /\ rs1#CV = Val.of_bool (negb (Float.cmp Ceq f1 f2 || Float.cmp Clt f1 f2 || Float.cmp Cgt f1 f2)).
Proof.
  intros. intuition.
Qed.

Lemma compare_float_inv:
  forall rs v1 v2,
  let rs1 := compare_float rs v1 v2 in
  forall r', data_preg r' = true -> rs1#r' = rs#r'.
Proof.
  intros. unfold rs1, compare_float.
  assert ((rs#CN <- Vundef #CZ <- Vundef #CC <- Vundef #CV <- Vundef) r' = rs r').
  { repeat Simplif. }
  destruct v1; destruct v2; auto.
  repeat Simplif.
Qed.

Lemma cond_for_float_cmp_correct: forall c v1 v2 b rs,
  Val.cmpf_bool c v1 v2 = Some b ->
  eval_testcond (cond_for_float_cmp c) (compare_float rs v1 v2) = Some b.
Proof.
  intros. destruct v1; try discriminate; destruct v2; simpl in H; inv H. 
  generalize (compare_float_spec rs f f0). 
  set (rs' := compare_float rs (Vfloat f) (Vfloat f0)).
  intros (B & C & D & E).
  unfold eval_testcond; rewrite B, C, D, E.
Local Transparent Float.cmp Float.ordered.
  unfold Float.cmp, Float.ordered;
  destruct c; destruct (Float.compare f f0) as [[]|]; reflexivity.
Qed.

Lemma cond_for_float_not_cmp_correct: forall c v1 v2 b rs,
  option_map negb (Val.cmpf_bool c v1 v2) = Some b ->
  eval_testcond (cond_for_float_not_cmp c) (compare_float rs v1 v2) = Some b.
Proof.
  intros. destruct v1; try discriminate; destruct v2; simpl in H; inv H. 
  generalize (compare_float_spec rs f f0). 
  set (rs' := compare_float rs (Vfloat f) (Vfloat f0)).
  intros (B & C & D & E).
  unfold eval_testcond; rewrite B, C, D, E.
Local Transparent Float.cmp Float.ordered.
  unfold Float.cmp, Float.ordered;
  destruct c; destruct (Float.compare f f0) as [[]|]; reflexivity.
Qed.

Lemma compare_float32_spec:
  forall rs f1 f2,
  let rs1 := compare_float32 rs (Vsingle f1) (Vsingle f2) in
     rs1#CN = Val.of_bool (Float32.cmp Clt f1 f2)
  /\ rs1#CZ = Val.of_bool (Float32.cmp Ceq f1 f2)
  /\ rs1#CC = Val.of_bool (negb (Float32.cmp Clt f1 f2))
  /\ rs1#CV = Val.of_bool (negb (Float32.cmp Ceq f1 f2 || Float32.cmp Clt f1 f2 || Float32.cmp Cgt f1 f2)).
Proof.
  intros. intuition.
Qed.

Lemma compare_float32_inv:
  forall rs v1 v2,
  let rs1 := compare_float32 rs v1 v2 in
  forall r', data_preg r' = true -> rs1#r' = rs#r'.
Proof.
  intros. unfold rs1, compare_float32.
  assert ((rs#CN <- Vundef #CZ <- Vundef #CC <- Vundef #CV <- Vundef) r' = rs r').
  { repeat Simplif. }
  destruct v1; destruct v2; auto.
  repeat Simplif.
Qed.

Lemma cond_for_float32_cmp_correct: forall c v1 v2 b rs,
  Val.cmpfs_bool c v1 v2 = Some b ->
  eval_testcond (cond_for_float_cmp c) (compare_float32 rs v1 v2) = Some b.
Proof.
  intros. destruct v1; try discriminate; destruct v2; simpl in H; inv H.
  generalize (compare_float32_spec rs f f0). 
  set (rs' := compare_float rs (Vsingle f) (Vsingle f0)).
  intros (B & C & D & E).
  unfold eval_testcond; rewrite B, C, D, E.
Local Transparent Float32.cmp Float32.ordered.
  unfold Float32.cmp, Float32.ordered;
  destruct c; destruct (Float32.compare f f0) as [[]|]; reflexivity.
Qed.

Lemma cond_for_float32_not_cmp_correct: forall c v1 v2 b rs,
  option_map negb (Val.cmpfs_bool c v1 v2) = Some b ->
  eval_testcond (cond_for_float_not_cmp c) (compare_float32 rs v1 v2) = Some b.
Proof.
  intros. destruct v1; try discriminate; destruct v2; simpl in H; inv H. 
  generalize (compare_float32_spec rs f f0). 
  set (rs' := compare_float rs (Vsingle f) (Vsingle f0)).
  intros (B & C & D & E).
  unfold eval_testcond; rewrite B, C, D, E.
Local Transparent Float32.cmp Float32.ordered.
  unfold Float32.cmp, Float32.ordered;
  destruct c; destruct (Float32.compare f f0) as [[]|]; reflexivity.
Qed.

Ltac ArgsInv :=
  repeat (match goal with
  | [ H: Error _ = OK _ |- _ ] => discriminate
  | [ H: match ?args with nil => _ | _ :: _ => _ end = OK _ |- _ ] => destruct args
  | [ H: bind _ _ = OK _ |- _ ] => monadInv H
  | [ H: match _ with left _ => _ | right _ => assertion_failed end = OK _ |- _ ] => monadInv H
  | [ H: match _ with true => _ | false => assertion_failed end = OK _ |- _ ] => monadInv H
  end);
  subst;
  repeat (match goal with
  | [ H: ireg_of ?x = OK ?y |- _ ] => simpl in *; rewrite (ireg_of_eq _ _ H) in *
  | [ H: freg_of ?x = OK ?y |- _ ] => simpl in *; rewrite (freg_of_eq _ _ H) in *
  end).

Lemma transl_cond_correct:
  forall cond args k c rs m,
  transl_cond cond args k = OK c ->
  exists rs',
     exec_straight ge c rs m k rs' m
  /\ (forall b,
      eval_condition cond (map rs (map preg_of args)) m = Some b ->
      eval_testcond (cond_for_cond cond) rs' = Some b)
  /\ forall r, data_preg r = true -> rs'#r = rs#r.
Proof.
  intros until m; intros TR. unfold transl_cond in TR; destruct cond; ArgsInv.
  (* Ccomp *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. apply cond_for_signed_cmp_correct.
    apply compare_int_inv.
  (* Ccompu *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros. apply cond_for_unsigned_cmp_correct; auto.
    apply compare_int_inv.
  (* Ccompshift *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split; rewrite transl_shift_correct. intros.
    apply cond_for_signed_cmp_correct; auto.
    apply compare_int_inv.
  (* Ccompushift *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split; rewrite transl_shift_correct. intros.
    apply cond_for_unsigned_cmp_correct; auto.
    apply compare_int_inv.
  (* Ccompimm *)
  - destruct (is_immed_arith i); [| destruct (is_immed_arith (Int.neg i))].
    + econstructor; split. apply exec_straight_one. simpl. auto.
      split. intros. apply cond_for_signed_cmp_correct. auto.
      apply compare_int_inv.
    + econstructor; split. apply exec_straight_one. simpl. auto.
      split. intros. apply cond_for_signed_cmp_correct.
      rewrite Int.neg_involutive. auto.
      apply compare_int_inv.
    + exploit (loadimm_correct IR14). intros [rs' [P [Q R]]].
      econstructor; split.
      eapply exec_straight_trans. eexact P.
      apply exec_straight_one. simpl. rewrite Q, R by eauto with asmgen. auto.
      split. intros. apply cond_for_signed_cmp_correct. auto.
      intros. rewrite compare_int_inv by auto. auto with asmgen.
  (* Ccompuimm *)
  - destruct (is_immed_arith i); [| destruct (is_immed_arith (Int.neg i))].
    + econstructor; split. apply exec_straight_one. simpl. auto.
      split. intros. apply cond_for_unsigned_cmp_correct. auto.
      apply compare_int_inv.
    + econstructor; split. apply exec_straight_one. simpl. auto.
      split. intros. apply cond_for_unsigned_cmp_correct.
      rewrite Int.neg_involutive. auto.
      apply compare_int_inv.
    + exploit (loadimm_correct IR14). intros [rs' [P [Q R]]].
      econstructor; split.
      eapply exec_straight_trans. eexact P.
      apply exec_straight_one. simpl. rewrite Q, R by eauto with asmgen. auto.
      split. intros. apply cond_for_unsigned_cmp_correct. auto.
      intros. rewrite compare_int_inv by auto. auto with asmgen.
  (* Ccompf *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float_cmp_correct. auto.
    apply compare_float_inv.
  (* Cnotcompf *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float_not_cmp_correct. auto.
    apply compare_float_inv.
  (* Ccompfzero *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float_cmp_correct. auto.
    apply compare_float_inv.
  (* Cnotcompfzero *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float_not_cmp_correct. auto.
    apply compare_float_inv.
  (* Ccompfs *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float32_cmp_correct. auto.
    apply compare_float32_inv.
  (* Cnotcompfs *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float32_not_cmp_correct. auto.
    apply compare_float32_inv.
  (* Ccompfszero *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float32_cmp_correct. auto.
    apply compare_float32_inv.
  (* Cnotcompfzero *)
  - econstructor; split. apply exec_straight_one. simpl. auto.
    split. intros.
    apply cond_for_float32_not_cmp_correct. auto.
    apply compare_float32_inv.
Qed.

Lemma transl_cond_correct':
  forall cond args k c tbb rs m,
  transl_cond cond args k = OK c ->
  exists rs',
     exec_straight ge c rs m k rs' m
  /\ (forall b,
      eval_condition cond (map rs (map preg_of args)) m = Some b ->
      eval_testcond (cond_for_cond cond) (incrPC (Ptrofs.repr (size tbb)) rs') = Some b)
  /\ forall r, data_preg r = true -> rs'#r = rs#r.
Proof.
  intros until m; intros TR.
  eapply transl_cond_correct; eauto.
Qed.

Lemma transl_cbranch_correct:
  forall fm f cond args lbl b m rs tbb bdy,
  transl_control fm (MBcond cond args lbl) = OK (bdy, PCtlFlow (Pbc (cond_for_cond cond) lbl)) ->
  eval_condition cond (map rs (map preg_of args)) m = Some b ->
  exists rs',
     exec_straight_opt ge bdy rs m nil rs' m
  /\ exec_cfi ge f (Pbc (cond_for_cond cond) lbl) (incrPC (Ptrofs.repr (size tbb)) rs') m =
        (if b then goto_label f lbl (incrPC (Ptrofs.repr (size tbb)) rs') m else
        Next (incrPC (Ptrofs.repr (size tbb)) rs') m)
  /\ forall r, data_preg r = true -> rs'#r = rs#r.
Proof.
  intros until bdy. intros TR EV.
  unfold transl_control in TR. monadInv TR.
  exploit transl_cond_correct'; eauto. intros (rs' & A & B & C).
  eexists; split.
  apply exec_straight_opt_intro. eexact A.
  split; auto. simpl. rewrite (B b) by auto. auto.
Qed.

(** Translation of arithmetic operations. *)

Ltac TranslOpSimpl :=
  econstructor; split;
  [ apply exec_straight_one; simpl; unfold arith_uf_fn; simpl; eauto
  | split; [try rewrite transl_shift_correct; repeat Simpl | intros; repeat Simpl] ].

Lemma transl_op_correct_same:
  forall op args res k c (rs: regset) m v,
  transl_op op args res k = OK c ->
  eval_operation ge rs#IR13 op (map rs (map preg_of args)) m = Some v ->
  match op with
  | Ocopy | Ocopyimm _ | Ocmp _ | Osel _ | Oaddrstack _ => False
  | _ => True end ->
  exists rs',
     exec_straight ge c rs m k rs' m
  /\ rs'#(preg_of res) = v
  /\ forall r, data_preg r = true -> r <> preg_of res -> preg_notin r (destroyed_by_op op) -> rs'#r = rs#r.
Proof.
  intros until v; intros TR EV NOCMP.
  unfold transl_op in TR; destruct op; ArgsInv; simpl in EV; inv EV; try (TranslOpSimpl; fail).
  (* Omove *)
  - destruct (preg_of res) eqn:RES; try destruct d; try discriminate;
    destruct (preg_of m0) eqn:ARG; try destruct d; inv TR.
    econstructor; split. apply exec_straight_one; simpl; eauto. intuition Simpl.
    econstructor; split. apply exec_straight_one; simpl; eauto. intuition Simpl.
  (* Ocopy *)
  - contradiction.
  (* Ocopyimm *)
  - contradiction.
  (* Ointconst *)
  - generalize (loadimm_correct x i k rs m). intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Oaddrstack *)
  - contradiction.
  (* Ocast8signed *)
  - destruct Archi.thumb2_support.
    econstructor; split. apply exec_straight_one; simpl; eauto. intuition Simpl.
    destruct (rs x0); auto; simpl. rewrite Int.shru_zero. reflexivity.
    set (rs1 := (undef_flags rs#x <- (Val.shl rs#x0 (Vint (Int.repr 24))))).
    set (rs2 := (undef_flags rs1#x <- (Val.shr rs1#x (Vint (Int.repr 24))))).
    exists rs2.
    split. apply exec_straight_two with rs1 m; auto.
    split. unfold rs2; Simpl. unfold rs1; Simpl.
    unfold Val.shr, Val.shl; destruct (rs x0); auto.
    change (Int.ltu (Int.repr 24) Int.iwordsize) with true; simpl.
    f_equal. symmetry. apply (Int.sign_ext_shr_shl 8). compute; intuition congruence.
    intros. unfold rs2, rs1; Simpl.
  (* Ocast16signed *)
  - destruct Archi.thumb2_support.
    econstructor; split. apply exec_straight_one; simpl; eauto. intuition Simpl.
    destruct (rs x0); auto; simpl. rewrite Int.shru_zero. reflexivity.
    set (rs1 := (undef_flags rs#x <- (Val.shl rs#x0 (Vint (Int.repr 16))))).
    set (rs2 := (undef_flags rs1#x <- (Val.shr rs1#x (Vint (Int.repr 16))))).
    exists rs2.
    split. apply exec_straight_two with rs1 m; auto.
    split. unfold rs2; Simpl. unfold rs1; Simpl.
    unfold Val.shr, Val.shl; destruct (rs x0); auto.
    change (Int.ltu (Int.repr 16) Int.iwordsize) with true; simpl.
    f_equal. symmetry. apply (Int.sign_ext_shr_shl 16). compute; intuition congruence.
    intros. unfold rs2, rs1; Simpl.
  (* Oaddimm *)
  - generalize (addimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Orsbimm *)
  - generalize (rsubimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Odiv *)
  - Local Transparent destroyed_by_op.
    unfold destroyed_by_op.
    destruct (Archi.hardware_idiv tt) eqn:?; monadInv EQ3;
    econstructor; split; try apply exec_straight_one; simpl; try rewrite H0;
    try rewrite Heqb; auto;split; Simpl;
    intros; intuition Simpl.
  (* Odivu *)
  - unfold destroyed_by_op.
    destruct (Archi.hardware_idiv tt) eqn:?; monadInv EQ3;
    econstructor; split; try apply exec_straight_one; simpl; try rewrite H0;
    try rewrite Heqb; auto;split; Simpl;
    intros; intuition Simpl.
  (* Oandimm *)
  - generalize (andimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Oorimm *)
  - generalize (orimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Oxorimm *)
  - generalize (xorimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
  (* Oshrximm *)
  - destruct (rs x0) eqn: X0; simpl in H0; try discriminate.
    destruct (Int.ltu i (Int.repr 31)) eqn: LTU; inv H0.
    revert EQ2. predSpec Int.eq Int.eq_spec i Int.zero; intros EQ2.
    (* i = 0 *)
    + inv EQ2. econstructor.
      split. apply exec_straight_one. simpl. reflexivity. auto.
      split. Simpl. unfold Int.shrx. rewrite Int.shl_zero. unfold Int.divs.
      change (Int.signed Int.one) with 1. rewrite Z.quot_1_r. rewrite Int.repr_signed. auto.
      intros. Simpl.
    (* i <> 0 *)
    + revert EQ2. predSpec Int.eq Int.eq_spec i Int.one; intros EQ2.
      * inv EQ2.
        econstructor; split.
        eapply exec_straight_two; simpl; reflexivity.
        split.
        -- rewrite X0.
           rewrite Int.shrx1_shr by reflexivity.
           Simpl.
        -- intros.
           Simpl.
      * clear H0. inv EQ2.
        assert (LTU': Int.ltu (Int.sub Int.iwordsize i) Int.iwordsize = true).
        -- generalize (Int.ltu_inv _ _ LTU). intros.
           unfold Int.sub, Int.ltu. rewrite Int.unsigned_repr_wordsize.
           rewrite Int.unsigned_repr. apply zlt_true.
           assert (Int.unsigned i <> 0).
           { red; intros; elim H. rewrite <- (Int.repr_unsigned i). rewrite H1; reflexivity. }
           lia.
           change (Int.unsigned (Int.repr 31)) with (Int.zwordsize - 1) in H0.
           generalize Int.wordsize_max_unsigned; lia.
        -- assert (LTU'': Int.ltu i Int.iwordsize = true).
           { generalize (Int.ltu_inv _ _ LTU). intros.
             unfold Int.ltu. rewrite Int.unsigned_repr_wordsize. apply zlt_true.
             change (Int.unsigned (Int.repr 31)) with (Int.zwordsize - 1) in H0.
             lia. }
           set (j := Int.sub Int.iwordsize i) in *.
           set (rs1 := (undef_flags rs#IR14 <- (Val.shr (Vint i0) (Vint (Int.repr 31))))).
           set (rs2 := (undef_flags rs1#IR14 <- (Val.add (Vint i0) (Val.shru rs1#IR14 (Vint j))))).
           set (rs3 := (undef_flags rs2#x <- (Val.shr rs2#IR14 (Vint i)))).
           exists rs3; split.
           apply exec_straight_three with rs1 m rs2 m.
           simpl. rewrite X0; reflexivity.
           simpl. f_equal. Simpl. replace (rs1 x0) with (rs x0). rewrite X0; reflexivity.
           unfold rs1; Simpl.
           reflexivity.
           auto. auto.
           split. unfold rs3; Simpl. unfold rs2; Simpl. unfold rs1; Simpl.
           simpl. change (Int.ltu (Int.repr 31) Int.iwordsize) with true. simpl.
           rewrite LTU'; simpl. rewrite LTU''; simpl.
           f_equal. symmetry. apply Int.shrx_shr_2. assumption.
           intros. unfold rs3; Simpl. unfold rs2; Simpl. unfold rs1; Simpl.
  (* Ointoffloat *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    Transparent destroyed_by_op.
    simpl. intuition Simpl.
  (* Ointuoffloat *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Ofloatofint *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Ofloatofintu *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Ointofsingle *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Ointuofsingle *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Osingleofint *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Osingleofintu *)
  - econstructor; split. apply exec_straight_one. simpl. rewrite H0; simpl. eauto.
    simpl. intuition Simpl.
  (* Ocmp *)
  - contradiction.
  (* Osel *)
  - contradiction.
  (* Oaddimm_reg *)
  - generalize (addimm_correct x x0 i k rs m).
    intros [rs' [A [B C]]].
    exists rs'; auto with asmgen.
Qed.

Lemma transl_op_correct:
  forall op args res k c (rs: regset) m v,
  transl_op op args res k = OK c ->
  eval_operation ge rs#SP op (map rs (map preg_of args)) m = Some v ->
  exists rs',
     exec_straight ge c rs m k rs' m
  /\ Val.lessdef v rs'#(preg_of res)
  /\ forall r, data_preg r = true -> r <> preg_of res -> preg_notin r (destroyed_by_op op) -> rs'#r = rs#r.
Proof.
  intros.
  assert (SAME:
    (exists rs', exec_straight ge c rs m k rs' m
         /\ rs'#(preg_of res) = v
         /\ forall r, data_preg r = true -> r <> preg_of res -> preg_notin r (destroyed_by_op op) -> rs'#r = rs#r) ->
     exists rs', exec_straight ge c rs m k rs' m
         /\ Val.lessdef v rs'#(preg_of res)
         /\ forall r, data_preg r = true -> r <> preg_of res -> preg_notin r (destroyed_by_op op) -> rs'#r = rs#r).
  { intros (rs' & A & B & C). subst v; exists rs'; auto. }
  destruct op; try (apply SAME; eapply transl_op_correct_same; eauto; fail).
  (* Ocopy *)
  - clear SAME; simpl in *; ArgsInv.
    cbn in H0. inv H0.
    eexists. split.
    { apply exec_straight_one; reflexivity. }
    split.
    { apply Val.lessdef_refl. }
    reflexivity.
  (* Ocopy *)
  - clear SAME; simpl in *; ArgsInv.
    cbn in H0. inv H0.
    eexists. split.
    { apply exec_straight_one; reflexivity. }
    split.
    { apply Val.lessdef_refl. }
    reflexivity.
  (* Oaddrstack *)
  - clear SAME; simpl in *; ArgsInv.
    destruct (addimm_correct x IR13 (Ptrofs.to_int i) k rs m) as [rs' [EX [RES OTH]]].
    exists rs'; split. auto. split.
    rewrite RES; inv H0. destruct (rs IR13); simpl; auto. rewrite Ptrofs.of_int_to_int; auto.
    intros; apply OTH; eauto with asmgen.
  (* Ocmp *)
  - clear SAME. simpl in H. monadInv H. simpl in H0. inv H0.
    rewrite (ireg_of_eq _ _ EQ).
    exploit transl_cond_correct; eauto. instantiate (1 := rs). instantiate (1 := m). intros [rs1 [A [B C]]].
    econstructor; split.
    eapply exec_straight_trans. eexact A. apply exec_straight_one. simpl; eauto. auto.
    split; intros; Simpl.
    destruct (eval_condition c0 (map rs (map preg_of args)) m) as [b|]; simpl; auto.
    rewrite (B b) by auto. auto.
  (* Osel *)
  - clear SAME. unfold transl_op in H; ArgsInv. simpl in H0; inv H0.
    assert (D1: data_preg (preg_of m0) = true) by auto with asmgen.
    assert (D2: data_preg (preg_of m1) = true) by auto with asmgen.
    destruct (preg_of res) as [[ir|fr]|cr|] eqn:RES;
    monadInv H.
    + inv EQ2. rewrite (ireg_of_eq _ _ EQ), (ireg_of_eq _ _ EQ1) in *.
      destruct (ireg_eq x x0); inv H0.
      * econstructor; split.
        apply exec_straight_one; simpl; eauto.
        split; intros; Simpl.
        destruct (eval_condition c0 (map rs (map preg_of args)) m); simpl; eauto.
        destruct b; eauto using Val.lessdef_normalize.
      * exploit transl_cond_correct; eauto. instantiate (1 := rs). instantiate (1 := m). intros (rs1 & A & B & C).
        econstructor; split.
        eapply exec_straight_trans. eexact A. apply exec_straight_one. simpl; eauto. auto.
        split; intros; Simpl.
        destruct (eval_condition c0 (map rs (map preg_of args)) m) as [b|]; simpl; auto.
        rewrite (B b) by auto.
        destruct b; rewrite !C by auto; apply Val.lessdef_refl.
    + inv EQ2. rewrite (freg_of_eq _ _ EQ), (freg_of_eq _ _ EQ1) in *.
      destruct (freg_eq x x0); inv H0.
      * econstructor; split.
        apply exec_straight_one; simpl; eauto.
        split; intros; Simpl.
        destruct (eval_condition c0 (map rs (map preg_of args)) m); simpl; eauto.
        destruct b; eauto using Val.lessdef_normalize.
      * exploit transl_cond_correct; eauto. instantiate (1 := rs). instantiate (1 := m). intros [rs1 [A [B C]]].
        econstructor; split.
        eapply exec_straight_trans. eexact A. apply exec_straight_one. simpl; eauto. auto.
        split; intros; Simpl.
        rewrite ! C by auto.
        destruct (eval_condition c0 (map rs (map preg_of args)) m) as [b|]; simpl; auto.
        rewrite (B b) by auto. destruct b; apply Val.lessdef_refl.
Qed.

Lemma transl_memory_access_correct:
  forall (P: regset -> Prop) (mk_instr_imm: ireg -> int -> basic)
         (mk_instr_gen: option (ireg -> shift_op -> basic))
         (mk_immed: int -> int)
         addr args k c (rs: regset) a m m',
  transl_memory_access mk_instr_imm mk_instr_gen mk_immed addr args k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  match a with Vptr _ _ => True | _ => False end ->
  (forall (r1: ireg) (rs1: regset) n k,
    Val.add rs1#r1 (Vint n) = a ->
    (forall (r: preg), if_preg r = true -> r <> IR14 -> rs1 r = rs r) ->
    exists rs',
    exec_straight ge (mk_instr_imm r1 n :: k) rs1 m k rs' m' /\ P rs') ->
  match mk_instr_gen with
  | None => True
  | Some mk =>
      (forall (r1: ireg) (sa: shift_op) k,
      Val.add rs#r1 (eval_shift_op sa rs) = a ->
       exists rs',
      exec_straight ge (mk r1 sa :: k) rs m k rs' m' /\ P rs')
  end ->
  exists rs',
    exec_straight ge c rs m k rs' m' /\ P rs'.
Proof.
  intros until m'; intros TR EA ADDR MK1 MK2.
  unfold transl_memory_access in TR; destruct addr; ArgsInv; simpl in EA; inv EA.
  (* Aindexed *)
  apply indexed_memory_access_correct. exact MK1.
  (* Aindexed2 *)
  destruct mk_instr_gen as [mk | ]; monadInv TR. apply MK2.
  simpl. erewrite ! ireg_of_eq; eauto.
  (* Aindexed2shift *)
  destruct mk_instr_gen as [mk | ]; monadInv TR. apply MK2.
  erewrite ! ireg_of_eq; eauto. rewrite transl_shift_correct. auto.
  (* Ainstack *)
  inv TR. apply indexed_memory_access_correct. intros. eapply MK1; eauto.
  rewrite H. destruct (rs IR13); try contradiction. simpl. f_equal; f_equal. auto with ptrofs.
Qed.

Lemma transl_load_int_correct:
  forall mk_instr is_immed dst addr args k c (rs: regset) a chunk m v,
  transl_memory_access_int mk_instr is_immed dst addr args k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.loadv chunk m a = Some v ->
  (forall (r1 r2: ireg) (sa: shift_op) (rs1: regset),
    exec_basic ge (mk_instr r1 r2 sa) rs1 m =
    exec_load_aux chunk (Val.add rs1#r2 (eval_shift_op sa rs1)) r1 rs1 m) ->
  exists rs',
      exec_straight ge c rs m k rs' m
   /\ rs'#(preg_of dst) = v
   /\ forall r, data_preg r = true -> r <> preg_of dst -> rs'#r = rs#r.
Proof.
  intros. monadInv H. erewrite ireg_of_eq by eauto.
  eapply transl_memory_access_correct; eauto.
  destruct a; discriminate || trivial.
  intros; simpl. econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_load_aux. simpl eval_shift_op. rewrite H. rewrite H1. eauto. auto.
  split. Simpl. intros. Simpl.
  econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_load_aux. rewrite H. rewrite H1. eauto. auto.
  split. Simpl. intros; Simpl.
Qed.

Lemma transl_load_float_correct:
  forall mk_instr is_immed dst addr args k c (rs: regset) a chunk m v,
  transl_memory_access_float mk_instr is_immed dst addr args k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.loadv chunk m a = Some v ->
  (forall (r1: freg) (r2: ireg) (n: int) (rs1: regset),
    exec_basic ge (mk_instr r1 r2 n) rs1 m =
    exec_load_aux chunk (Val.add rs1#r2 (Vint n)) r1 rs1 m) ->
  exists rs',
      exec_straight ge c rs m k rs' m
   /\ rs'#(preg_of dst) = v
   /\ forall r, data_preg r = true -> r <> preg_of dst -> rs'#r = rs#r.
Proof.
  intros. monadInv H. erewrite freg_of_eq by eauto.
  eapply transl_memory_access_correct; eauto.
  destruct a; discriminate || trivial.
  intros; simpl. econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_load_aux. rewrite H. rewrite H1. eauto. auto.
  split. Simpl. intros; Simpl.
  simpl; auto.
Qed.

Lemma transl_store_int_correct:
  forall mr mk_instr is_immed src addr args k c (rs: regset) a chunk m m',
  transl_memory_access_int mk_instr is_immed src addr args k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.storev chunk m a rs#(preg_of src) = Some m' ->
  (forall (r1 r2: ireg) (sa: shift_op) (rs1: regset),
    exec_basic ge (mk_instr r1 r2 sa) rs1 m =
    exec_store_aux chunk (Val.add rs1#r2 (eval_shift_op sa rs1)) r1 rs1 m) ->
  exists rs',
      exec_straight ge c rs m k rs' m'
   /\ forall r, data_preg r = true -> preg_notin r mr -> rs'#r = rs#r.
Proof.
  intros. assert (DR: data_preg (preg_of src) = true) by eauto with asmgen.
  monadInv H. erewrite ireg_of_eq in * by eauto.
  eapply transl_memory_access_correct; eauto.
  destruct a; discriminate || trivial.
  intros; simpl. econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_store_aux. simpl eval_shift_op. rewrite H. rewrite H3; eauto with asmgen.
  rewrite H1. eauto. auto.
  intros; auto with asmgen.
  econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_store_aux. rewrite H. rewrite H1. eauto. auto.
Qed.

Lemma transl_store_float_correct:
  forall mr mk_instr is_immed src addr args k c (rs: regset) a chunk m m',
  transl_memory_access_float mk_instr is_immed src addr args k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.storev chunk m a rs#(preg_of src) = Some m' ->
  (forall (r1: freg) (r2: ireg) (n: int) (rs1: regset),
    exec_basic ge (mk_instr r1 r2 n) rs1 m =
    exec_store_aux chunk (Val.add rs1#r2 (Vint n)) r1 rs1 m) ->
  exists rs',
      exec_straight ge c rs m k rs' m'
   /\ forall r, data_preg r = true -> preg_notin r mr -> rs'#r = rs#r.
Proof.
  intros. assert (DR: data_preg (preg_of src) = true) by eauto with asmgen.
  monadInv H. erewrite freg_of_eq in * by eauto.
  eapply transl_memory_access_correct; eauto.
  destruct a; discriminate || trivial.
  intros; simpl. econstructor; split. apply exec_straight_one.
  rewrite H2. unfold exec_store_aux. rewrite H. rewrite H3; auto with asmgen. rewrite H1. eauto. auto.
  intros; auto with asmgen.
  simpl; auto.
Qed.

Lemma transl_load_correct:
  forall trap chunk addr args dst k c (rs: regset) a m v,
  transl_load trap chunk addr args dst k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.loadv chunk m a = Some v ->
  exists rs',
      exec_straight ge c rs m k rs' m
   /\ rs'#(preg_of dst) = v
   /\ forall r, data_preg r = true -> r <> preg_of dst -> rs'#r = rs#r.
Proof.
  intros.
  destruct trap; simpl in H. 2: discriminate.
  destruct chunk; simpl in H; try discriminate;
  eauto using transl_load_int_correct, transl_load_float_correct.
Qed.

Lemma transl_store_correct:
  forall chunk addr args src k c (rs: regset) a m m',
  transl_store chunk addr args src k = OK c ->
  eval_addressing ge (rs#SP) addr (map rs (map preg_of args)) = Some a ->
  Mem.storev chunk m a rs#(preg_of src) = Some m' ->
  exists rs',
      exec_straight ge c rs m k rs' m'
   /\ forall r, data_preg r = true -> preg_notin r (destroyed_by_store chunk addr) -> rs'#r = rs#r.
Proof.
  intros. destruct chunk; simpl in H; try discriminate;
  eauto using transl_store_int_correct, transl_store_float_correct.
Qed.

Lemma extract_memcpy_builtin_arg_correct:
  forall ba r i rs m b ofs,
  evalopt_builtin_arg ge (fun r: dreg => rs r) (rs#SP) m (map_builtin_arg dreg_of ba) = Some (Vptr b i) ->
  extract_memcpy_builtin_arg ba = OK (r, ofs) ->
  Val.add (rs#r) (Vint ofs) = Vptr b i.
Proof.
  intros.
  destruct ba; try destruct ba1, ba2; simpl in *; try congruence;
  monadInv H0.
  - apply ireg_of_eq' in EQ. rewrite EQ in H. symmetry in H. inv H.
    simpl. unfold Ptrofs.of_int. rewrite Int.unsigned_zero, Ptrofs.add_zero.
    auto.
  - revert H. unfold Val.offset_ptr. autodestruct. simpl.
    rewrite Ptrofs.of_int_to_int; auto. intros. inv H. auto.
  - apply ireg_of_eq' in EQ. rewrite EQ in H. inv H. auto.
Qed.

Lemma extract_memcpy_builtin_arg_data:
  forall ba x ofs,
  extract_memcpy_builtin_arg ba = OK (x, ofs) ->
  data_preg x = true.
Proof.
  intros. destruct ba; try destruct ba1, ba2; simpl in *; try monadInv H;
  try congruence; destruct x0; inv EQ; auto.
Qed.

Lemma indexed_memcpy_access_correct:
  forall (mk_instr: ireg -> ireg -> int -> int -> basic)
         (mk_immed: int -> int) (ras rad: ireg) ofss ofsd k (rs: regset) m m' l,
  data_preg ras = true -> data_preg rad = true ->
  (forall (r1 r2: ireg) (rs1: regset) n1 n2 k,
    data_preg r1 = true -> data_preg r2 = true ->
    r1 = ras \/ r1 = IR2 \/ r1 = IR3 -> r2 = rad \/ r2 = IR2 \/ r2 = IR3 ->
    Val.add rs1#r1 (Vint n1) = Val.add rs#ras (Vint ofss) ->
    Val.add rs1#r2 (Vint n2) = Val.add rs#rad (Vint ofsd) ->
    (forall r: preg,
      data_preg r = true -> preg_notin r (R2 :: R3 :: l) -> rs1 r = rs r) ->
    exists rs',
      exec_straight ge (mk_instr r1 r2 n1 n2 :: k) rs1 m k rs' m'
    /\
      (forall r: preg,
        data_preg r = true -> preg_notin r (R2 :: R3 :: l) -> rs r = rs' r)) ->
  exists rs',
    exec_straight ge
      (indexed_memcpy_access mk_instr mk_immed ras rad ofss ofsd k)
      rs m k rs' m'
  /\
    (forall r: preg,
      data_preg r = true -> preg_notin r (R2 :: R3 :: l) -> rs r = rs' r).
Proof.
  intros until l. intros HDS HDD SEM.
  unfold indexed_memcpy_access;
  destruct (Int.eq ofss (mk_immed ofss)) eqn:HIMM1,
           (Int.eq ofsd (mk_immed ofsd)) eqn:HIMM2,
           (PregEq.eq ras IR3), (PregEq.eq rad IR3),
           (PregEq.eq ras IR2), (PregEq.eq rad IR2);
  try (apply Int.same_if_eq in HIMM1; rewrite <- HIMM1);
  try (apply Int.same_if_eq in HIMM2; rewrite <- HIMM2);
  simpl; try congruence; auto.
  1-3,8:
    destruct (addimm_correct IR2 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr ras IR2 ofss (mk_immed ofsd) ::bi k) rs m)
    as (rs1 & A & B & C);
    specialize SEM with ras IR2 rs1 ofss (mk_immed ofsd) k.
  10,13,14,16,18:
    destruct (addimm_correct IR2 ras (Int.sub ofss (mk_immed ofss))
             (mk_instr IR2 rad (mk_immed ofss) ofsd ::bi k) rs m)
    as (rs1 & A & B & C);
    specialize SEM with IR2 rad rs1 (mk_immed ofss) ofsd k.
  5-9:
    destruct (addimm_correct IR3 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr ras IR3 ofss (mk_immed ofsd) ::bi k) rs m)
    as (rs1 & A & B & C);
    specialize SEM with ras IR3 rs1 ofss (mk_immed ofsd) k.
  15-18:
    destruct (addimm_correct IR3 ras (Int.sub ofss (mk_immed ofss))
             (mk_instr IR3 rad (mk_immed ofss) ofsd ::bi k) rs m)
    as (rs1 & A & B & C);
    specialize SEM with IR3 rad rs1 (mk_immed ofss) ofsd k.
  1-18:
    destruct SEM as (rs2 & D & E); try congruence; simpl; auto;
    try (rewrite C; auto; try congruence; fail);
    try rewrite B, Val.add_assoc; f_equal; simpl;
    try rewrite Int.sub_add_opp, Int.add_assoc,
                (Int.add_commut (Int.neg _)),
                Int.add_neg_zero, Int.add_zero; auto;
    try (destruct l; intros ? ?; (intros (? & ? & ?) || intros (? & ?));
         apply C; try apply data_if_preg; auto);
    exists rs2; split; auto; eapply exec_straight_trans; eauto.
  1:
    destruct (addimm_correct IR2 rad (Int.sub ofsd (mk_immed ofsd))
             (addimm IR3 ras (Int.sub ofss (mk_immed ofss))
             (mk_instr IR3 IR2 (mk_immed ofss) (mk_immed ofsd) ::bi k)) rs m)
    as (rs1 & A & B & C);
    destruct (addimm_correct IR3 ras (Int.sub ofss (mk_immed ofss))
             (mk_instr IR3 IR2 (mk_immed ofss) (mk_immed ofsd) ::bi k) rs1 m)
    as (rs2 & D & E & F);
    specialize SEM with IR3 IR2 rs2 (mk_immed ofss) (mk_immed ofsd) k.
  2,3,6,8:
    destruct (addimm_correct IR3 ras (Int.sub ofss (mk_immed ofss))
             (addimm IR2 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr IR3 IR2 (mk_immed ofss) (mk_immed ofsd) ::bi k)) rs m)
    as (rs1 & A & B & C);
    destruct (addimm_correct IR2 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr IR3 IR2 (mk_immed ofss) (mk_immed ofsd) ::bi k) rs1 m)
    as (rs2 & D & E & F);
    specialize SEM with IR3 IR2 rs2 (mk_immed ofss) (mk_immed ofsd) k.
  6-9:
    destruct (addimm_correct IR2 ras (Int.sub ofss (mk_immed ofss))
             (addimm IR3 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr IR2 IR3 (mk_immed ofss) (mk_immed ofsd) ::bi k)) rs m)
    as (rs1 & A & B & C);
    destruct (addimm_correct IR3 rad (Int.sub ofsd (mk_immed ofsd))
             (mk_instr IR2 IR3 (mk_immed ofss) (mk_immed ofsd) ::bi k) rs1 m)
    as (rs2 & D & E & F);
    specialize SEM with IR2 IR3 rs2 (mk_immed ofss) (mk_immed ofsd) k.
  all:
    destruct SEM as (rs3 & G & H); try congruence; simpl;
    try (rewrite F; simpl; try congruence; rewrite B, Val.add_assoc; f_equal);
    try (rewrite E, Val.add_assoc; f_equal; try (rewrite C; try congruence));
    simpl;
    try rewrite Int.sub_add_opp, Int.add_assoc, (Int.add_commut (Int.neg _)),
                Int.add_neg_zero, Int.add_zero; auto;
    try (destruct l; intros ? ?; (intros (? & ? & ?) || intros (? & ?));
         rewrite F; try apply data_if_preg; auto; apply C; try apply data_if_preg; auto);
    exists rs3; split; auto; do 2 (eapply exec_straight_trans; eauto).
Qed.

Lemma exec_memcpy_aux_general:
  forall (rs rs1: regset) (r1 r2 r1' r2': ireg) i1 i2 i1' i2' sz m m' va1 va2 vargs b1 b2 l
  (HVARGS: va2 :: va1 :: nil = vargs)
  (VA1: evalopt_builtin_arg ge (fun r : dreg => rs r) (rs IR13) m (map_builtin_arg dreg_of b1) = Some va1)
  (VA2: evalopt_builtin_arg ge (fun r : dreg => rs r) (rs IR13) m (map_builtin_arg dreg_of b2) = Some va2)
  (HRS: extract_memcpy_builtin_arg b1 = OK (r1, i1))
  (HRD: extract_memcpy_builtin_arg b2 = OK (r2, i2))
  (VD1: Val.add (rs1 r1') (Vint i1') = Val.add (rs r1) (Vint i1))
  (VD2: Val.add (rs1 r2') (Vint i2') = Val.add (rs r2) (Vint i2))
  (HMEM: memcpy_run (atomic sz) vargs m = Some m')
  (HL: forall r: preg, In r (map DR l) -> (DR r2) <> r),
  exec_memcpy_aux l r1' r2' (Ofs i1') (Ofs i2') (Zpos sz) rs1 m =
  Next (undef_regs (map DR l) rs1) m'.
Proof.
  Local Opaque DecidableClass.decide.
  intros. inv HVARGS. revert HMEM.
  unfold memcpy_run, memcpy, memmove. simpl. do 4 autodestruct.
  intros HLOAD OK ? ? HSTORE. subst.
  unfold exec_memcpy_aux, mcpy_rs_use_src, mcpy_rs,
         mcpy_rs_use_addr, mcpy_rs_ret_addr.
  eapply extract_memcpy_builtin_arg_correct in VA1; eauto.
  eapply extract_memcpy_builtin_arg_correct in VA2; eauto.
  rewrite VA1 in VD1. rewrite VA2 in VD2. rewrite VD1, VD2.
  simpl. rewrite !Pregmap.gss, HLOAD, HSTORE. auto.
Qed.

Lemma transl_memcpy_correct:
  forall sz sz' args vargs vargs' m k c (rs: regset) m',
  Val.lessdef_list vargs vargs' ->
  Z_to_memcpy_typ (Zpos sz) = Some sz' ->
  transl_memcpy sz' args k = OK c ->
  evalopt_builtin_args ge (fun r: dreg => rs r) (rs SP) m (map (map_builtin_arg dreg_of) args) = Some vargs' ->
  memcpy_run (atomic sz) vargs' m = Some m' ->
  exists rs',
    exec_straight ge c rs m k rs' m'
    /\ forall r, data_preg r = true -> preg_notin r (destroyed_by_memcpy sz') -> rs#r = rs'#r.
Proof.
  assert (forall x r, proj_sumbool (preg_eq x r) = true -> x = r) as HPREGEQ.
  { intros. destruct (preg_eq x r); auto. simpl in *. congruence. }
  intros. apply memcpy_typ_Z in H0.
  destruct args as [|a1[|a2[]]]; simpl in H1; try congruence.
  monadInv H1.
  unfold select_memcpy_inst in *.
  assert (Z.to_pos (memcpy_typ_to_Z sz') = Z.to_pos (Z.pos sz)).
  { destruct sz'; rewrite H0; auto. }
  simpl in H2. revert H2. do 2 autodestruct. intros.
  destruct sz'; inv H0.
  1-3:
    apply indexed_memcpy_access_correct; eauto;
    try eapply extract_memcpy_builtin_arg_data; eauto;
    intros; eexists; split;
    try (apply exec_straight_one; simpl;
      destruct (PregEq.eq r2 IR14) as [HEQ1|HEQ1]; simpl;
      try (apply data_preg_not_R14 in HEQ1; intuition);
      inversion H2; eapply exec_memcpy_aux_general; eauto;
      intros; inv H10;
      exploit extract_memcpy_builtin_arg_data;
      try apply data_preg_not_R14; eauto);
    intros; simpl; rewrite Pregmap.gso, H9;
    try apply data_if_preg; try apply data_preg_not_R14; auto.
  repeat autodestruct; intros.
  (* sz = 8 /\ fpu = true *)
  - unfold destroyed_by_memcpy. rewrite EQ3.
    apply indexed_memcpy_access_correct; eauto.
    1,2: eapply extract_memcpy_builtin_arg_data; eauto.
    intros. eexists. split.
    + apply exec_straight_one. simpl.
      inversion H2. eapply exec_memcpy_aux_general; eauto.
      intros. inv H10. congruence. inv H12.
    + intros. revert H11. simpl. intros (? & ? & ?).
      rewrite Pregmap.gso, H9; simpl; auto.
 (* sz = 8 /\ fpu = false /\ thumb = true *)
  - unfold destroyed_by_memcpy. rewrite EQ5, EQ4.
    apply indexed_memcpy_access_correct; eauto.
    1,2: eapply extract_memcpy_builtin_arg_data; eauto.
    clear EQ3. inv e.
    intros. eexists. split.
    + apply exec_straight_one. simpl.
      rewrite EQ4, orb_true_l. apply data_preg_not_R14 in H4.
      destruct (PregEq.eq r2 IR10), (PregEq.eq r2 IR14);
      try congruence; simpl. inv e. destruct H6 as [|[]]; congruence.
      inversion H2. eapply exec_memcpy_aux_general; eauto.
      intros. inv H10. congruence. inv H12. congruence. inv H10.
    + intros. revert H11. simpl. intros (? & ? & ? & ?).
      rewrite !Pregmap.gso, H9; auto.
      simpl. auto.
      apply data_preg_not_R14. auto.
  (* sz = 8 /\ fpu = false /\ thumb = true (2) *)
  - unfold destroyed_by_memcpy. rewrite EQ5, EQ4.
    apply indexed_memcpy_access_correct; eauto.
    1,2: eapply extract_memcpy_builtin_arg_data; eauto.
    intros. eexists. split.
    + apply exec_straight_one. simpl.
      rewrite EQ4, orb_true_l. apply data_preg_not_R14 in H4.
      destruct (PregEq.eq r2 IR11), (PregEq.eq r2 IR14);
      try congruence; simpl. inv e. destruct H6 as [|[]]; congruence.
      inversion H2. eapply exec_memcpy_aux_general; eauto.
      intros. inv H10. congruence. inv H12.
      eapply extract_memcpy_builtin_arg_data in EQ1; eauto.
      apply data_preg_not_R14. auto.
      inv H10.
    + intros. revert H11. simpl. intros (? & ? & ? & ?).
      rewrite !Pregmap.gso, H9; simpl; auto.
      apply data_preg_not_R14. auto.
  (* sz = 8 /\ fpu = false /\ thumb = false (1) *)
  - unfold destroyed_by_memcpy. rewrite EQ5, EQ4.
    apply indexed_memcpy_access_correct; eauto.
    1,2: eapply extract_memcpy_builtin_arg_data; eauto.
    intros. eexists. split.
    + apply exec_straight_one. simpl.
      unfold ls_double_valid_regs, ls_double_next_reg.
      destruct (PregEq.eq IR11 IR11); try congruence.
      assert (x1 <> IR10 /\ x1 <> IR11) as [HR1 HR2].
      { apply orb_prop in EQ3. destruct EQ3; apply HPREGEQ in H10;
        inv H10; intuition congruence. }
      rewrite EQ4. simpl. clear e.
      destruct (PregEq.eq r2 IR10), (PregEq.eq r2 IR11);
      try congruence; simpl.
      1,2: inv e; destruct H6 as [|[]]; congruence.
      inversion H2. eapply exec_memcpy_aux_general; eauto.
      intros. inv H10. congruence. inv H12. congruence. inv H10.
    + intros. revert H11. simpl. intros (? & ? & ? & ? & ? & ?).
      rewrite !Pregmap.gso, H9; auto.
      simpl. repeat split; auto.
  (* sz = 8 /\ fpu = false /\ thumb = false (2) *)
  - unfold destroyed_by_memcpy. rewrite EQ5, EQ4.
    apply indexed_memcpy_access_correct; eauto.
    1,2: eapply extract_memcpy_builtin_arg_data; eauto.
    intros. eexists. split.
    + apply exec_straight_one. simpl.
      unfold ls_double_valid_regs, ls_double_next_reg.
      destruct (PregEq.eq IR9 IR9); try congruence.
      rewrite EQ4. simpl. clear e.
      destruct (PregEq.eq x1 IR8). inv e. simpl in *. congruence.
      destruct (PregEq.eq x1 IR9). inv e. simpl in *. congruence.
      destruct (PregEq.eq r2 IR8), (PregEq.eq r2 IR9);
      try congruence; simpl.
      1,2: inv e; destruct H6 as [|[]]; congruence.
      inversion H2. eapply exec_memcpy_aux_general; eauto.
      intros. inv H10. congruence. inv H12. congruence. inv H10.
    + intros. revert H11. simpl. intros (? & ? & ? & ? & ? & ?).
      rewrite !Pregmap.gso, H9; auto.
      simpl. repeat split; auto.
Qed.

Lemma make_epilogue_correct:
  forall tge f m stk soff cs m' ms rs tm,
  Mach.load_stack m (Vptr stk soff) Tptr (fn_link_ofs f) = Some (parent_sp cs) ->
  Mach.load_stack m (Vptr stk soff) Tptr (fn_retaddr_ofs f) =
    Some (PAC.pointer_auth_encode (fn_retaddr_pac f) (parent_ra cs) (parent_sp cs)) ->
  Mem.free m stk 0 (fn_stacksize f) = Some m' ->
  agree ms (Vptr stk soff) rs ->
  Mem.extends m tm ->
  match_stack tge cs ->
  exists rs' tm',
       exec_straight ge (make_epilogue f) rs tm nil rs' tm'
    /\ agree ms (parent_sp cs) rs'
    /\ Mem.extends m' tm'
    /\ rs'#SP = parent_sp cs
    /\ rs'#RA = parent_ra cs
    /\ (forall r, if_preg r = true -> r <> SP -> r <> RA -> rs'#r = rs#r).
Proof.
  intros until tm. intros LP LRA FREE AG MEXT MCS.
  unfold make_epilogue.
  exploit Mem.loadv_extends. eauto. eexact LP. auto.
  unfold chunk_of_type. rewrite (sp_val _ _ _ AG). intros [parent' [LP' LDP']].
  simpl in LP'.
  exploit Mem.loadv_extends. eauto. eexact LRA. auto.
  unfold chunk_of_type. rewrite (sp_val _ _ _ AG). intros [ra' [LRA' LDRA']].
  simpl in LRA'.
  exploit lessdef_parent_sp; eauto. intros EQ; subst parent'; clear LDP'.
  exploit lessdef_parent_ra; eauto. intros EQ; subst ra'; clear LDRA'.
  exploit Mem.free_parallel_extends; eauto. intros (tm' & FREE' & MEXT').
  exploit loadind_int_correct. exact LRA'. intros [rs1 [A1 [B1 C1]]].
  econstructor. econstructor. split.
  eapply exec_straight_trans. eexact A1.
  apply exec_straight_one. simpl. rewrite (C1 SP) by auto with asmgen. rewrite LP'.
  rewrite <- (sp_val _ _ _ AG). rewrite FREE'. eauto. split.
  apply agree_change_sp with (Vptr stk soff).
  apply agree_exten with rs; auto.
  intros; apply C1; auto with asmgen.
  eapply parent_sp_def; eauto.
  split. auto.
  split. Simpl.
  split. Simpl.
  intros. Simpl.
Qed.

End CONSTRUCTORS.
