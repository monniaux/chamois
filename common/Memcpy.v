(* *************************************************************)
(*                                                             *)
(*        The Chamois Compcert verified compiler               *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Semantic model of memcpy/memmove operations *)

Require Import Coqlib.
Require Intv.
Require Import Integers.
Require Import Values.
Require Import Memory.
Require Import Lia.
Require Import AST.
Require Import Decidableplus.
Require Import OptionMonad.

Local Open Scope list_scope.
Local Open Scope option_monad_scope.

(** * Raw version of memmove without alignment and overlap checks 

 [memmove] and [memcpy] below depends on two memory [rm] and [wm], 
 even if most of the time we have [rm = wm].

 Actually, [rm] and [wm] are distinct only for the semantics of symbolic values (in BTL).
 - [rm] contain the "read-after-write" dependencies on memory
 - [wm] contain the "write-after-write" dependencies on memory

*)

Definition memmove (sz: positive) bdst odst bsrc osrc rm wm : option mem :=
   SOME bytes <- Mem.loadbytes rm bsrc osrc (Zpos sz) IN
   Mem.storebytes wm bdst odst bytes.

Lemma memmove_perm_preserv sz bdst odst bsrc osrc rm m1 m2
  (MEMCPY: memmove sz bdst odst bsrc osrc rm m1 = Some m2)
  b ofs k p:
  Mem.perm m1 b ofs k p <-> Mem.perm m2 b ofs k p.
Proof.
  revert MEMCPY; unfold memmove. simplify_option.
  intros _ STORE; split.
  - eapply Mem.perm_storebytes_1; eauto.
  - eapply Mem.perm_storebytes_2; eauto.
Qed.

Lemma memmove_range_perm_preserv sz bdst odst bsrc osrc rm m1 m2
  (MEMCPY: memmove sz bdst odst bsrc osrc rm m1 = Some m2)
  b hi lo k p:
  Mem.range_perm m1 b hi lo k p <-> Mem.range_perm m2 b hi lo k p.
Proof.
  intros; unfold Mem.range_perm at 1. setoid_rewrite memmove_perm_preserv; eauto.
  reflexivity.
Qed.

Lemma memmove_range_perm sz bdst odst bsrc osrc rm m1 m2
  (MEMCPY: memmove sz bdst odst bsrc osrc rm m1 = Some m2):
     Mem.range_perm rm bsrc osrc (osrc + (Zpos sz)) Cur Readable
  /\ Mem.range_perm m1 bdst odst (odst + (Zpos sz)) Cur Writable.
Proof.
  revert MEMCPY; unfold memmove. simplify_option.
  split.
  - eapply Mem.loadbytes_range_perm; eauto.
  - intros ofs RANGE. exploit Mem.storebytes_range_perm; eauto.
    erewrite Mem.loadbytes_length, Z2Nat.id; eauto with zarith.
Qed.

Lemma range_perm_memmove sz bdst odst bsrc osrc rm m1
  (READ: Mem.range_perm rm bsrc osrc (osrc + Zpos sz) Cur Readable)
  (WRITE: Mem.range_perm m1 bdst odst (odst + Zpos sz) Cur Writable):
  exists m2, memmove sz bdst odst bsrc osrc rm m1 = Some m2.
Proof.
  unfold memmove.
  exploit Mem.range_perm_loadbytes; eauto.
  intros (bytes & LOAD); rewrite LOAD.
  destruct (Mem.range_perm_storebytes m1 bdst odst bytes) as [m2 EQ2]; eauto.
  erewrite Mem.loadbytes_length, Z2Nat.id; eauto with zarith.
Qed.

Definition disjoint (b0: block) ofs0 sz0 b1 ofs1 sz1: Prop :=
  b0 <> b1 \/ ofs0 + sz0 <= ofs1 \/ ofs1 + sz1 <= ofs0.

Lemma disjoint_Intv b0 o0 sz0 b1 o1 sz1:
  disjoint b0 o0 sz0 b1 o1 sz1 ->
  sz0 >= 0 ->
  sz1 >= 0 ->
  b0 <> b1 \/ Intv.disjoint (o0, o0 + sz0) (o1, o1 + sz1).
Proof.
  unfold disjoint. intros DISJ H0 H1.
  case DISJ. { left; auto. }
  right; intros i; unfold Intv.In; cbn. lia.
Qed.

Lemma disjoint_sym b0 o0 sz0 b1 o1 sz1:
  disjoint b0 o0 sz0 b1 o1 sz1 -> disjoint b1 o1 sz1 b0 o0 sz0.
Proof.
  unfold disjoint. lia.
Qed.

Lemma memmove_storebytes_diamond sz bdst odst bsrc osrc b o bytes rm wm m0 m1
  (MOVE: memmove sz bdst odst bsrc osrc rm wm = Some m0)
  (STORE: Mem.storebytes wm b o bytes = Some m1):
  let len := Z.of_nat (Datatypes.length bytes) in
  disjoint bdst odst (Zpos sz) b o len ->
  exists m2, Mem.storebytes m0 b o bytes = Some m2 /\ memmove sz bdst odst bsrc osrc rm m1 = Some m2.
Proof.
  cbn; intros DD.
  revert MOVE; unfold memmove. autodestruct.
  intros LB SB.
  destruct (Mem.range_perm_storebytes m1 bdst odst l) as (m2 & SB1).
  {
    unfold Mem.range_perm. intros; eapply Mem.perm_storebytes_1; eauto.
    eapply Mem.storebytes_range_perm; eauto.
  }
  exploit Mem.storebytes_storebytes_disjoint. eapply STORE. eapply SB1.
  { eapply disjoint_Intv; eauto with zarith.
    erewrite Mem.loadbytes_length, Z2Nat.id; eauto with zarith. }
  intros (m3 & SB0 & SB3).
  try_simplify_someHyps.
Qed.

Lemma memmove_store_diamond sz bdst odst bsrc osrc chk b o v rm wm m0 m1
  (MOVE: memmove sz bdst odst bsrc osrc rm wm = Some m0)
  (STORE: Mem.store chk wm b o v = Some m1):
  let len := size_chunk chk in
  disjoint bdst odst (Zpos sz) b o len ->
  exists m3, Mem.store chk m0 b o v = Some m3 /\ memmove sz bdst odst bsrc osrc rm m1 = Some m3.
Proof.
  cbn; intros.
  exploit Mem.store_storebytes; eauto.
  intros SB.
  exploit memmove_storebytes_diamond; eauto.
  { rewrite encode_val_length, <- size_chunk_conv; auto. }
  intros (m3 & SB0 & MOVE1).
  exploit Mem.storebytes_store; eauto.
  exploit Mem.store_valid_access_3; eauto.
  unfold Mem.valid_access. tauto.
Qed.

Lemma memmove_diamond sz0 bdst0 odst0 bsrc0 osrc0 rm0 wm wm0 sz1 bdst1 odst1 bsrc1 osrc1 rm1 wm1
  (MOVE0: memmove sz0 bdst0 odst0 bsrc0 osrc0 rm0 wm = Some wm0)
  (MOVE1: memmove sz1 bdst1 odst1 bsrc1 osrc1 rm1 wm = Some wm1):
  disjoint bdst0 odst0 (Zpos sz0) bdst1 odst1 (Zpos sz1) ->
  exists wm2, memmove sz1 bdst1 odst1 bsrc1 osrc1 rm1 wm0 = Some wm2 /\ memmove sz0 bdst0 odst0 bsrc0 osrc0 rm0 wm1 = Some wm2.
Proof.
  cbn; intros.
  revert MOVE1; unfold memmove at 1 2. autodestruct.
  intros LB SB.
  exploit memmove_storebytes_diamond; eauto.
  erewrite Mem.loadbytes_length, Z2Nat.id; eauto with zarith.
Qed.

(** memmove lemma with a single memory *)

Lemma memmove_extends sz bdst odst bsrc osrc m1 m2 m1'
  (MOVE: memmove sz bdst odst bsrc osrc m1 m1 = Some m2)
  (MEMEXT: Mem.extends m1 m1'):
  exists (m2' : mem),
    memmove sz bdst odst bsrc osrc m1' m1' = Some m2' /\
    Mem.extends m2 m2'.
Proof.
  revert MOVE; unfold memmove. autodestruct.
  intros; feapply Mem.loadbytes_extends.
  feapply Mem.storebytes_within_extends.
  try_simplify_someHyps.
Qed.

Lemma memmove_max_size sz bdst odst bsrc osrc m1 m2:
  memmove sz bdst odst bsrc osrc m1 m1 = Some m2 ->
  Zpos sz <= Ptrofs.max_unsigned - Z.max osrc odst.
Proof.
  intros; exploit memmove_range_perm; eauto.
  intros (PERM1 & PERM2).
  lapply (PERM1 (osrc + Zpos sz - 1)); try lia.
  lapply (PERM2 (odst + Zpos sz - 1)); try lia.
  unfold Mem.perm, Mem.perm_order'.
  do 2 autodestruct.
  intros BND1 BND2.
  lapply (Mem.only_representable_ofs m1 bsrc (osrc + Zpos sz - 1) Cur). 2: { intro X; simplify_option. }
  lapply (Mem.only_representable_ofs m1 bdst (odst + Zpos sz - 1) Cur). 2: { intro X; simplify_option. }
  try lia.
Qed.

Lemma memmove_skip sz b o m1 m2:
  memmove sz b o b o m1 m1 = Some m2 -> m2 = m1.
Proof.
  unfold memmove; autodestruct.
  Local Transparent Mem.loadbytes Mem.storebytes.
  unfold Mem.storebytes. autodestruct. intros _.
  intros LOAD. exploit Mem.loadbytes_length; eauto.
  intros SIZE. revert LOAD.
  unfold Mem.loadbytes. rewrite pred_dec_true.
  2: { intros ofs RANGE; eapply Mem.perm_implies.
       - eapply r.
         rewrite SIZE, Z2Nat.id by lia. eauto.
       - econstructor.
     }
  intros X; inv X.
  intros X; inv X.
  destruct m1; apply Mem.mem_same_proof_irr; cbn in *; auto.
  rewrite Mem.setN_getN_same, Maps.PXMap.set_get_id. auto.
Qed.

(* NB: cannot reorder the small move because, precisely, we may have overlap here.
   we thus need an adhoc proof.
*)
Lemma memmove_split_forward_aux (sz1 sz2: positive) bdst odst bsrc osrc m
 (OK: bsrc <> bdst \/ odst < osrc \/ osrc + Zpos (sz1 + sz2) <= odst):
   memmove (sz1 + sz2) bdst odst bsrc osrc m m =
     SOME m1 <- memmove sz1 bdst odst bsrc osrc m m IN
     memmove sz2 bdst (odst+Zpos sz1) bsrc (osrc+Zpos sz1) m1 m1.
Proof.
  unfold memmove.
  assert (DISJ: bsrc <> bdst \/ Intv.disjoint (osrc + Zpos sz1, osrc + Zpos sz1 + Zpos sz2) (odst, odst + Zpos sz1)). {
    intuition idtac; right; intros i; unfold Intv.In; cbn; lia.
  }
  clear OK.
  autodestruct; replace (Zpos (sz1+sz2)) with (Zpos sz1 + Zpos sz2) by lia;
  intros BIGLD.
  + exploit Mem.loadbytes_split; eauto with zarith.
    intros (bytes1 & bytes2 & LD1 & LD2 & EQ); subst.
    exploit Mem.loadbytes_length. eapply LD1.
    rewrite LD1. intros L1.
    destruct (Mem.storebytes _ _ _) eqn: BIGST.
    * exploit Mem.storebytes_split; eauto.
      rewrite L1, Z2Nat.id by lia.
      intros (m1 & ST1 & ST2).
      rewrite ST1.
      erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
      2: { rewrite L1, Z2Nat.id by lia; apply DISJ. }
      rewrite LD2; auto.
    * destruct (Mem.storebytes m bdst odst bytes1) eqn: ST1; auto.
      erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
      2: { rewrite L1, Z2Nat.id by lia; apply DISJ. }
      rewrite LD2; auto.
      destruct (Mem.storebytes _ bdst (odst + Zpos sz1) bytes2) eqn: ST2; auto.
      exploit Mem.storebytes_concat.
      - eapply ST1.
      - rewrite L1, Z2Nat.id by lia. eapply ST2.
      - simplify_option.
  + autodestruct; intros LD1.
    exploit Mem.loadbytes_length. eapply LD1.
    intros L1; autodestruct; intros ST1.
    erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
    2: { rewrite L1, Z2Nat.id by lia; apply DISJ. }
    autodestruct; intros LD2.
    exploit Mem.loadbytes_concat.
    { eapply LD1. }
    1-3: eauto with zarith.
    simplify_option.
Qed.

Lemma memmove_split_forward sz1 sz2 bdst odst bsrc osrc m
 (OK: bsrc <> bdst \/ odst <= osrc \/ osrc + Zpos (sz1 + sz2) <= odst):
   memmove (sz1 + sz2) bdst odst bsrc osrc m m =
     SOME m1 <- memmove sz1 bdst odst bsrc osrc m m IN
      memmove sz2 bdst (odst+Zpos sz1) bsrc (osrc+Zpos sz1) m1 m1.
Proof.
  destruct OK as [OK|OK]. 1: { apply memmove_split_forward_aux; auto. }
  destruct (Z.eq_dec osrc odst).
  + subst. destruct (Pos.eq_dec bsrc bdst).
    * (* A TEDIOUS CASE for proving SKIP ! *)
      subst. intros.
      destruct (memmove (sz1+sz2) _ _ _ _) eqn: BIG.
      -- feapply memmove_skip.
         intros; subst. 
         exploit memmove_range_perm; eauto.
         intros (READ & WRITE).
         exploit range_perm_memmove.
         3: { intros (? & C1). rewrite C1.
              feapply memmove_skip.
              intros; subst.
              exploit range_perm_memmove.
              3: { intros (? & C2). rewrite C2.
                   feapply memmove_skip.
                   congruence.
              }
              ++ intros ? ?; apply READ; try lia.
              ++ intros ? ?; apply WRITE; try lia.
           }
        ++ intros ? ?; apply READ; try lia.
        ++ intros ? ?; apply WRITE; try lia.
     -- destruct (memmove sz1 _ _ _ _) eqn: C1; auto.
        exploit memmove_range_perm; eauto.
        intros (READ1 & WRITE1).
        feapply memmove_skip. intros; subst.
        destruct (memmove sz2 _ _ _ _) eqn: C2; auto.
        exploit memmove_range_perm; eauto.
        intros (READ2 & WRITE2).
        exploit memmove_range_perm; eauto.
        exploit range_perm_memmove.
        3: { intros (? & C). rewrite C in BIG. congruence. }
        ++ intros ofs ?. destruct (ofs <? odst + Zpos sz1) eqn: CASE.
           ** apply READ1; try lia.
           ** apply READ2; try lia.
        ++ intros ofs ?; destruct (ofs <? odst + Zpos sz1) eqn: CASE.
           ** apply WRITE1; try lia.
           ** apply WRITE2; try lia.
    * intros; apply memmove_split_forward_aux; auto.
  + intros; apply memmove_split_forward_aux; auto.
    lia.
Qed.

Lemma memmove_split_backward_aux (sz1 sz2: positive) bdst odst bsrc osrc m
 (OK: bsrc <> bdst \/ osrc < odst \/ odst + Zpos (sz1 + sz2) <= osrc):
   memmove (sz1 + sz2) bdst odst bsrc osrc m m =
     SOME m1 <- memmove sz2 bdst (odst+Zpos sz1) bsrc (osrc+Zpos sz1) m m IN
     memmove sz1 bdst odst bsrc osrc m1 m1.
Proof.
  unfold memmove.
  assert (DISJ1: Intv.disjoint (odst + Z.pos sz1, odst + Z.pos sz1 + Z.pos sz2) (odst, odst + Z.pos sz1)). {
    intros i; unfold Intv.In; cbn; lia.
  }
  assert (DISJ2: bsrc <> bdst \/ Intv.disjoint (osrc, osrc + Z.pos sz1) (odst + Z.pos sz1, odst + Z.pos sz1 + Z.pos sz2)). {
    destruct OK. left; auto. right.
    intros i. unfold Intv.In; cbn. lia.
  }
  clear OK.
  autodestruct; replace (Zpos (sz1+sz2)) with (Zpos sz1 + Zpos sz2) by lia; intros BIGLD.
  + exploit Mem.loadbytes_split; eauto with zarith.
    intros (bytes1 & bytes2 & LD1 & LD2 & EQ); subst.
    exploit Mem.loadbytes_length. eapply LD1.
    exploit Mem.loadbytes_length. eapply LD2.
    rewrite LD2. intros L2 L1.
    destruct (Mem.storebytes _ _ _) eqn: BIGST.
    * exploit Mem.storebytes_split; eauto.
      rewrite L1, Z2Nat.id by lia.
      intros (m1 & ST1 & ST2).
      exploit Mem.storebytes_storebytes_disjoint.
      - eapply ST1.
      - eapply ST2.
      - rewrite L1, L2, !Z2Nat.id by lia. right. eapply DISJ1.
      - intros (m2 & ST1' & ST2'). rewrite ST1'.
        erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
        ++ erewrite LD1; eauto.
        ++ rewrite L2, Z2Nat.id by lia. apply DISJ2.
    * destruct (Mem.storebytes m bdst _ bytes2) eqn: ST1'; auto.
      erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
      2: { rewrite L2, Z2Nat.id by lia. apply DISJ2. }
      rewrite LD1; auto.
      destruct (Mem.storebytes _ bdst _ bytes1) eqn: ST2'; auto.
      exploit Mem.storebytes_storebytes_disjoint.
      - eapply ST1'.
      - eapply ST2'.
      - rewrite L1, L2, !Z2Nat.id by lia. right. eapply Intv.disjoint_sym, DISJ1.
      - intros (m2 & ST1 & ST2).
        exploit Mem.storebytes_concat.
        ++ eapply ST1.
        ++ rewrite L1, Z2Nat.id by lia. eapply ST2.
        ++ simplify_option.
  + autodestruct; intros LD1.
    exploit Mem.loadbytes_length. eapply LD1.
    intros L1; autodestruct; intros ST1.
    erewrite Mem.loadbytes_storebytes_disjoint; eauto with zarith.
    2: { rewrite L1, Z2Nat.id by lia. apply DISJ2. }
    autodestruct; intros LD2.
    exploit Mem.loadbytes_concat.
    2: apply LD1.
    1-3: eauto with zarith.
    simplify_option.
Qed.

Lemma memmove_split_backward sz1 sz2 bdst odst bsrc osrc m
 (OK: bsrc <> bdst \/ osrc <= odst \/ odst + Zpos (sz1 + sz2) <= osrc):
   memmove (sz1 + sz2) bdst odst bsrc osrc m m =
     SOME m1 <- memmove sz2 bdst (odst+Zpos sz1) bsrc (osrc+Zpos sz1) m m IN
     memmove sz1 bdst odst bsrc osrc m1 m1.
Proof.
  destruct OK as [OK|OK]. 1: { apply memmove_split_backward_aux; auto. }
  destruct (Z.eq_dec osrc odst).
  + subst. destruct (Pos.eq_dec bsrc bdst).
    * (* A TEDIOUS CASE for proving SKIP ! *)
      subst. intros.
      destruct (memmove (sz1+sz2) _ _ _ _) eqn: BIG.
      -- feapply memmove_skip.
         intros; subst. 
         exploit memmove_range_perm; eauto.
         intros (READ & WRITE).
         exploit range_perm_memmove.
         3: { intros (? & C1). rewrite C1.
              feapply memmove_skip.
              intros; subst.
              exploit range_perm_memmove.
              3: { intros (? & C2). rewrite C2.
                   feapply memmove_skip.
                   congruence.
              }
              ++ intros ? ?; apply READ; try lia.
              ++ intros ? ?; apply WRITE; try lia.
           }
        ++ intros ? ?; apply READ; try lia.
        ++ intros ? ?; apply WRITE; try lia.
     -- destruct (memmove sz2 _ _ _ _) eqn: C1; auto.
        exploit memmove_range_perm; eauto.
        intros (READ1 & WRITE1).
        feapply memmove_skip. intros; subst.
        destruct (memmove sz1 _ _ _ _) eqn: C2; auto.
        exploit memmove_range_perm; eauto.
        intros (READ2 & WRITE2).
        exploit memmove_range_perm; eauto.
        exploit range_perm_memmove.
        3: { intros (? & C). rewrite C in BIG. congruence. }
        ++ intros ofs ?. destruct (ofs <? odst + Zpos sz1) eqn: CASE.
           ** apply READ2; try lia.
           ** apply READ1; try lia.
        ++ intros ofs ?; destruct (ofs <? odst + Zpos sz1) eqn: CASE.
           ** apply WRITE2; try lia.
           ** apply WRITE1; try lia.
    * intros; apply memmove_split_backward_aux; auto.
  + intros; apply memmove_split_backward_aux; auto.
    lia.
Qed.

(** memcpy size and alignment checks *)

Definition is_align (al: Z) : Prop := al = 1 \/ al = 2 \/ al = 4 \/ al = 8.

Lemma is_align_le_divides:
  forall al1 al2, is_align al1 -> is_align al2 ->
      al1 <= al2 <-> (al1 | al2).
Proof.
  intros al1 al2 AL1 AL2; split.
  + unfold is_align in *; destruct AL1 as [ -> | [ -> | [ -> | -> ] ] ], AL2 as [ -> | [ -> | [ -> | -> ] ] ]; intros;
    solve [ lia 
          | apply Z.divide_refl
          | exists 2; reflexivity
          | exists 4; reflexivity
          | exists 8; reflexivity ].
  + intros; lapply (Z.divide_pos_le al1 al2); eauto.
    unfold is_align in AL2; lia.
Qed.

Lemma is_align_divides:
  forall al1 al2, is_align al2 -> 1 <= al1 -> (al1 | al2) -> is_align al1.
Proof.
  unfold is_align. intros al1 al2 AL H DIV.
  lapply (Z.divide_pos_le al1 al2). 2: lia. 
  intros A; lapply A; auto. clear A. intros A.
  exploit Zdivide_Zdiv_eq. 2: apply DIV. lia.
  clear DIV; intros DIV.
  destruct AL as [X|[X|[X|X]]]; subst; try lia.
  * assert (al1 <> 3) by (intro; subst; discriminate).
    lia.
  * assert (al1 <> 3) by (intro; subst; discriminate).
    assert (al1 <> 5) by (intro; subst; discriminate).
    assert (al1 <> 6) by (intro; subst; discriminate).
    assert (al1 <> 7) by (intro; subst; discriminate).
    lia.
Qed.

(** No strict overlap ( = nondestructive memcpy) *)
Definition noover (sz: positive) (bdst: block) (odst: Z) (bsrc: block) (osrc: Z) : Prop :=
  (bsrc <> bdst \/ osrc = odst \/ osrc + Zpos sz <= odst \/ odst + Zpos sz <= osrc).

Lemma Z_divide_bound_eq a b: (a | b) -> 0 < b <= a -> a = b.
Proof.
  intros; assert (X: a <= b). { apply Z.divide_pos_le; auto with zarith. }
  lia.
Qed.

Lemma Z_divide_le_reduce a b c x:
  0 < a <= x ->
  (x | a) ->
  (x | b) ->
  (x | c) ->
  b < c ->
  b + a <= c.
Proof.
  intros H Ha Hb Hc H0; exploit (@Z_divide_bound_eq x a); eauto.
  intros; subst. clear Ha.
  destruct Hb as (x & Hb).
  destruct Hc as (y & Hc). subst.
  replace (x * a + a) with ((x+1)*a). 2: lia.
  exploit Zmult_lt_reg_r; eauto. 1: lia.
  intros; apply Zmult_le_compat_r. 2: lia.
  lia.
Qed.

Lemma noover_trivial sz al bdst odst bsrc osrc:
   Zpos sz <= al ->
   (al | Zpos sz) ->
   (al | osrc) ->
   (al | odst) ->
   noover sz bdst odst bsrc osrc.
Proof.
  intros. unfold noover. right. destruct (Z.compare osrc odst) eqn: CMP.
  - left; apply Z.compare_eq; auto.
  - right; left. eapply Z_divide_le_reduce; eauto. lia.
  - right; right. eapply Z_divide_le_reduce; eauto. lia.
    apply Z.compare_gt_iff. auto.
Qed.

Lemma noover_full sz al bdst odst bsrc osrc:
   (Zpos sz > al -> noover sz bdst odst bsrc osrc) ->
   (al | Zpos sz) ->
   (al | osrc) ->
   (al | odst) ->
   (noover sz bdst odst bsrc osrc).
Proof.
  intros ? ? ? NOOVER. case (zle (Zpos sz) al); auto.
  intros; eapply noover_trivial; eauto.
Qed.

Global Hint Resolve noover_full: core.

(** Alignment and aliasing precondition of memcpy *)
Definition memcpy_args_ok (chk: cpychunk) (bdst: block) (odst: Z) (bsrc: block) (osrc: Z) : Prop :=
      is_align (cpy_al chk)
   /\ (cpy_al chk | Zpos (cpy_sz chk))
   /\ (cpy_al chk | osrc)
   /\ (cpy_al chk | odst)
   /\ (cpy_mode chk = None -> noover (cpy_sz chk) bdst odst bsrc osrc)
   /\ (forall b, cpy_mode chk = Some b -> bsrc = bdst /\ if b then odst < osrc else osrc < odst)
   .

(** NB: in the concrete semantics, we can find a valid chunk for any size (and any src/dst). *)
Program Definition find_valid_chk sz bdst odst bsrc osrc: { chk | cpy_sz chk = sz 
                                                                  /\ memcpy_args_ok chk bdst odst bsrc osrc } :=
  let mode :=
    if peq bdst bsrc then
      match Z.compare odst osrc with
      | Lt => Some true
      | Eq => None
      | Gt => Some false
      end
    else None
  in cpy mode sz 1.
Next Obligation.
  generalize Z.divide_1_l, Z.compare_eq.
  unfold memcpy_args_ok, noover; cbn.
  do 5 (constructor; cbn; auto).
  split.
  - simplify_option.
    right; left; symmetry; auto.
  - simplify_option;
    rewrite ?Zcompare_Gt_Lt_antisym, Z.compare_lt_iff in *; 
    intuition (congruence || auto).
Qed.

(** [memcpy] with two memories (see explanation above for [memmove]) 

NB: this [memcpy] may be "destructive" like a [memmove], but in a controlled way by the compiler !

*)
Definition memcpy chk bdst odst bsrc osrc rm wm: option mem :=
  ASSERT decide (memcpy_args_ok chk bdst odst bsrc osrc) IN
  memmove (cpy_sz chk) bdst odst bsrc osrc rm wm
  .

Lemma memcpy_Some_equiv chk bdst odst bsrc osrc rm m1 m2:
  memcpy chk bdst odst bsrc osrc rm m1 = Some m2 <-> (memcpy_args_ok chk bdst odst bsrc osrc /\ memmove (cpy_sz chk) bdst odst bsrc osrc rm m1 = Some m2).
Proof.
  unfold memcpy.
  set (P:=memcpy_args_ok chk _ _ _ _).
  split.
  - destruct (decide P) eqn: DEC; [ exploit (Decidable_sound P); eauto | try_simplify_someHyps ].
  - intros (OK & MOVE). rewrite (Decidable_complete P); auto.
Qed.

Lemma memcpy_Some_intros chk bdst odst bsrc osrc rm m1 m2:
  memmove (cpy_sz chk) bdst odst bsrc osrc rm m1 = Some m2 ->
  memcpy_args_ok chk bdst odst bsrc osrc ->
  memcpy chk bdst odst bsrc osrc rm m1 = Some m2.
Proof.
  rewrite memcpy_Some_equiv.
  tauto.
Qed.

Lemma memcpy_None_equiv chk bdst odst bsrc osrc rm m:
  memcpy chk bdst odst bsrc osrc rm m = None <-> (memcpy_args_ok chk bdst odst bsrc osrc -> memmove (cpy_sz chk) bdst odst bsrc osrc rm m = None).
Proof.
  unfold memcpy.
  set (P:=memcpy_args_ok chk _ _ _ _).
  split.
  - intros; rewrite (Decidable_complete P) in *; auto. 
  - destruct (decide P) eqn: DEC; [ exploit (Decidable_sound P); eauto | try_simplify_someHyps ].
Qed.

Lemma memcpy_ok_move chk bdst odst bsrc osrc rm m1:
  memcpy_args_ok chk bdst odst bsrc osrc ->
  memcpy chk bdst odst bsrc osrc rm m1 = memmove (cpy_sz chk) bdst odst bsrc osrc rm m1.
Proof.
  destruct memcpy eqn: MEMCPY.
  + rewrite memcpy_Some_equiv in MEMCPY. intuition congruence.
  + rewrite memcpy_None_equiv in MEMCPY. intuition congruence.
Qed.

Lemma perm_memcpy_iff [chk bdst odst bsrc osrc rm m1 m2]:
  memcpy chk bdst odst bsrc osrc rm m1 = Some m2 ->
  forall (b' : Values.block) (ofs' : Z) (k : perm_kind) (p : permission),
  Mem.perm m1 b' ofs' k p <-> Mem.perm m2 b' ofs' k p.
Proof.
  rewrite memcpy_Some_equiv. intros (OK & MOVE). intros; eapply memmove_perm_preserv; eauto.
Qed.

Lemma range_perm_memcpy_iff [chk bdst odst bsrc osrc rm m1 m2]:
  memcpy chk bdst odst bsrc osrc rm m1 = Some m2 ->
  forall (b' : Values.block) (lo hi: Z) (k : perm_kind) (p : permission),
  Mem.range_perm m1 b' lo hi k p <-> Mem.range_perm m2 b' lo hi k p.
Proof.
  intros; unfold Mem.range_perm. setoid_rewrite perm_memcpy_iff at 1; eauto.
  reflexivity.
Qed.

Lemma memcpy_store_diamond cchk bdst odst bsrc osrc chk b o v rm m m0 m1
  (MCPY: memcpy cchk bdst odst bsrc osrc rm m = Some m0)
  (STORE: Mem.store chk m b o v = Some m1):
  let len := size_chunk chk in
  disjoint bdst odst (Zpos (cpy_sz cchk)) b o len ->
  exists m3, Mem.store chk m0 b o v = Some m3 /\ memcpy cchk bdst odst bsrc osrc rm m1 = Some m3.
Proof.
  intros. rewrite memcpy_Some_equiv in MCPY.
  destruct MCPY as (OK & MOVE).
  rewrite memcpy_ok_move; auto.
  eapply memmove_store_diamond; eauto.
Qed.

Lemma memcpy_diamond chk0 bdst0 odst0 bsrc0 osrc0 rm0 wm wm0 chk1 bdst1 odst1 bsrc1 osrc1 rm1 wm1
  (MCPY0: memcpy chk0 bdst0 odst0 bsrc0 osrc0 rm0 wm = Some wm0)
  (MCPY1: memcpy chk1 bdst1 odst1 bsrc1 osrc1 rm1 wm = Some wm1):
  disjoint bdst0 odst0 (Zpos (cpy_sz chk0)) bdst1 odst1 (Zpos (cpy_sz chk1)) ->
  exists wm2, memcpy chk1 bdst1 odst1 bsrc1 osrc1 rm1 wm0 = Some wm2 /\ memcpy chk0 bdst0 odst0 bsrc0 osrc0 rm0 wm1 = Some wm2.
Proof.
  intros. rewrite !memcpy_Some_equiv in *.
  destruct MCPY0 as (OK0 & MOVE0).
  destruct MCPY1 as (OK1 & MOVE1).
  rewrite !memcpy_ok_move; auto.
  eapply memmove_diamond; eauto.
Qed.


Lemma memcpy_skip chk b o m1 m2:
  memcpy chk b o b o m1 m1 = Some m2 -> m2 = m1.
Proof.
  intros H; rewrite memcpy_Some_equiv in H.
  destruct H as (_ & H).
  eapply memmove_skip; eauto.
Qed.


Import ListNotations.

Definition memcpyv (chk: cpychunk) (args: list val) (rm wm: mem) : option mem :=
  match args with
  | [Vptr bdst odst;Vptr bsrc osrc] => memcpy chk bdst (Ptrofs.unsigned odst) bsrc (Ptrofs.unsigned osrc) rm wm
  | _ => None
  end.

Lemma memcpyv_perm_preserv chk vargs rm m1 m2
  (MEMCPY: memcpyv chk vargs rm m1 = Some m2)
  b ofs k p:
  Mem.perm m1 b ofs k p <-> Mem.perm m2 b ofs k p.
Proof.
  revert MEMCPY; unfold memcpyv; repeat autodestruct.
  intros; eapply perm_memcpy_iff; eauto.
Qed.

Definition memcpy_run (chk: cpychunk) (args: list val) (m: mem) : option mem :=
  match args with
  | [Vptr bdst odst;Vptr bsrc osrc] => memcpy chk bdst (Ptrofs.unsigned odst) bsrc (Ptrofs.unsigned osrc) m m
  | _ => None
  end.

Local Opaque Ptrofs.max_unsigned Decidable_witness.

Lemma memcpy_extends chk vargs m1 m2 m1' vargs'
  (MEMCPY: memcpy_run chk vargs m1 = Some m2)
  (MEMEXT: Mem.extends m1 m1')
  (ARGLESS: Val.lessdef_list vargs vargs'):
  exists (m2' : mem),
    memcpy_run chk vargs' m1' = Some m2' /\
    Mem.extends m2 m2'.
Proof.
  revert MEMCPY; unfold memcpy_run, memcpy; do 6 autodestruct.
  intros; subst.
  inv ARGLESS. inv H1. inv H3. inv H1. inv H4.
  rewrite EQ.
  feapply memmove_extends.
Qed.

Lemma memcpy_perm_preserv chk vargs m1 m2
  (MEMCPY: memcpy_run chk vargs m1 = Some m2)
  b ofs k p:
  Mem.perm m1 b ofs k p <-> Mem.perm m2 b ofs k p.
Proof.
  exploit memcpyv_perm_preserv; eauto.
Qed.

Lemma memcpy_perm_preserv_valid chk vargs m1 m2
  (MEMCPY: memcpy_run chk vargs m2 = None)
  (PERM_PRESERV: forall b ofs k p, Mem.perm m1 b ofs k p -> Mem.perm m2 b ofs k p):
  memcpy_run chk vargs m1 = None.
Proof.
  revert MEMCPY; unfold memcpy_run. repeat autodestruct. intros; subst.
  rewrite !memcpy_None_equiv in *. intros; lapply MEMCPY; auto.
  clear MEMCPY H. intros MEMCPY.
  destruct (memmove _ _ _ _ _ m1) eqn: C1; auto.
  exploit memmove_range_perm; eauto.
  intros (READ & WRITE).
  exploit range_perm_memmove.
  3: { intros (? & C). rewrite C in MEMCPY. congruence. }
  all: (intros ? ?; eauto).
Qed.

Lemma memcpy_perm_preserv_valid_equiv chk vargs m1 m2
  (PERM_PRESERV: forall b ofs k p, Mem.perm m1 b ofs k p <-> Mem.perm m2 b ofs k p):
  memcpy_run chk vargs m1 <> None <-> memcpy_run chk vargs m2 <> None.
Proof.
  destruct (memcpy_run chk vargs m1) eqn: H1.
  + destruct (memcpy_run chk vargs m2) eqn: H2; intuition try congruence.
    erewrite memcpy_perm_preserv_valid in H1; eauto.
    eapply PERM_PRESERV.
  + erewrite memcpy_perm_preserv_valid; eauto; intuition try congruence.
    eapply PERM_PRESERV; auto.
Qed.

Lemma Z_divide_add_lr n m p: (n | m + p) -> (n | m) -> (n | p).
Proof.
  intros.
  replace p with (m + p - m).
  - auto with zarith.
  - lia.
Qed.

Lemma Z_divide_add_ll n m p: (n | p + m) -> (n | m) ->  (n | p).
Proof.
  intros.
  replace p with (p + m - m).
  - auto with zarith.
  - lia.
Qed.

Local Hint Resolve Z_divide_add_lr Z_divide_add_ll: zarith.

Definition is_cpy_merge chk1 chk2 chk: Prop :=
     (cpy_sz chk = cpy_sz chk1 + cpy_sz chk2)%positive
  /\ (cpy_al chk | Zpos (cpy_sz chk1))
  /\ cpy_al chk = cpy_al chk1
  /\ cpy_al chk = cpy_al chk2
  /\ cpy_mode chk = cpy_mode chk1
  /\ cpy_mode chk = cpy_mode chk2
  .

Lemma memcpy_args_ok_split chk chk1 chk2 bdst odst bsrc osrc:
  is_cpy_merge chk1 chk2 chk ->
  memcpy_args_ok chk bdst odst bsrc osrc ->
  memcpy_args_ok chk1 bdst odst bsrc osrc /\
  memcpy_args_ok chk2 bdst (odst + Zpos (cpy_sz chk1)) bsrc (osrc + Zpos (cpy_sz chk1)).
Proof.
  unfold is_cpy_merge, memcpy_args_ok, noover. cbn.
  set (sz1 := cpy_sz chk1).
  set (sz2 := cpy_sz chk2).
  intros (-> & DIV & <- & <- & <- & <-) (? & ? & ? & ? & NOOV & MOV).
  replace (Z.pos (sz1 + sz2)) with (Zpos sz1 + Zpos sz2) in * by lia.
  repeat (split; cbn; intros; congruence || auto with zarith).
  + destruct NOOV; lia || auto.
  + eauto with zarith.
  + intros. destruct NOOV; lia || auto.
  + feapply MOV.
  + feapply MOV. destruct b; lia.
Qed.

Lemma size_offset_representable sz ofs:
   Zpos sz <= Ptrofs.max_unsigned - Ptrofs.unsigned ofs ->
   Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr (Zpos sz))) = Ptrofs.unsigned ofs + (Zpos sz).
Proof.
  generalize (Ptrofs.unsigned_range ofs). intros.
  unfold Ptrofs.add.
  rewrite (Ptrofs.unsigned_repr (Zpos sz)), Ptrofs.unsigned_repr; auto.
  all: lia.
Qed.

Lemma memcpy_split_forward chk chk1 chk2 args m m'
   (COMPAT: is_cpy_merge chk1 chk2 chk)
   (MODE: cpy_mode chk <> Some false)
   (MEMCPY: memcpy_run chk args m = Some m')
   : Some m' = SOME m1 <- memcpy_run chk1 args m IN
               memcpy_run chk2 (List.map (fun v => Val.offset_ptr v (Ptrofs.repr (Zpos (cpy_sz chk1)))) args) m1.
Proof.
  revert MEMCPY. unfold memcpy_run; do 5 autodestruct. intros; subst.
  revert MEMCPY. rewrite memcpy_Some_equiv; cbn.
  intros (OK & SIZE).
  generalize SIZE; eapply memmove_max_size in SIZE; eauto. cbn in *.
  assert (EQ: (cpy_sz chk = cpy_sz chk1 + cpy_sz chk2)%positive) by apply COMPAT.
  rewrite !EQ in *.
  exploit (@size_offset_representable (cpy_sz chk1) i). { lia. }
  intros REP1.
  exploit (@size_offset_representable (cpy_sz chk1) i0). { lia. }
  intros REP2.
  exploit memcpy_args_ok_split; eauto.
  intros (P1 & P2); rewrite REP1, REP2.
  unfold memcpy; rewrite! Decidable_complete; eauto.
  intros <-. rewrite memmove_split_forward; eauto.
  destruct OK as (? & ? & ? & ? & NOOV & MAYOV); cbn in *.
  destruct (cpy_mode chk) as [[]|]; try congruence.
  - feapply MAYOV; eauto with zarith.
  - feapply NOOV. unfold noover; lia.
Qed.

Lemma memcpy_split_backward chk chk1 chk2 args m m'
   (COMPAT: is_cpy_merge chk1 chk2 chk)
   (MODE: cpy_mode chk = Some false)
   (MEMCPY: memcpy_run chk args m = Some m')
   : Some m' = SOME m1 <- memcpy_run chk2 (List.map (fun v => Val.offset_ptr v (Ptrofs.repr (Zpos (cpy_sz chk1)))) args) m IN
               memcpy_run chk1 args m1.
Proof.
  revert MEMCPY. unfold memcpy_run; do 5 autodestruct. intros; subst.
  revert MEMCPY. rewrite memcpy_Some_equiv; cbn.
  intros (OK & SIZE).
  generalize SIZE; eapply memmove_max_size in SIZE; eauto. cbn in *.
  assert (EQ: (cpy_sz chk = cpy_sz chk1 + cpy_sz chk2)%positive) by apply COMPAT.
  rewrite !EQ in *.
  exploit (@size_offset_representable (cpy_sz chk1) i). { lia. }
  intros REP1.
  exploit (@size_offset_representable (cpy_sz chk1) i0). { lia. }
  intros REP2.
  exploit memcpy_args_ok_split; eauto.
  intros (P1 & P2); rewrite REP1, REP2.
  unfold memcpy; rewrite! Decidable_complete; eauto.
  intros <-. rewrite memmove_split_backward; eauto.
  destruct OK as (? & ? & ? & ? & _ & MAYOV); cbn in *.
  feapply MAYOV; eauto with zarith.
Qed.

Definition change_al chk al := cpy (cpy_mode chk) (cpy_sz chk) al.

Lemma memcpy_realign chk al bdst odst bsrc osrc m:
  (cpy_al chk | al) ->
  is_align al ->
  1 <= cpy_al chk ->
  (al | Zpos (cpy_sz chk)) ->
  (al | Ptrofs.unsigned odst) ->
  (al | Ptrofs.unsigned osrc) ->
  memcpy_run chk [Vptr bdst odst; Vptr bsrc osrc] m = memcpy_run (change_al chk al) [Vptr bdst odst; Vptr bsrc osrc] m.
Proof.
  intros DIV1 AL2 H SZ DST SRC.
  exploit is_align_divides; eauto.
  intros AL1.
  unfold memcpy_run, memcpy. set (P:=memcpy_args_ok _ _ _ _ _). autodestruct.
  + intros DEC. exploit (Decidable_sound P); eauto.
    unfold P; clear P DEC. intros P1.
    set (P:=memcpy_args_ok _ _ _ _ _).
    assert (P2: P). {
      unfold P; clear P.
      destruct P1 as (_ & _ & _ & _ & NOOV & MAYOV); cbn in *.
      repeat (split; simpl; auto).
    }
    rewrite Decidable_complete; auto.
  + intros DEC. generalize (Decidable_complete_alt P _ DEC).
    unfold P; clear P DEC. intros P1.
    set (P:=memcpy_args_ok _ _ _ _ _). autodestruct.
    intros DEC. exploit (Decidable_sound P); eauto.
    unfold P; clear P DEC. intros (_ & _ & _ & _ & NOOV & MAYOV). cbn in *.
    destruct P1. repeat (split; simpl; eauto).
    all : intros; transitivity al; auto.
Qed.

