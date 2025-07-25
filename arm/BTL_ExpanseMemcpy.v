Require Import Coqlib Integers.
Require Import AST RTL BTL Op Linking IPass.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import Program BPSet.
Require Import Maps.
Require Import Machregs Compopts.
Require Import MemcpyTypes.
Require Import Registers.
Require Import Memcpy.
Require Import OptionMonad.
Require Import Events.
Require Import Globalenvs.
Require Import Values.
Require Import Decidableplus.

Local Open Scope bnd.
Local Open Scope xp_monad_scope.
Local Open Scope option_monad_scope.
Local Open Scope error_monad_scope.
Local Open Scope Z_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Local Open Scope positive_scope.

  Definition extract_offset (ba: abarg reg) (iinfo: inst_info): K (reg * iblock) :=
    XPBIND r' <- fresh_reg;;
    match ba with
    | ABA r =>
        let ib := Bop Omove (r :: nil) r' iinfo in
        ret (r', ib)
    | ABA_indexed r ofs =>
        let ib := Bop (Oaddimm ofs) (r :: nil) r' iinfo in
        ret (r', ib)
    | ABA_addrstack ofs =>
        XPBIND r' <- fresh_reg;;
        let ib := Bop (Oaddrstack ofs) nil r' iinfo in
        ret (r', ib)
    end.

  Definition comp_fuel (chk: cpychunk) := (Pos.to_nat (cpy_sz chk)).

  Definition post_incr_block (r1 r2: reg) (sz: int) (iinfo: inst_info): iblock :=
    Bseq (Bop (Oaddimm_reg sz) (r1 :: nil) r1 iinfo)
         (Bop (Oaddimm_reg sz) (r2 :: nil) r2 iinfo).

  Definition post_decr_block (r1 r2: reg) (sz: int) (iinfo: inst_info): iblock :=
    Bseq (Bop (Oaddimm_reg (Int.neg sz)) (r1 :: nil) r1 iinfo)
         (Bop (Oaddimm_reg (Int.neg sz)) (r2 :: nil) r2 iinfo).

  Local Open Scope positive_scope.

  (* Plan: define
   * - a forward  split prologue function
   * - a backward split epilogue function
   * The idea is to first get an intermediate chk state after consuming prologue
   * Then, compute n = remaining sz / best alignment (integer division, the remaining is prologue)
   * If n is too short, just continue with a classic split
   * Otherwise, expanse a loop of size n, and create a prologue
   * Note: basically, every function will be duplicated (forward/backward part) *)

  Fixpoint split_memcpy_loop_fw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option iblock :=
    let (al, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        SOME ib' <- split_memcpy_loop_fw fuel chk' r1 r2 iinfo IN
        Some (Bseq (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)
             (Bseq (post_incr_block r1 r2 (Int.repr (Zpos al)) iinfo) ib'))
    | None, _ => Some (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)
    | _, _ => None
    end.

  Fixpoint split_memcpy_loop_bw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option iblock :=
    let (al, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        SOME ib' <- split_memcpy_loop_bw fuel chk' r1 r2 iinfo IN
        Some (Bseq ib'
             (Bseq (post_decr_block r1 r2 (Int.repr (Zpos al)) iinfo)
             (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)))
    | None, _ =>
        Some (Bseq (post_decr_block r1 r2 (Int.repr (Zpos al)) iinfo)
             (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo))
    | _, _ => None
    end.

  Definition split_memcpy_loop (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option iblock :=
    match cpy_mode chk with
    | Some false =>
        SOME ib <- split_memcpy_loop_bw fuel chk r1 r2 iinfo IN
        Some
          (Bseq (post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo)
          ib)
    | _ => split_memcpy_loop_fw fuel chk r1 r2 iinfo
    end.

  (*
  Definition expanse_big_loop (r1 r2 ri: reg) (pc1 pc2: positive)
                              (pr split ep: list positive) (n: Z) (bal: Z)
                              (iinfo: inst_info) (binfo: block_info) (nib: iblock) :=
    let ibcond := Bcond (Ccompimm Ceq Int.zero) (ri :: nil) (BF (Bgoto pc2) iinfo) (Bnop None) iinfo in
    let ibloop := Bseq ibcond (BF (Bgoto  pc1) iinfo) in
    let ibloop := Bseq (Bop (Oaddimm (Int.repr (-1))) (ri :: nil) ri iinfo) ibloop in
    let ibloop := Bseq (post_incr_block r1 r2 (Int.repr bal) iinfo) ibloop in
    let ibcpy := Bmemcpy (atomic (Z.to_pos bal)) (ABA r1 :: ABA r2 :: nil) iinfo in
    let ibloop := Bseq ibcpy ibloop in
    let ib := Bop (Ointconst (Int.repr n)) nil ri iinfo in
    let ib := Bseq (split_memcpy_loop pr true r1 r2 iinfo) ib in
    let ib := Bseq ib (BF (Bgoto pc1) iinfo) in
    let nib' := Bseq (split_memcpy_loop ep false r1 r2 iinfo) nib in
    (ib, ibloop, nib').
   *)

  Local Transparent Archi.ptr64.

  Lemma iblock_istep_run_bseq_bnd: forall (ct: basic_simu_ctx) rs rs' m rs1 m1 rs2 m2 ib1 ib2 fin
    (IBIS1: iblock_istep_run (sge ct) (csp ct) ib1 rs m =
            Some (out rs1 m1 None))
    (IBIS2: iblock_istep_run (sge ct) (csp ct) ib2 rs1 m1 =
            Some (out rs2 m2 fin))
    (AGREE: agree [fn_brs (sf ct)] rs rs')
    (BND1: [iblock_brs ib1] <= [fn_brs (sf ct)])
    (BND2: [iblock_brs ib2] <= [fn_brs (sf ct)]),
    exists rs2', iblock_istep_run (cge ct) (csp ct) (Bseq ib1 ib2) rs' m =
                 Some (out rs2' m2 fin) /\
                 agree [fn_brs (sf ct)] rs2 rs2'.
  Proof.
    intros.
    eapply iblock_step_preserv in IBIS1; eauto.
    revert IBIS1. intros (rs1' & IBIS1 & AGREE1).
    eapply iblock_step_preserv in IBIS2; eauto.
    revert IBIS2. intros (rs2' & IBIS2 & AGREE2).
    eexists. split.
    - simpl. rewrite IBIS1. simpl. eauto.
    - auto.
  Qed.

  Lemma iblock_istep_run_extract_memcpy_bnd:
    forall (ct: basic_simu_ctx) rs rs' m rs0 m0 ib1 ib2 chk iinfo a1 a2 r1 r2 xp1 xp2 ge
    (IBIS: iblock_istep_run (sge ct) (csp ct)
           (Bmemcpy chk (a1 :: a2 :: nil) iinfo) rs m =
           Some (out rs0 m0 None))
    (HARG1: extract_offset a1 iinfo (xps (cn ct) (cr ct)) = OK (r1, ib1, xp1))
    (HARG2: extract_offset a2 iinfo xp1 = OK (r2, ib2, xp2))
    (AGREE: agree [fn_brs (sf ct)] rs rs')
    (BND: [iblock_brs (Bmemcpy chk (a1 :: a2 :: nil) iinfo)] <= [fn_brs (sf ct)]),
    exists rs0', iblock_istep_run ge (csp ct)
                 (Bseq (Bseq ib1 ib2) (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo)) rs' m =
                 Some (out rs0' m0 None)
                 /\ agree [fn_brs (sf ct)] rs0 rs0'
                 /\ [fn_brs (sf ct)] <= r1 < r2.
  Proof.
    intros.
    eapply iblock_step_preserv in IBIS; eauto.
    revert IBIS. intros (rs0' & IBIS & AGREE').
    destruct a1, a2; inv HARG1; inv HARG2;
    destruct ct; simpl in *;
    unfold Val.addptr in IBIS; simpl in IBIS;
    repeat (repeat rewrite PMap.gss; try rewrite PMap.gso; try lia);
    repeat autodestruct; inv IBIS;
    eexists; split; eauto; split;
    unfold agree; intros; repeat rewrite PMap.gso; auto; lia.
  Qed.

  Lemma select_split_keeps_mode:
    forall chk1 chk2 sz
    (SELECT: select_split chk1 = (sz, Some chk2)),
    cpy_mode chk1 = cpy_mode chk2.
  Proof.
    intros until sz.
    unfold select_split, split.
    repeat autodestruct; intros; inv SELECT; auto.
  Qed.

  (* TODO: remove? *)
  Lemma val_ptr_add_neg_eq: forall x b o,
    Val.add (Val.add (Vptr b o) (Vint (Int.repr x)))
      (Vint (Int.neg (Int.repr x))) = Vptr b o.
  Proof.
    intros.
    rewrite Val.add_assoc. simpl. rewrite Int.add_neg_zero.
    simpl.
    unfold Ptrofs.of_int. rewrite Int.unsigned_zero.
    replace (Ptrofs.repr 0) with Ptrofs.zero by auto.
    rewrite Ptrofs.add_zero. auto.
  Qed.

  Lemma val_ptr_int_add: forall x y b o,
    Val.add (Val.add (Vptr b o) (Vint (Int.repr x)))
      (Vint (Int.repr y)) =
    Val.add (Vptr b o) (Vint (Int.repr (x + y))).
  Proof.
    intros. simpl.
    rewrite Ptrofs.add_assoc.
    unfold Ptrofs.of_int.
    rewrite !Ptrofs.add_unsigned.
    rewrite !Ptrofs.unsigned_repr_eq.
    rewrite !Int.unsigned_repr_eq.
    assert (Int.modulus = Ptrofs.modulus) by (compute; auto). rewrite !H.
    rewrite !Z.mod_mod.
    rewrite <- Z.add_mod. auto.
    all: compute; congruence.
  Qed.

  Lemma iblock_istep_run_split_memcpy_bnd_forward:
    forall chk (ct: basic_simu_ctx) rs rs1 m m' r1 r2 iinfo ib
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (CPIB: split_memcpy_loop_fw (comp_fuel chk) chk r1 r2 iinfo = Some ib)
    (MODE: cpy_mode chk <> Some false)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib rs m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros chk.
    assert (exists x, comp_fuel chk = x) by (eexists; eauto).
    destruct H. rewrite !H. clear H.
    generalize dependent chk.
    induction x; intros; destruct IBIS as (rs1' & IBIS & AGREE'), chk;
    set (chk := cpy cpy_mode cpy_sz cpy_al cpy_bal);
    simpl in CPIB; destruct (select_split _) as [sz ochk] eqn:HSEL;
    destruct ochk; try congruence.
    2:{
      revert CPIB. autodestruct. intros. inv CPIB.
      revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
      assert (memcpy_run chk (Vptr b i0 :: Vptr b0 i1 :: nil) m = Some m') by auto.
      exploit memcpy_split_forward; eauto; simpl; try congruence.
      autodestruct. intros. simpl.
      rewrite PMap.gso; try lia.
      assert (AST.cpy_mode c <> Some false).
      { apply select_split_keeps_mode in HSEL.
        simpl in HSEL. inv HSEL. auto. }
      eapply IHx; eauto. simpl.
      rewrite PMap.gso; try lia.
      rewrite !PMap.gss. rewrite EQ1, EQ2. simpl.
      exploit Ptrofs.agree32_repr; auto. intros.
      erewrite !Ptrofs.agree32_of_int_eq; eauto.
      rewrite <- H0.
      eexists. split. eauto.
      unfold agree. intros. rewrite !PMap.gso; try rewrite AGREE'; auto; lia.
    }
    all:
      inv CPIB;
      revert IBIS; simpl; do 3 autodestruct; intros; inv IBIS;
      assert (memcpy_run chk (Vptr b i :: Vptr b0 i0 :: nil) m = Some m') by auto;
      exploit memcpy_select_split_None; eauto; intros;
      simpl in H0; rewrite <- H0;
      eexists; split; auto.
  Qed.

  Lemma iblock_istep_run_split_memcpy_bnd_backward_step:
    forall fuel chk1 chk2 (ct: basic_simu_ctx) rs ib r1 r2 b1 b2 i1 i2 m m' m'' sz iinfo
    (HMEM1: memcpy_run chk1 (Vptr b1 i1 :: Vptr b2 i2 :: nil) m = Some m'')
    (HMEM2: memcpy_run chk2
              (map (fun v : val => Val.offset_ptr v (Ptrofs.repr (Z.pos sz)))
                (Vptr b1 i1 :: Vptr b2 i2 :: nil)) m = Some m')
    (MODE: cpy_mode chk1 = Some false)
    (HSPL: select_split chk1 = (sz, Some chk2))
    (CPIB: split_memcpy_loop_bw fuel chk2 r1 r2 iinfo = Some ib)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    iblock_istep_run (cge ct) (csp ct) ib
      (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos (AST.cpy_sz chk1))))))
          # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos (AST.cpy_sz chk1))))) m =
    Some (out (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos sz))))
                  # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos sz)))))
               m' None).
  Proof.
    induction fuel;
    intros; simpl in CPIB; destruct (select_split chk2) as [sz' ochk] eqn:HSPL';
    try destruct ochk as [chk3 |]; try congruence.
    2: {
      revert CPIB. autodestruct. intros. inv CPIB.
      assert (cpy_mode chk2 = Some false) as MODE'.
      { apply select_split_keeps_mode in HSPL. inv HSPL. auto. }
      exploit memcpy_split_backward; eauto.
      autodestruct. intros.
      assert (memcpy_run chk2
        (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr (Zpos sz))) ::
         Vptr b2 (Ptrofs.add i2 (Ptrofs.repr (Zpos sz))) :: nil) m = Some m')
      as HMEM2' by (simpl in *; auto). clear HMEM2.
      assert (memcpy_run chk3
        (map (fun v => Val.offset_ptr v (Ptrofs.repr (Zpos sz')))
          (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr (Zpos sz))) ::
         Vptr b2 (Ptrofs.add i2 (Ptrofs.repr (Zpos sz))) :: nil)) m = Some m0)
      as HMEM3' by (simpl in *; auto). clear EQ0.
      exploit IHfuel; eauto. intros.
      assert (forall b i v,
              Vptr b (Ptrofs.add i (Ptrofs.repr v)) =
              Val.add (Vptr b i) (Vint (Int.repr v))).
      { intros. simpl.
        erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto. }
      rewrite !H1 in H0.
      rewrite !val_ptr_int_add in H0.
      generalize HMEM1. simpl in HMEM1.
      unfold memcpy in HMEM1. revert HMEM1. autodestruct. intros.
      apply Decidable_sound in EQ0.
      exploit memcpy_args_ok_split. apply HSPL. eauto.
      intros (OK1 & HSZ & OK2).
      replace (Zpos sz + Zpos (cpy_sz chk2))%Z with (Zpos (sz + (cpy_sz chk2)))
      in H0 by auto.
      rewrite <- HSZ in H0.
      Local Opaque Val.add.
      simpl. simpl in H0. rewrite H0. simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite Int.neg_repr. simpl.
      rewrite !val_ptr_int_add. simpl.
      Local Transparent Val.add.
      rewrite Z.pos_sub_gt; try lia.
      rewrite Pos.add_sub.
      simpl. simpl in H.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite <- H.
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2).
      auto.
    }
    Local Opaque Val.add.
    all:
      inv CPIB;
      simpl;
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      exploit memcpy_select_split_None; eauto; intros;
      generalize HMEM2; simpl in HMEM2;
      unfold memcpy in HMEM2; revert HMEM2; autodestruct; intros;
      apply Decidable_sound in EQ;
      exploit select_split_None; eauto; intros; subst;
      generalize HMEM1; simpl in HMEM1;
      unfold memcpy in HMEM1; revert HMEM1; autodestruct; intros;
      apply Decidable_sound in EQ0;
      exploit memcpy_args_ok_split; eauto;
      intros (OK1 & HSZ & OK2); rewrite !HSZ;
      rewrite Int.neg_repr; simpl;
      rewrite !val_ptr_int_add; simpl;
      rewrite Z.pos_sub_gt; try lia;
      rewrite Pos.add_sub.
    Local Transparent Val.add.
    all:
      simpl; simpl in H;
      erewrite !Ptrofs.agree32_of_int_eq;
      try apply Ptrofs.agree32_repr; auto;
      rewrite <- H;
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2);
      auto.
  Qed.

  Lemma iblock_istep_run_split_memcpy_bnd_backward:
    forall chk (ct: basic_simu_ctx) rs rs1 m m' r1 r2 iinfo ib1 ib2
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (MODE: cpy_mode chk = Some false)
    (CPIB1: split_memcpy_loop_bw (comp_fuel chk) chk r1 r2 iinfo = Some ib1)
    (CPIB2: Bseq (post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo) ib1 = ib2)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib2 rs m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros chk.
    assert (exists x, comp_fuel chk = x) by (eexists; eauto).
    destruct H. rewrite !H. clear H.
    generalize dependent chk.
    induction x; intros; destruct IBIS as (rs1' & IBIS & AGREE), chk;
    set (chk := cpy cpy_mode cpy_sz cpy_al cpy_bal);
    simpl in CPIB1;
    destruct (select_split _) as [sz ochk] eqn:HSEL;
    destruct ochk; try congruence.
    2: {
      revert CPIB1. autodestruct. intros. inv CPIB1.
      revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
      assert (memcpy_run chk (Vptr b i0 :: Vptr b0 i1 :: nil) m = Some m') by auto.
      exploit memcpy_split_backward; eauto.
      autodestruct. intros.
      rewrite PMap.gso; try lia.
      assert (AST.cpy_mode c = Some false).
      { apply select_split_keeps_mode in HSEL.
        simpl in HSEL. inv HSEL. auto. }
      exploit IHx; eauto.
      eexists. split. simpl.
      assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos sz))))
                    # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos sz))))) # r1 =
              Val.add (rs1' # r1) (Vint (Int.repr (Zpos sz)))).
      { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
      rewrite H2. rewrite EQ2.
      rewrite PMap.gss. rewrite EQ1. simpl.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      simpl in EQ3. rewrite EQ3. auto.
      unfold agree. intros. rewrite !PMap.gso; auto; lia.
      intros (rs1'' & IBIS' & AGREE').
      unfold memcpy in EQ0. revert EQ0. autodestruct. intros.
      apply Decidable_sound in EQ0.
      generalize EQ3.
      simpl in EQ3. unfold memcpy in EQ3. revert EQ3. autodestruct. intros.
      apply Decidable_sound in EQ3.
      exploit memcpy_args_ok_split; eauto. intros (OK1 & HSZ & OK2).
      simpl in HSZ. rewrite !HSZ.
      simpl in IBIS'. revert IBIS'.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite !EQ2, !EQ1.
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2).
      rewrite !val_ptr_int_add.
      Local Opaque Val.add.
      simpl. intros. rewrite IBIS'. simpl.
      Local Transparent Val.add.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite <- !HSZ in IBIS'.
      replace cpy_sz with (AST.cpy_sz chk) in IBIS' by auto.
      erewrite iblock_istep_run_split_memcpy_bnd_backward_step in IBIS'; eauto.
      replace (rs1'' # r1) with (Val.add (Vptr b i0) (Vint (Int.repr (Z.pos sz)))).
      replace (rs1'' # r2) with (Val.add (Vptr b0 i1) (Vint (Int.repr (Z.pos sz)))).
      rewrite !val_ptr_add_neg_eq.
      simpl in H0. rewrite <- H0.
      eexists. split; auto.
      unfold agree. intros. rewrite !PMap.gso; auto; lia.
      inv IBIS'. rewrite PMap.gss. auto.
      inv IBIS'. rewrite PMap.gso; try lia. rewrite PMap.gss. auto.
    }
    all:
      inv CPIB1;
      revert IBIS; simpl; do 3 autodestruct; intros; inv IBIS;
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      rewrite EQ0;
      generalize EQ; intros;
      unfold memcpy in EQ2; revert EQ2; autodestruct; intros;
      apply Decidable_sound in EQ2;
      exploit select_split_None; eauto; intros; simpl in H; subst;
      rewrite !val_ptr_add_neg_eq;
      assert (memcpy_run chk (Vptr b i :: Vptr b0 i0 :: nil) m = Some m') by auto;
      exploit memcpy_select_split_None; eauto; intros;
      simpl in H0; rewrite <- H0;
      eexists; split; auto;
      unfold agree; intros; rewrite !PMap.gso; auto; lia.
  Qed.

  Lemma iblock_istep_run_split_memcpy_bnd4:
    forall chk (ct: basic_simu_ctx) rs rs1 m m' r1 r2 iinfo ib
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (CPIB: split_memcpy_loop (comp_fuel chk) chk r1 r2 iinfo = Some ib)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib rs m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
    destruct IBIS as (rs1' & IBIS & AGREE').
    destruct chk, cpy_mode; try destruct b.
    (* cpy_mode = Some true (forward) *)
    + eapply iblock_istep_run_split_memcpy_bnd_forward; eauto.
      simpl. congruence.
    (* cpy_mode = Some false (backward) *)
    + unfold split_memcpy_loop in CPIB. simpl in CPIB.
      revert CPIB. autodestruct. intros. inv CPIB.
      eapply iblock_istep_run_split_memcpy_bnd_backward; eauto.
    (* cpy_mode = None (forward) *)
    + eapply iblock_istep_run_split_memcpy_bnd_forward; eauto.
      simpl. congruence.
  Qed.

  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    match entry ibf with
    | Bseq (Bmemcpy chk (a1 :: a2 :: nil) iinfo) nib =>
        XPBIND (r1, b1) <- extract_offset a1 iinfo;;
        XPBIND (r2, b2) <- extract_offset a2 iinfo;;
        match split_memcpy_loop (comp_fuel chk) chk r1 r2 iinfo with
        | Some ib' =>
            ret (fun _ => mk_ibinfo (Bseq (Bseq (Bseq b1 b2) ib') nib) (binfo ibf))
        | None =>
            (* this case should not happen *)
            ret (fun _ => ibf)
        end
    | _ => ret (fun _ => ibf)
    end.

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ibf rs0 rs0' m0 rs1 m1 fin
    (XPrun: expanse (cpc ct) ibf (xps (cn ct) (cr ct)) =
            OK (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ibf) rs0 m0 =
           Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ibf)] <= [fn_brs (sf ct)]),
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\
                 agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.

    (* clarify XP_run *)
    destruct ibf as [ib binfo].
    destruct ib; try destruct ib1; do 3 try destruct args as [|? args];
    try (eapply identity_basic_simu; monadInv XPrun; eauto; fail).
    unfold expanse in XPrun.
    unfold entry in *.
    monadInv XPrun. destruct x.
    monadInv EQ0. destruct x.
    destruct (split_memcpy_loop _ _ _ _) eqn:HSPL.
    2: { eapply identity_basic_simu; inv EQ2; eauto. }
    inv EQ2. clear H0.

    (* execute Bseq memcpy_exp ib2 *)
    rewrite <- iblock_istep_run_equiv in IBIS.
    inv IBIS;
    try (rewrite iblock_istep_run_equiv in EXEC; revert EXEC; simpl; do 3 autodestruct).
    rewrite iblock_istep_run_equiv in EXEC1.
    rewrite iblock_istep_run_equiv in EXEC2.
    assert ([iblock_brs (Bmemcpy chk (a :: a0 :: nil) iinfo)] <= [fn_brs (sf ct)]) as BND1.
    { revert BND. simpl. bps_simpl. simpl. lia. }
    assert ([iblock_brs ib2] <= [fn_brs (sf ct)]) as BND2.
    { revert BND. simpl. bps_simpl. simpl. lia. }
    exploit iblock_istep_run_bseq_bnd;
    try apply EXEC1; try apply EXEC2; eauto.
    intros (rs1' & IBIS & AGREE').

    (* execute Bseq extract_args memcpy_exp *)
    exploit iblock_istep_run_extract_memcpy_bnd; eauto.
    intros (rs2' & EXEC1' & AGREE1 & BND3).
    rewrite <- iblock_istep_run_equiv in EXEC1'.
    inv EXEC1'. inv EXEC0.
    rewrite iblock_istep_run_equiv in EXEC4.
    rewrite iblock_istep_run_equiv in EXEC5.
    rewrite iblock_istep_run_equiv in EXEC3.

    (* execute split_memcpy_loop *)
    exploit iblock_istep_run_split_memcpy_bnd4; eauto.
    intros (rs2'' & EXEC3' & AGREE3).

    (* execute ib2 *)
    assert (agree [fn_brs (sf ct)] rs2 rs2'') as AGREE4.
    { unfold agree. intros. rewrite <- AGREE3; auto. }
    eapply iblock_step_preserv in EXEC2; eauto.
    revert EXEC2. intros (rs1'' & EXEC2 & AGREE2).

    (* insert runs in step *)
    eexists. split.
    - constructor. simpl.
      rewrite EXEC4. simpl.
      rewrite EXEC5. simpl.
      rewrite EXEC3'. simpl.
      eauto.
    - eauto.

    Unshelve.
    apply dummy_block_classification.
    apply dummy_block_classification.
  Qed.

  (* Bigger expanse (with loops)
  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    match entry ibf with
    | Bseq (Bmemcpy chk (a1 :: a2 :: nil) iinfo) nib =>
        let split := split_list chk (comp_fuel chk) in
        let (pr, split') := split_prologue split in
        let (split'', ep) := split_epilogue split' in
        let n := list_length_z split'' in
        XPBIND (r1, b1) <- extract_offset a1 iinfo;;
        XPBIND (r2, b2) <- extract_offset a2 iinfo;;
        if Z.leb n (optim_memcpy_expanse_loop ())
        then (* small memecpy *)
          let ib' := split_memcpy_loop split false r1 r2 iinfo nib in
          ret (fun _ => mk_ibinfo (Bseq b1 (Bseq b2 ib')) (binfo ibf))
        else (* big memcpy *)
          XPBIND ri <- fresh_reg;;
          XPBIND pc1 <- fresh_pc;;
          XPBIND pc2 <- fresh_pc;;
          (* this bal computation might be hard to prove *)
          let bal :=
            match cpy_bal chk with
            | Some bal => snd bal
            | None => cpy_al chk
            end in
          let '(ib', ibloop, nib') :=
            expanse_big_loop r1 r2 ri pc1 pc2 pr split'' ep n bal iinfo (binfo ibf) nib in
          ret (fun i =>
            if i =? 2 then mk_ibinfo ibloop (binfo ibf) else
            if i =? 3 then mk_ibinfo nib' (binfo ibf) else
            mk_ibinfo (Bseq b1 (Bseq b2 ib')) (binfo ibf))
    | _ => ret (fun _ => ibf)
    end.

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin
    (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = OK (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]),
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
  Admitted.
   *)

End BTL_MemcpyExpansion.
