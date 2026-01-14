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
Require Import Memory.
Require Import FunInd.
Require Import Recdef.

Local Open Scope bnd.
Local Open Scope xp_monad_scope.
Local Open Scope option_monad_scope.
Local Open Scope error_monad_scope.
Local Open Scope Z_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Local Open Scope positive_scope.

  (* Plan: define
   * - a forward  split prologue function
   * - a backward split epilogue function
   * The idea is to first get an intermediate chk state after consuming prologue
   * Then, compute n = remaining sz / best alignment (integer division, the remaining is prologue)
   * If n is too short, just continue with a classic split
   * Otherwise, expanse a loop of size n, and create a prologue *)

  Inductive mcpy_addr: Type :=
    | RegOfs (asrc adst: abarg reg)
    | Incr (rsrc rdst: reg).

  Definition add_addr_block (rsrc rdst: reg) (asz: Z) (iinfo: inst_info): iblock :=
    Bseq (Bop (Oaddimm_reg (Int.repr asz)) (rsrc :: nil) rsrc iinfo)
         (Bop (Oaddimm_reg (Int.repr asz)) (rdst :: nil) rdst iinfo).

  Definition add_abarg_reg (ba: abarg reg) (asz: Z) :=
    match ba with
    | ABA r => ABA_indexed r (Int.repr asz)
    | ABA_indexed r ofs => ABA_indexed r (Int.add ofs (Int.repr asz))
    | ABA_addrstack ofs => ABA_addrstack (Ptrofs.add ofs (Ptrofs.of_int (Int.repr asz)))
    end.

  Function mode_invert_exec (chk: cpychunk) (ib1 ib2: iblock) :=
    match cpy_mode chk with
    | Some false => Bseq ib2 ib1
    | _ => Bseq ib1 ib2
    end.

  Function mode_nextaddr (chk: cpychunk) (asz: positive) (rsrc rdst: reg) (iinfo: inst_info) :=
    match cpy_mode chk with
    | Some false =>
        Bseq (add_addr_block rdst rsrc (Zneg asz) iinfo)
             (Bmemcpy (atomic asz) (ABA rdst :: ABA rsrc :: nil) iinfo)
    | _ =>
        Bseq (Bmemcpy (atomic asz) (ABA rdst :: ABA rsrc :: nil) iinfo)
             (add_addr_block rdst rsrc (Zpos asz) iinfo)
    end.

  Definition next_mca_iblock (chk: cpychunk) (asz: positive) (mca: mcpy_addr) (iinfo: inst_info) :=
    match mca with
    | Incr rsrc rdst =>
        let ib := mode_nextaddr chk asz rsrc rdst iinfo in
        (mca, ib)
    | RegOfs asrc adst =>
        let nsrc := add_abarg_reg asrc (Zpos asz) in
        let ndst := add_abarg_reg adst (Zpos asz) in
        let ib := Bmemcpy (atomic asz) (adst :: asrc :: nil) iinfo in
        (RegOfs nsrc ndst, ib)
    end.

  Definition measure_chk (chk: cpychunk) := Pos.to_nat (cpy_sz chk).

  Function split_memcpy_begin' (chk: cpychunk) (rsrc rdst: reg) (iinfo: inst_info)
                               { measure measure_chk chk } :=
    let (asz, ochk) := select_split chk in
    let ib :=  mode_nextaddr chk asz rsrc rdst iinfo in
    match ochk with
    | Some chk' =>
        match cpy_bal chk' with
        | Some (Zpos _, Zpos _) =>
            let '(ib', chk'') := split_memcpy_begin' chk' rsrc rdst iinfo in
            let ib'' := mode_invert_exec chk ib ib' in
            (ib'', chk'')
        | _ => (ib, Some chk')
        end
    | None => (ib, None)
    end.
  Proof.
    intros.
    revert teq. unfold select_split, measure_chk, split.
    repeat autodestruct; intros; inv teq; inv teq1.
    simpl. apply Pos2Nat.inj_lt. apply Pos.ltb_lt.
    rewrite Pos2Z.inj_ltb. apply Z.ltb_lt.
    assert (0 < two_power_nat (al_Z mlal z1))%Z.
    { unfold two_power_nat. lia. }
    lia.
  Qed.

  Function split_memcpy_begin (chk: cpychunk) (rsrc rdst: reg) (iinfo: inst_info) :=
    match cpy_bal chk with
    | Some (0%Z, _) | None => (Bnop (Some iinfo), Some chk)
    | _ => split_memcpy_begin' chk rsrc rdst iinfo
    end.

  Function comp_loop_tripcount (chk: cpychunk): Z * Z :=
    let (ofs, bal) :=
      match cpy_bal chk with
      | Some (ofs, al) => (ofs, al)
      | None => (0%Z, cpy_al chk)
      end in
    ((Zpos (cpy_sz chk) - ofs) / bal, bal).

  Function mode_tripcount (chk: cpychunk) (n: Z) :=
    match cpy_mode chk with
    | Some false => Int.neg (Int.repr n)
    | _ => Int.repr n
    end.

  Definition split_memcpy_loop_init (chk: cpychunk) (rsrc ra: reg) (pc1: positive) (iinfo: inst_info): iblock :=
    let (div, bal) := comp_loop_tripcount chk in
    let ofs := mode_tripcount chk (div * bal) in
    (Bseq (Bop (Oaddimm ofs) (rsrc :: nil) ra iinfo)
    (BF (Bgoto pc1) iinfo)).

  Definition split_memcpy_loop_body (chk: cpychunk) (rsrc rdst ra: reg) (pc1 pc2: positive) (iinfo: inst_info): iblock * option cpychunk :=
    let (div, bal) := comp_loop_tripcount chk in
    let sz' := cpy_sz chk + Z.to_pos bal - Z.to_pos (div * bal) in
    let chk' := cpy (cpy_mode chk) sz' (cpy_al chk) (cpy_bal chk) in
    let ochk' := snd (select_split chk') in
    let ib := mode_nextaddr chk (Z.to_pos bal) rsrc rdst iinfo in
    (Bseq ib
      (Bcond (Ccompu Ceq) (rsrc :: ra :: nil)
        (BF (Bgoto pc2) iinfo)
        (BF (Bgoto pc1) iinfo) iinfo), ochk').

  Definition mcpy_addr_to_abarg (mca: mcpy_addr) :=
    match mca with
    | Incr rsrc rdst => (ABA rsrc, ABA rdst)
    | RegOfs asrc adst => (asrc, adst)
    end.

  Function split_memcpy_end (chk: cpychunk) (mca: mcpy_addr) (iinfo: inst_info)
                            { measure measure_chk chk }: (iblock * mcpy_addr) :=
    let (asz, ochk) := select_split chk in
    let (mca', ib) := next_mca_iblock chk asz mca iinfo in
    match ochk with
    | Some chk' =>
        match cpy_bal chk', cpy_al chk' with
        | Some (_, Zpos _), _ | None, Zpos _ =>
            let (ib', mca'') := split_memcpy_end chk' mca' iinfo in
            let ib'' := mode_invert_exec chk ib ib' in
            (ib'', mca'')
        | _, _ =>
            let (asrc', adst') := mcpy_addr_to_abarg mca' in
            let ib' := Bmemcpy chk' (adst' :: asrc' :: nil) iinfo in
            let ib'' := mode_invert_exec chk ib ib' in
            (ib'', mca')
        end
    | None => (ib, mca')
    end.
  Proof.
    - intros.
      revert teq. unfold select_split, measure_chk, split.
      repeat autodestruct; intros; inv teq; inv teq2; simpl; try lia.
      simpl. apply Pos2Nat.inj_lt. apply Pos.ltb_lt.
      rewrite Pos2Z.inj_ltb. apply Z.ltb_lt.
      assert (0 < two_power_nat (al_Z mlal z1))%Z.
      { unfold two_power_nat. lia. }
      lia.
    - intros.
      revert teq. unfold select_split, measure_chk, split.
      repeat autodestruct; intros; inv teq; inv teq2.
      simpl in teq3. simpl. lia.
  Qed.

  Definition expanse_iblocks_noloop (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    (* expanse with offsets inside memcpys *)
    fst (split_memcpy_end chk (RegOfs asrc adst) iinfo).

  Definition extract_block (ba: abarg reg) (r': reg) (iinfo: inst_info): iblock :=
    match ba with
    | ABA r => Bop Omove (r :: nil) r' iinfo
    | ABA_indexed r ofs => Bop (Oaddimm ofs) (r :: nil) r' iinfo
    | ABA_addrstack ofs => Bop (Oaddrstack ofs) nil r' iinfo
    end.

  Function mode_invert_ret_loop (mode: option bool) (sz: positive) (rsrc rdst: reg)
                                (bsrc bdst binit bbegin bloop bend: iblock) (iinfo: inst_info) :=
    match mode with
    | Some false =>
        let binc := add_addr_block rsrc rdst (Zpos sz) iinfo in
        let bend := Bseq bsrc (Bseq bdst (Bseq binc (Bseq bend binit))) in
        ((bend, bloop), bbegin)
    | _ =>
        let bbegin := Bseq bsrc (Bseq bdst (Bseq bbegin binit)) in
        ((bbegin, bloop), bend)
    end.

  Function check_chk (chk: cpychunk) :=
    match cpy_al chk, cpy_bal chk with
    | Zneg _, _ | Z0, _ =>
        ret_err (msg "check_chk: al is not strictly positive")
    | _, Some (Zneg _, _) =>
        ret_err (msg "check_chk: bal offset is negative")
    | _, Some (_, Zneg _) | _, Some (_, Z0) =>
        ret_err (msg "check_chk: bal is not strictly positive")
    | _, _ => ret ()
    end.

  Function abort_backward (chk: cpychunk) :=
    match cpy_mode chk with
    | Some false =>
        ret_err (msg "expanse_iblocks_loop: backward mode not supported")
    | _ => ret ()
    end.

  Definition expanse_iblocks_loop (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    (* expanse loop and pre/post increments *)
    abort_backward chk;;
    check_chk chk;;
    XPBIND rsrc <- fresh_reg;; XPBIND rdst <- fresh_reg;; XPBIND ra <- fresh_reg;;
    XPBIND pc1 <- fresh_pc;; XPBIND pc2 <- fresh_pc;;
    let bsrc := extract_block asrc rsrc iinfo in
    let bdst := extract_block adst rdst iinfo in
    let (bbegin, ochk') := split_memcpy_begin chk rsrc rdst iinfo in
    XPBIND r <-
      match ochk' with
      | None =>
          ret_err (msg "expanse_iblocks: unexpected expansion termination")
      | Some chk' =>
          let binit := split_memcpy_loop_init chk' rsrc ra pc1 iinfo in
          let (bloop, ochk'') := split_memcpy_loop_body chk' rsrc rdst ra pc1 pc2 iinfo in
          match ochk'' with
          | Some chk'' =>
              let bend := fst (split_memcpy_end chk'' (Incr rsrc rdst) iinfo) in
              ret (binit, bloop, bend)
          | None => ret (binit, bloop, Bnop (Some iinfo))
          end
      end;;
    let '(binit, bloop, bend) := r in
    ret (mode_invert_ret_loop (cpy_mode chk) (cpy_sz chk) rsrc rdst bsrc bdst binit bbegin bloop bend iinfo).

  Definition expanse_iblocks (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    let n := fst (comp_loop_tripcount chk) in
    if Z.leb n (Zpos (optim_memcpy_expanse_loop_size ()))
    then ret (inl (expanse_iblocks_noloop chk asrc adst iinfo))
    else
      XPBIND r <- expanse_iblocks_loop chk asrc adst iinfo;;
      ret (inr r).

  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    match entry ibf with
    | Bseq (Bmemcpy chk (adst :: asrc :: nil) iinfo) nib =>
        XPBIND iblocks <- expanse_iblocks chk asrc adst iinfo;;
        match iblocks with
        | inl exp =>
            ret (fun _ => mk_ibinfo (Bseq exp nib) (binfo ibf))
        | inr (pro, loop, epi) =>
            ret (fun i =>
              match i with
              | 2 => mk_ibinfo loop (binfo ibf)
              | 3 => mk_ibinfo (Bseq epi nib) (binfo ibf)
              | _ => mk_ibinfo pro (binfo ibf)
              end)
        end
    | _ => ret (fun _ => ibf)
    end.

  Local Transparent Archi.ptr64.

  Definition chk_valid (chk: cpychunk): Prop :=
    (cpy_al chk > 0)%Z /\
    (match cpy_bal chk with
     | Some (ofs, bal) => (ofs >= 0 /\ bal > 0)%Z
     | None => True
     end).

  Lemma select_split_chk_still_valid:
    forall chk1 chk2 sz
    (VALID: chk_valid chk1)
    (SELECT: select_split chk1 = (sz, Some chk2)),
    chk_valid chk2.
  Proof.
    intros until sz.
    unfold select_split, split, chk_valid.
    repeat autodestruct; intros; inv SELECT; auto; simpl in *; repeat split;
    inv EQ0; try lia.
    repeat eexists; try lia.
    destruct z; try lia.
    clear EQ1. clear EQ2. clear EQ4. clear VALID. clear n.
    Local Transparent mlal. unfold two_power_nat.
    induction p; simpl in *; try lia.
    repeat (destruct p; simpl; auto). lia.
  Qed.

  Lemma select_split_sub_sz_eq:
    forall chk1 chk2 asz p bmal bdst odst bsrc osrc
    (HBAL: cpy_bal chk1 = Some (0%Z, Z.pos asz) \/
           cpy_bal chk1 = None /\ cpy_al chk1 = Z.pos asz)
    (SIZE: (2 * (Zpos asz) <= Zpos (cpy_sz chk1))%Z)
    (OK: memcpy_args_ok chk1 bmal bdst odst bsrc osrc)
    (SELECT: select_split chk1 = (asz, Some chk2)),
    select_split (cpy (cpy_mode chk1) (cpy_sz chk1 - p) (cpy_al chk1) (cpy_bal chk1)) =
    select_split (cpy (cpy_mode chk2) (cpy_sz chk2 + asz - p) (cpy_al chk2) (cpy_bal chk2)).
  Proof.
    intros. subst. do 2 f_equal.
    - eapply select_split_keeps_mode. eauto.
    - exploit memcpy_args_ok_split; eauto. intros (_ & HSZ & _). lia.
    - eapply select_split_al. eauto.
    - destruct HBAL as [?|(? & _)].
      + exploit select_split_bal_loop; eauto.
      + exploit select_split_nobal_loop; eauto.
  Qed.

  Lemma select_split_comp_loop_tc:
    forall chk1 chk2 asz n
    (HBAL: cpy_bal chk1 = Some (0%Z, Z.pos asz) \/
           cpy_bal chk1 = None /\ cpy_al chk1 = Z.pos asz)
    (SIZE: (2 * (Zpos asz) <= Zpos (cpy_sz chk1))%Z)
    (HSZ: comp_loop_tripcount chk1 = (n, Zpos asz))
    (SELECT: select_split chk1 = (asz, Some chk2)),
    comp_loop_tripcount chk2 = ((n - 1)%Z, Zpos asz).
  Proof.
    intros until n. unfold comp_loop_tripcount.
    autodestruct; intros ? [|(? & ?)]; try congruence.
    - inv H. intros. inv HSZ.
      exploit select_split_bal_loop; eauto.
      intros ->. rewrite EQ, Z.sub_0_r.
      revert SELECT. unfold select_split, split. rewrite EQ.
      simpl. autodestruct. intros. inv SELECT. simpl. f_equal.
      rewrite <- EQ0, Z.pos_sub_gt, Pos2Z.inj_sub, <- Z.add_opp_r,
              Z.opp_eq_mul_m1, Z.mul_comm, Z.div_add; lia.
    - intros. inv HSZ.
      exploit select_split_nobal_loop; eauto.
      intros ->. rewrite EQ, Z.sub_0_r.
      revert SELECT. unfold select_split, split. rewrite EQ.
      autodestruct. intros. inv SELECT. simpl. f_equal.
      rewrite <- EQ0, <- Z.add_opp_r, Z.opp_eq_mul_m1,
              Z.mul_comm, Z.div_add; lia.
  Qed.

  Lemma comp_loop_tc_split_chk_exists:
    forall chk p asz
    (HBAL: cpy_bal chk = Some (0%Z, Z.pos asz) \/
           cpy_bal chk = None /\ cpy_al chk = Z.pos asz)
    (SIZE: (2 * (Zpos asz) <= Zpos (cpy_sz chk))%Z)
    (HTC: comp_loop_tripcount chk = (Z.pos p, Z.pos asz)),
    exists chk', snd (select_split chk) = Some chk'.
  Proof.
    intros until asz.
    unfold select_split, split, comp_loop_tripcount.
    autodestruct; intros ? [|(? & ?)]; try congruence; intros;
    [ inv H | inv HTC; rewrite H3 ]; simpl;
    rewrite Z.pos_sub_gt; try lia; eauto.
  Qed.

  Lemma check_chk_valid: forall chk xs ret,
    (check_chk chk xs = OK ret) -> chk_valid chk.
  Proof.
    intros. unfold chk_valid. remember (check_chk chk) as ckchk.
    functional inversion Heqckchk; subst; simpl in *; try congruence.
    revert H2. repeat autodestruct; intuition.
  Qed.

  Lemma evalopt_abarg_mem: forall ge rs sp m (a: abarg reg) b o
    (HBA: evalopt_builtin_arg ge (fun r: positive => rs # r) sp m a = Some (Vptr b o)),
    forall m', evalopt_builtin_arg ge (fun r : positive => rs # r) sp m' a =
    Some (Vptr b o).
  Proof.
    destruct a; simpl; intros; inv HBA; auto.
  Qed.

  Lemma evalopt_abarg_agree: forall ct ge rs rs' sp m (a: abarg reg) b o
    (AGREE: agree [fn_brs (sf ct)] rs rs')
    (BND: nxt (ba_brs a E) <= [fn_brs (sf ct)])
    (HBA: evalopt_builtin_arg ge (fun r: positive => rs # r) sp m a = Some (Vptr b o)),
    forall m', evalopt_builtin_arg ge (fun r : positive => rs' # r) sp m' a =
    Some (Vptr b o).
  Proof.
    destruct a; simpl; intros; inv HBA;
    try rewrite AGREE; auto; lia.
  Qed.

  Lemma evalopt_add_abarg_reg_mem: forall ge rs sp m (a: abarg reg) b o n
    (HBA: evalopt_builtin_arg ge (fun r: positive => rs # r) sp m a = Some (Vptr b o)),
    forall m', evalopt_builtin_arg ge (fun r : positive => rs # r) sp m' (add_abarg_reg a n) =
    Some (Val.add (Vptr b o) (Vint (Int.repr n))).
  Proof.
    destruct a; simpl; intros; inv HBA.
    - rewrite H0. eauto.
    - revert H0. unfold Val.addptr. simpl. intros.
      assert (forall n1 n2,
              Vint (Int.add n1 n2) = Val.add (Vint n1) (Vint n2)) by auto.
      rewrite H, <- Val.add_assoc, H0. auto.
    - revert H0. destruct sp eqn:HSP; simpl; try congruence. intros.
      rewrite <- !Ptrofs.add_assoc.
      assert (forall b1 ofs1 n2,
              Vptr b1 (Ptrofs.add ofs1 (Ptrofs.of_int n2)) =
              Val.add (Vptr b1 ofs1) (Vint n2)) by auto.
      rewrite !H, H0. auto.
  Qed.

  Lemma memcpy_run_convert:
    forall chk b1 i1 b2 i2 m,
    memcpy chk (bmal_of (Mem.block_align m) b1 b2) b1 (Ptrofs.unsigned i1) b2 (Ptrofs.unsigned i2) m m =
    memcpy_run chk (Vptr b1 i1 :: Vptr b2 i2 :: nil) m.
  Proof.
    auto.
  Qed.

  Lemma comp_loop_tc_chksz:
    forall n chk asz bal
    (HBAL: cpy_bal chk = Some (0%Z, bal) \/ (cpy_bal chk = None /\ cpy_al chk = bal))
    (HVALID: chk_valid chk)
    (HTC: comp_loop_tripcount chk = (n, asz)),
    (n * asz <= Zpos (cpy_sz chk))%Z.
  Proof.
    unfold comp_loop_tripcount, chk_valid. intros until bal.
    intros [HBAL|(HBAL & ?)]; rewrite HBAL;
    simpl; intros; inv HTC; rewrite Z.mul_comm, Z.mul_div_le; lia.
  Qed.

  Lemma cmpu_ptr_fw_valid_pointer:
    forall n sz1 sz2 i1 b1 m
    (PERM: Mem.range_perm m b1 (Ptrofs.unsigned i1) (Ptrofs.unsigned i1 + sz1) Cur Readable)
    (HP: (Ptrofs.unsigned i1 + sz1 <= Ptrofs.max_unsigned)%Z)
    (HS: (sz2 <= sz1 <= Ptrofs.max_unsigned)%Z)
    (HN: (0 < n <= sz2)%Z),
    Val.cmpu_bool (Mem.valid_pointer m) Ceq
      (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr n)))
      (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr sz2))) = Some (n =? sz2)%Z.
  Proof.
    intros.
    simpl. rewrite peq_true.
    autodestruct; intros HPTR.
    - f_equal.
      rewrite !(Ptrofs.add_commut i1).
      rewrite Ptrofs.translate_eq.
      destruct (n =? sz2)%Z eqn:HEQ.
      + rewrite Z.eqb_eq in HEQ. inv HEQ.
        rewrite Ptrofs.eq_true. auto.
      + rewrite Z.eqb_neq in HEQ.
        unfold Ptrofs.eq. rewrite !Ptrofs.unsigned_repr; try lia.
        rewrite zeq_false; auto.
    - set (ofs := fun n => (Ptrofs.unsigned (Ptrofs.add i1 (Ptrofs.repr n)) - 1)%Z).
      assert (forall x,
        (0 < x <= sz1)%Z ->
        Mem.perm m b1 (ofs x) Cur Nonempty) as GENPERM.
      { intros.
        unfold Mem.range_perm in PERM.
        specialize PERM with (ofs x)%Z.
        unfold Mem.perm, Mem.perm_order' in *.
        autodestruct; intros _.
        - apply perm_any_N.
        - apply PERM.
          assert (0 <= Ptrofs.unsigned i1)%Z.
          { exploit Ptrofs.unsigned_range_2.
            intros (? & _). eauto. }
          subst ofs. simpl.
          rewrite Ptrofs.add_unsigned.
          repeat (rewrite !Ptrofs.unsigned_repr; try lia). }
      subst ofs; simpl in GENPERM.
      apply andb_false_iff in HPTR. destruct HPTR as [HPTR|HPTR];
      apply orb_false_iff in HPTR; destruct HPTR as [_ HPTR];
      unfold Mem.range_perm in *;
      [ specialize GENPERM with n | specialize GENPERM with sz2 ];
      rewrite <- Mem.valid_pointer_nonempty_perm in GENPERM;
      rewrite GENPERM in HPTR; lia.
  Qed.

  Ltac simpl_rs :=
    repeat (repeat rewrite PMap.gss; try rewrite PMap.gso; try lia).

  Ltac elim_of_int_repr :=
    erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.

  Lemma run_split_memcpy_end_noloop:
    forall chk asrc adst iinfo (ct: basic_simu_ctx) rs0 m0 rs1 m1 bend
    (CPIB: fst (split_memcpy_end chk (RegOfs asrc adst) iinfo) = bend)
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
           Some (out rs1 m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (BND: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <=
          [fn_brs (sf ct)]),
    exists rs1': regset,
    iblock_istep_run (cge ct) (csp ct) bend rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros until iinfo. remember (RegOfs _ _) as mca. revert Heqmca.
    generalize dependent asrc. generalize dependent adst.
    functional induction (split_memcpy_end chk mca iinfo);
    intros; inv CPIB;
    try remember (Bmemcpy chk' (adst' :: asrc' :: nil) iinfo) as ib';
    try (remember (mode_invert_exec chk ib ib') as minv;
         functional inversion Heqminv; try congruence);
    inv e0; simpl;
    destruct EXEC as (rs1' & EXEC & AGREE'); revert EXEC;
    simpl; do 3 autodestruct; intros HMEM ASRC ADST ?; inv EXEC;
    try assert (cpy_mode chk <> Some false) as HMODE by
      (destruct (cpy_mode chk) as [[]|]; congruence).

    (* common splitted parts *)
    2,4,6: exploit memcpy_split_forward; eauto; autodestruct; intros HAT HMEM'.
    1,5,6: exploit memcpy_split_backward; eauto; autodestruct; intros HMEM' HAT.
    1-6: simpl in *; revert HAT; do 2 autodestruct; intros; subst.

    (* induction backward *)
    1,2:
      exploit IHp; eauto;
      try (erewrite <- select_split_keeps_mode; eauto);
      try (destruct asrc, adst; simpl in *; eauto; fail);
      try (exploit evalopt_add_abarg_reg_mem; try apply ASRC; intros ASRC';
        exploit evalopt_add_abarg_reg_mem; try apply ADST; intros ADST';
        rewrite ASRC', ADST'; simpl in *;
        elim_of_int_repr;
        rewrite HMEM'; repeat eexists);
      intros (rs1'' & CPIB & AGREE'');
      rewrite e4 in CPIB; simpl in *; rewrite CPIB; simpl;
      eapply evalopt_abarg_agree in ASRC; eauto;
      try (revert BND; bps_simpl; simpl; lia);
      eapply evalopt_abarg_agree in ADST; eauto;
      try (revert BND; bps_simpl; simpl; lia);
      rewrite ASRC, ADST; simpl; rewrite <- HAT;
      repeat eexists; auto.

    (* induction forward *)
    2,3:
      eapply IHp; eauto;
      try (rewrite e4; auto);
      try (erewrite <- select_split_keeps_mode; eauto);
      try (destruct adst, asrc; simpl in *; eauto; fail);
      eapply evalopt_add_abarg_reg_mem in ASRC;
      eapply evalopt_add_abarg_reg_mem in ADST;
      rewrite ASRC, ADST; simpl in *;
      elim_of_int_repr;
      rewrite <- HMEM'; eauto.

    (* simpl split backward *)
    - exploit evalopt_add_abarg_reg_mem. apply ASRC. intros ASRC'.
      exploit evalopt_add_abarg_reg_mem. apply ADST. intros ADST'.
      inv e4. rewrite ASRC', ADST'. simpl in *.
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite HMEM'. simpl.
      eapply evalopt_abarg_mem in ASRC.
      eapply evalopt_abarg_mem in ADST.
      rewrite ASRC, ADST. simpl. rewrite <- HAT. repeat eexists.

    (* simpl split forward *)
    - eapply evalopt_add_abarg_reg_mem in ASRC.
      eapply evalopt_add_abarg_reg_mem in ADST.
      inv e4. rewrite ASRC, ADST. simpl in *.
      elim_of_int_repr.
      rewrite <- HMEM'. repeat eexists.

    (* no chunk after split *)
    - exploit memcpy_select_split_None; eauto. intros <-. repeat eexists.
  Qed.

  Lemma run_expanse_iblocks_noloop: forall (ct: basic_simu_ctx) chk asrc adst ib2 rs0 rs0' m0 rs1 m1 rs2 m2 fin exp iinfo
    (CPIB: expanse_iblocks_noloop chk asrc adst iinfo = exp)
    (EXEC1: iblock_istep_run (sge ct) (csp ct)
            (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
            Some (out rs2 m2 None))
    (EXEC2: iblock_istep_run (sge ct) (csp ct) ib2 rs2 m2 =
            Some (out rs1 m1 (Some fin)))
    (AGREE: agree [fn_brs (sf ct)] rs0 rs0')
    (BND1: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <=
           [fn_brs (sf ct)])
    (BND2: [iblock_brs ib2] <= [fn_brs (sf ct)]),
    exists rs1': regset,
    xp_istep ct (Bseq exp ib2) rs0' m0 rs1' m1 fin /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    (* clarify CPIB *)
    intros.
    revert CPIB. unfold expanse_iblocks_noloop, fst. autodestruct.
    intros CPIB HINV. inv HINV.

    (* getting rid of sge in EXEC1 *)
    eapply iblock_step_preserv in EXEC1; eauto.
    destruct EXEC1 as (rs2' & EXEC1 & AGREE1).

    exploit run_split_memcpy_end_noloop; eauto.
    { rewrite EXEC1. repeat eexists. }
    intros (rs2'' & EXEC3 & AGREE2). rewrite CPIB in EXEC3. simpl in EXEC3.

    (* getting rid of sge in EXEC2 *)
    assert (agree [fn_brs (sf ct)] rs2 rs2'') as AGREE12.
    { unfold agree. intros. rewrite AGREE1. all: auto. }
    eapply iblock_step_preserv in EXEC2; eauto.
    destruct EXEC2 as (rs1' & EXEC2 & AGREE3).

    (* insert steps in run *)
    eexists. split. constructor. simpl.
    rewrite EXEC3. simpl.
    eauto. eauto.
  Qed.

  Lemma run_extract_block: forall (ct: basic_simu_ctx) chk asrc rsrc bsrc adst rdst bdst rs0 rs0' m0 rs1 m1 iinfo
    (EXEC: iblock_istep_run (sge ct) (csp ct)
           (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
           Some (out rs1 m1 None))
    (HSRC: extract_block asrc rsrc iinfo = bsrc)
    (HDST: extract_block adst rdst iinfo = bdst)
    (AGREE: agree [fn_brs (sf ct)] rs0 rs0')
    (BNDR: [fn_brs (sf ct)] <= rsrc < rdst)
    (BND: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <= [fn_brs (sf ct)]),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) (Bseq (Bseq bsrc bdst) (Bmemcpy chk (ABA rdst :: ABA rsrc :: nil) iinfo)) rs0' m0 =
    Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
    eapply iblock_step_preserv in EXEC; eauto.
    destruct EXEC as (rs1' & EXEC & AGREE1).
    destruct asrc, adst; simpl in *; subst; simpl;
    unfold Val.addptr in *; simpl in *;
    simpl_rs;
    revert EXEC; do 3 autodestruct; intros; inv EXEC; repeat eexists;
    unfold agree; intros; rewrite !PMap.gso; try lia; auto.
  Qed.

  Definition chk_prologue_finished (chk: cpychunk): Prop :=
    exists bal,
    (cpy_bal chk = Some (0%Z, bal) \/ (cpy_bal chk = None /\ cpy_al chk = bal))
    /\ (bal <= Zpos (cpy_sz chk))%Z.

  Lemma run_split_memcpy_begin'_forward:
    forall chk ochk rsrc rdst iinfo rs0 m0 rs1 m1 (ct: basic_simu_ctx) begin rest
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA rdst :: ABA rsrc :: nil) iinfo) rs0 m0 =
           Some (out rs1' m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (CPIB: split_memcpy_begin' chk rsrc rdst iinfo = (begin, ochk))
    (REST: match ochk with
           | Some chk' => Bmemcpy chk' (ABA rdst :: ABA rsrc :: nil) iinfo
           | None => Bnop (Some iinfo)
           end = rest)
    (HMODE: cpy_mode chk <> Some false)
    (HVALID: chk_valid chk)
    (BND: [fn_brs (sf ct)] <= rsrc < rdst),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) (Bseq begin rest) rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    (ochk = None \/
     (exists chk', ochk = Some chk' /\
      chk_prologue_finished chk' /\
      chk_valid chk' /\
      cpy_al chk' = cpy_al chk /\
      cpy_mode chk' <> Some false)).
  Proof.
    intros until iinfo.
    functional induction (split_memcpy_begin' chk rsrc rdst iinfo);
    intros; destruct EXEC as (rs1' & EXEC & AGREE);
    inv CPIB; remember (mode_nextaddr _ _ _ _ _) as bmode;
    functional inversion Heqbmode; try congruence; subst;
    try (remember (mode_invert_exec _ _ _) as bmode';
         functional inversion Heqbmode'; try congruence; subst);
    revert EXEC; simpl; do 3 autodestruct; intros HMEM HSRC HDST ?; inv EXEC;
    rewrite memcpy_run_convert in HMEM.
    (* split forward cases *)
    1,2:
      exploit memcpy_split_forward; eauto; autodestruct; intros HAT HMEM';
      simpl in *; rewrite HAT; simpl.
    (* induction *)
    - assert (cpy_mode chk' <> Some false) by
      (exploit select_split_keeps_mode; eauto; intros; inv H; auto).
      assert (chk_valid chk') as HVALID' by (eapply select_split_chk_still_valid; eauto).
      eassert _ as EXEC.
      eapply (IHp (rs1' # rdst <- (Val.add (rs1' # rdst) (Vint (Int.repr (Zpos asz))))
                        # rsrc <- (Val.add (rs1' # rsrc) (Vint (Int.repr (Zpos asz)))))); eauto.
      { simpl_rs.
        rewrite HSRC, HDST. simpl.
        elim_of_int_repr.
        rewrite <- HMEM'. repeat eexists. }
      destruct EXEC as (rs1'' & EXEC1 & AGREE1 & POSTCHK).
      simpl_rs. rewrite EXEC1.
      repeat eexists.
      unfold agree. intros. rewrite AGREE, <- AGREE1, !PMap.gso; eauto; lia.
      destruct POSTCHK as [?|(chk'' & ? & ? & ? & HAL & ?)]; eauto.
      right. eexists. repeat (split; eauto).
      rewrite HAL. symmetry. eapply select_split_al; eauto.
    (* split stops to bal offset *)
    - simpl_rs. rewrite HSRC, HDST. simpl.
      elim_of_int_repr.
      rewrite <- HMEM'.
      repeat eexists.
      unfold agree. intros. rewrite !PMap.gso; eauto; lia.
      assert (cpy_mode chk' <> Some false) as HMODE' by
      (exploit select_split_keeps_mode; eauto; intros; inv H; auto).
      assert (chk_valid chk') as HVALID' by (eapply select_split_chk_still_valid; eauto).
      revert HMEM'. unfold memcpy. autodestruct. intros HOK _. apply Decidable_sound in HOK.
      right. eexists. split. eauto.
      split. destruct HVALID' as [HAL HBAL]. unfold chk_prologue_finished.
      revert y. repeat autodestruct; try lia; eexists; intuition;
      [ exploit select_split_bal_sz | exploit select_split_nobal_sz ]; eauto;
      destruct (select_split chk') as [bal [chk'' |]] eqn:HSPL; simpl; subst;
      (exploit memcpy_args_ok_split; eauto; lia) || (exploit select_split_None; eauto; lia).
      repeat (split; eauto).
      symmetry. eapply select_split_al; eauto.
    (* chunk ends here *)
    - exploit memcpy_select_split_None; eauto. intros HAT.
      simpl in *. rewrite <- HAT. simpl.
      repeat eexists.
      unfold agree. intros. rewrite !PMap.gso; eauto; lia.
      auto.
  Qed.

  Lemma run_split_memcpy_begin_forward:
    forall chk ochk rsrc rdst iinfo (ct: basic_simu_ctx) rs0 m0 rs1 m1 begin rest
    (CPIB: split_memcpy_begin chk rsrc rdst iinfo = (begin, ochk))
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA rdst :: ABA rsrc :: nil) iinfo) rs0 m0 =
           Some (out rs1' m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (REST: match ochk with
           | Some chk' => Bmemcpy chk' (ABA rdst :: ABA rsrc :: nil) iinfo
           | None => Bnop (Some iinfo)
           end = rest)
    (HVALID: chk_valid chk)
    (HMODE: cpy_mode chk <> Some false)
    (BND: [fn_brs (sf ct)] <= rsrc < rdst),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) (Bseq begin rest) rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    (ochk = None \/
     (exists chk', ochk = Some chk' /\
      chk_prologue_finished chk' /\
      chk_valid chk' /\
      cpy_al chk' = cpy_al chk /\
      cpy_mode chk' <> Some false)).
  Proof.
    intros. destruct EXEC as (rs1' & EXEC & AGREE).
    functional inversion CPIB; subst.
    1,2:
      revert EXEC; simpl; do 3 autodestruct; intros; inv EXEC;
      repeat eexists; auto;
      right; eexists; split; auto;
      split; try (split; auto); unfold chk_prologue_finished;
      revert EQ; unfold memcpy; autodestruct; intros OK _; apply Decidable_sound in OK;
      rewrite H0; eexists; intuition.
    1: exploit select_split_bal_sz; eauto.
    2: exploit select_split_nobal_sz; eauto.
    1,2:
      destruct (select_split _) as [bal [chk'|]] eqn:HSPL; simpl;
      (exploit memcpy_args_ok_split; eauto; lia) || (exploit select_split_None; eauto; lia).
    - exploit run_split_memcpy_begin'_forward; eauto.
  Qed.

  Lemma run_split_memcpy_loop_forward:
    forall chk ochk ra rsrc rdst iinfo (ct: basic_simu_ctx) rs0 m0 rs3 m3 pc1 pc2 init loop rest bal
    (IBIS: exists rs3',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA rdst :: ABA rsrc :: nil) iinfo) rs0 m0 = Some (out rs3' m3 None) /\
           agree [fn_brs (sf ct)] rs3 rs3')
    (INIT: split_memcpy_loop_init chk rsrc ra pc1 iinfo = init)
    (LOOP: split_memcpy_loop_body chk rsrc rdst ra pc1 pc2 iinfo = (loop, ochk))
    (REST: match ochk with
           | Some chk' => Bmemcpy chk' (ABA rdst :: ABA rsrc :: nil) iinfo
           | None => Bnop (Some iinfo)
           end = rest)
    (CXP: loop = entry (cxp ct 2))
    (HBAL: cpy_bal chk = Some (0%Z, bal) \/ (cpy_bal chk = None /\ cpy_al chk = bal))
    (HTC: (fst (comp_loop_tripcount chk) > 0)%Z)
    (HMODE: cpy_mode chk <> Some false)
    (HVALID: chk_valid chk)
    (BND1: cn ct = pc1 /\ cn ct + 1 = pc2 /\ cn ct + 2 = cn' ct )
    (BND2: [fn_brs (sf ct)] <= rsrc < rdst /\ rdst < ra),
    exists rs1' m1,
      iblock_istep_run (cge ct) (csp ct) init rs0 m0 = Some (out rs1' m1 (Some (Bgoto pc1))) /\
    exists rs2' m2,
      xp_istep ct loop rs1' m1 rs2' m2 (Bgoto pc2) /\
    exists rs3',
      iblock_istep_run (cge ct) (csp ct) rest rs2' m2 = Some (out rs3' m3 None) /\
    agree [fn_brs (sf ct)] rs3 rs3' /\
    (ochk = None /\ m2 = m3 /\ rs2' = rs3' \/
     (exists chk', ochk = Some chk' /\
      cpy_mode chk' <> Some false)).
  Proof.
    Local Opaque Val.cmpu_bool.
    unfold split_memcpy_loop_init. intros. subst.
    revert LOOP. unfold split_memcpy_loop_body.
    destruct (comp_loop_tripcount chk) as [div bal'] eqn:HTC'.
    assert (bal' = bal).
    { unfold comp_loop_tripcount in HTC'.
      destruct HBAL as [?|(? & ?)]; rewrite H in HTC';
      subst; inv HTC'; auto. } subst.
    remember (mode_tripcount chk (div * bal)) as tc.
    functional inversion Heqtc; try congruence.
    remember (mode_nextaddr _ _ _ _ _) as na.
    functional inversion Heqna; try congruence. subst. intros. inv LOOP.
    simpl. do 2 eexists. split. eauto.
    unfold comp_loop_tripcount in HTC'.
    destruct div as [|div|]; simpl in HTC; try lia.
    clear H0. clear H3.
    generalize dependent rs3. generalize dependent m3.
    generalize dependent rs0. generalize dependent m0.
    generalize dependent bal. generalize dependent chk.
    pattern div. apply Pos.peano_ind; intros;
    destruct IBIS as (rs3' & IBIS & AGREE);
    revert IBIS; simpl; do 3 autodestruct; intros HMEM HSRC HDST ?; inv IBIS;
    generalize HMEM; unfold memcpy in HMEM; revert HMEM; autodestruct;
    intros OK HMOVE; apply Decidable_sound in OK;
    exploit select_split_sz; eauto;
    (* i0 + cpy_sz chk bounds *)
    generalize HMOVE; apply memmove_max_size in HMOVE; revert HMOVE;
    rewrite <- Z.le_add_le_sub_l, Z.add_comm, Z.le_add_le_sub_l, Z.max_lub_iff;
    intros [CPBND _] ?; apply Z.le_add_le_sub_l in CPBND;
    (* necessary 0 <= i0 *)
    assert (0 <= Ptrofs.unsigned i0)%Z as HI;
    try (exploit Ptrofs.unsigned_range_2; intros [? _]; eauto; fail);
    (* n * asz <= sz *)
    eassert _ as HSZ; try eapply comp_loop_tc_chksz; eauto;
    (* select split hyp *)
    destruct (select_split _) as [asz ochk'] eqn:HSPL;
    intros; subst; rewrite memcpy_run_convert in HMEM.
    - (* different cases when loop split ends expansion *)
      simpl in HSZ. destruct ochk' as [chk'|];
      [ exploit memcpy_split_forward; eauto;
        simpl; autodestruct; intros HAT HMEM'; simpl
      | exploit memcpy_select_split_None; eauto;
        simpl; intros HAT; symmetry in HAT ];
      destruct chk; simpl; rewrite Pos.add_sub, HSPL; simpl;
      (* range perm *)
      remember HAT as HatMOVE; unfold memcpy in HatMOVE;
      clear HeqHatMOVE; revert HatMOVE; autodestruct; intros _ ?;
      apply memmove_range_perm in HMOVE; destruct HMOVE as [HPERM _];
      rewrite memmove_range_perm_preserv in HPERM; eauto;
      do 2 eexists; split; try constructor; simpl;
      try (simpl_rs;
           rewrite HSRC, HDST, HAT; simpl; simpl_rs;
           rewrite HSRC, HDST; simpl; elim_of_int_repr;
           erewrite cmpu_ptr_fw_valid_pointer; eauto; try lia;
           rewrite Z.eqb_refl; simpl; auto);
      simpl_rs; try rewrite <- HMEM'; repeat eexists;
      try (unfold agree; intros; rewrite !PMap.gso; auto; lia); auto.
      right. repeat eexists. erewrite <- select_split_keeps_mode; eauto.
    - assert (2 * Zpos asz <= Zpos (Pos.succ p * asz))%Z as SIZE.
      { rewrite Pos2Z.inj_mul, !(Z.mul_comm _ (Zpos asz)).
        apply Zmult_le_compat_l; lia. }
      simpl in HSZ. destruct ochk' as [chk'|].
      + exploit memcpy_split_forward; eauto.
        simpl. autodestruct. intros HAT HMEM'. simpl.
        (* range perm *)
        remember HAT as HatMOVE. unfold memcpy in HatMOVE.
        clear HeqHatMOVE. revert HatMOVE. autodestruct. intros _ ?.
        apply memmove_range_perm in HMOVE. destruct HMOVE as [HPERM _].
        rewrite memmove_range_perm_preserv in HPERM; eauto.
        eassert _ as EXEC. eapply (H chk'); eauto.
        { exploit select_split_keeps_mode; eauto.
          intros <- ?. auto. }
        { eapply select_split_chk_still_valid; eauto. }
        { revert HBAL. simpl. intros [?|(? & ?)];
          [ exploit select_split_bal_loop | exploit select_split_nobal_loop ]; eauto; try lia;
          intros ->; [ left | right ]; try split; eauto.
          exploit select_split_al; eauto. intros <-. auto. }
        { simpl in HTC. exploit select_split_comp_loop_tc; eauto. simpl. lia.
          replace (Zpos (Pos.succ p) - 1)%Z with (Zpos p) by lia. eauto. }
        { exploit select_split_keeps_mode; eauto. unfold mode_tripcount.
          do 2 autodestruct. }
        { exploit select_split_keeps_mode; eauto. unfold mode_nextaddr.
          do 2 autodestruct. }
        { assert ((rs3' # rdst <- (Val.add (rs3' # rdst) (Vint (Int.repr (Zpos asz))))
                        # rsrc <- (Val.add (rs3' # rsrc) (Vint (Int.repr (Zpos asz)))))
                        # rdst = (Val.add (rs3' # rdst) (Vint (Int.repr (Zpos asz))))).
          { rewrite PMap.gso, PMap.gss; try lia. auto. } simpl.
          rewrite H0, HSRC, HDST, PMap.gss. simpl. elim_of_int_repr.
          rewrite <- HMEM'. eexists. split. eauto.
          unfold agree. intros. rewrite !PMap.gso; eauto; lia. }
        destruct EXEC as (rs3'' & m' & IBIS & rs3''' & EXEC & AGREE' & PMODE).
        do 2 eexists. split.
        eapply (xp_branch_fresh ct 1); try lia.
        replace (1 + cn ct - 1) with (cn ct) by lia.
        destruct BND1 as (BND12 & _). rewrite BND12.
        constructor. simpl.
        simpl_rs.
        rewrite HSRC, HDST, HAT. simpl. simpl_rs.
        rewrite HSRC, HDST. simpl. elim_of_int_repr.
        erewrite cmpu_ptr_fw_valid_pointer; eauto; try lia.
        autodestruct; try (rewrite Z.eqb_eq; lia). intros _.
        simpl. eauto. simpl. rewrite <- H1. simpl.
        revert IBIS. rewrite HSRC, HDST. simpl_rs. simpl. elim_of_int_repr.
        assert (forall v1 v2 v3,
          rs3' # rdst <- v1 # rsrc <- v2 # ra <- v3 =
          rs3' # ra <- v3 # rdst <- v1 # rsrc <- v2) as REORDER.
        { intros. rewrite PMap.set_disjoint, (PMap.set_disjoint v1); try lia. auto. }
        rewrite REORDER, !Ptrofs.add_unsigned, !Ptrofs.unsigned_repr, <- Pos.add_1_r,
                Pos.mul_add_distr_r, Pos.add_comm, Pos2Z.inj_add, Z.add_assoc; try lia.
        simpl. eauto. simpl in EXEC.
        replace (cpy_sz chk + asz - Pos.succ p * asz)
        with (cpy_sz chk - p * asz); try lia.
        simpl in HBAL. erewrite select_split_sub_sz_eq; eauto; try lia.
        eexists. split. eauto.
        split. unfold agree. intros. rewrite AGREE; auto.
        clear HSPL. destruct (select_split _) as [?[?|]]; intuition.
      + exploit comp_loop_tc_split_chk_exists; eauto. simpl. lia.
        rewrite HSPL. simpl. intros (? & ?). congruence.
  Qed.

  Lemma run_split_memcpy_end_loop_forward:
    forall chk rsrc rdst iinfo rs0 m0 rs1 m1 (ct: basic_simu_ctx) bend
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA rdst :: ABA rsrc :: nil) iinfo) rs0 m0 =
           Some (out rs1' m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (CPIB: fst (split_memcpy_end chk (Incr rsrc rdst) iinfo) = bend)
    (HMODE: cpy_mode chk <> Some false)
    (BND: [fn_brs (sf ct)] <= rsrc < rdst),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) bend rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros until iinfo. remember (Incr _ _) as mca. revert Heqmca.
    generalize dependent rsrc. generalize dependent rdst.
    functional induction (split_memcpy_end chk mca iinfo);
    intros; inv CPIB;
    try remember (Bmemcpy chk' (adst' :: asrc' :: nil) iinfo) as ib';
    try (remember (mode_invert_exec chk ib ib') as minv;
         functional inversion Heqminv; try congruence);
    inv e0; simpl; remember (mode_nextaddr _ _ _ _ _) as bmode;
    functional inversion Heqbmode; try congruence;
    destruct EXEC as (rs1' & EXEC & AGREE'); revert EXEC;
    simpl; do 3 autodestruct; intros HMEM RSRC RDST ?; inv EXEC;
    try assert (cpy_mode chk <> Some false) as HMODE by
      (destruct (cpy_mode chk) as [[]|]; congruence);
    rewrite memcpy_run_convert in HMEM.
    1-3:
      exploit memcpy_split_forward; eauto; autodestruct; simpl; intros HAT HMEM';
      rewrite HAT; simpl.
    (* inductive cases *)
    1,2:
      eapply IHp; eauto;
      try (simpl; simpl_rs; rewrite RSRC, RDST; simpl; elim_of_int_repr;
        rewrite <- HMEM'; repeat eexists;
        unfold agree; intros; rewrite !PMap.gso; auto; lia);
      try (rewrite e4; auto);
      try (erewrite <- select_split_keeps_mode; eauto).
    (* simpl split forward *)
    - inv e4. simpl. simpl_rs. rewrite RSRC, RDST. simpl. elim_of_int_repr.
      rewrite <- HMEM'. repeat eexists.
      unfold agree. intros. rewrite !PMap.gso; auto; lia.
    (* no chunk after split *)
    - exploit memcpy_select_split_None; eauto. simpl. intros <-. simpl. repeat eexists.
      unfold agree. intros. rewrite !PMap.gso; auto; lia.
  Qed.

  Lemma run_expanse_iblocks_loop_forward: forall junk (ct: basic_simu_ctx) chk asrc adst rs0 rs0' m0 rs1 m1 rs2 m2 pro loop epi ib iinfo binfo fin
    (XPrun: expanse_iblocks_loop chk asrc adst iinfo (xps (cn ct) (cr ct)) =
            OK (pro, loop, epi, xps (cn' ct) junk))
    (XPmap: (fun i: positive =>
      match i with
      | 3 => mk_ibinfo (Bseq epi ib) binfo
      | 2 => mk_ibinfo loop binfo
      | _ => mk_ibinfo pro binfo
      end) = cxp ct)
    (EXEC1: iblock_istep_run (sge ct) (csp ct)
        (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
      Some (out rs2 m2 None))
    (EXEC2: iblock_istep_run (sge ct) (csp ct) ib rs2 m2 =
      Some (out rs1 m1 (Some fin)))
    (HTC: (fst (comp_loop_tripcount chk) > Zpos (optim_memcpy_expanse_loop_size ()))%Z)
    (HMODE: cpy_mode chk <> Some false)
    (AGREE: agree [fn_brs (sf ct)] rs0 rs0')
    (BND1: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <= [fn_brs (sf ct)])
    (BND2: [iblock_brs ib] <= [fn_brs (sf ct)]),
    exists rs1' : regset,
    xp_istep ct pro rs0' m0 rs1' m1 fin /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
    (* clarify XPrun *)
    monadInv XPrun.
    remember (abort_backward chk) as abort.
    functional inversion Heqabort; try congruence. subst. inv EQ. clear H0 Heqabort.
    assert (chk_valid chk) by (apply check_chk_valid in EQ1; auto).
    remember (check_chk chk) as ckchk. functional inversion Heqckchk; subst;
    simpl in EQ1; try congruence. inv EQ1. simpl in EQ2.
    destruct (split_memcpy_begin chk _ _ _) as [bbegin [chk'|]] eqn:BEGIN;
    try (inv EQ2; fail).
    destruct (split_memcpy_loop_body _ _ _ _ _ _ _) as [bloop [chk''|]] eqn:LOOP;
    inv EQ2; functional inversion H1; try congruence; subst;
    remember (cr ct) as rsrc;
    remember (Pos.succ rsrc) as rdst; remember (Pos.succ rdst) as ra;
    assert ([fn_brs (sf ct)] <= rsrc < rdst /\ rdst < ra) as BNDR
    by (destruct ct; simpl in *; lia);
    generalize BNDR; intros (BNDR' & _);
    clear Heqra; clear Heqrsrc; clear Heqrdst;
    subst bbegin1; simpl;

    (* run extract_block *)
    exploit run_extract_block; eauto;
    intros (rs3' & EXEC3 & AGREE3);
    rewrite <- iblock_istep_run_equiv in EXEC3;
    inv EXEC3; inv EXEC0;
    try rewrite iblock_istep_run_equiv in *;

    (* run begin *)
    exploit run_split_memcpy_begin_forward; eauto;
    intros (rs3'' & EXEC6 & AGREE6 &
            [|(? & HINV & HPRO & HVALID & HAL & HMODE')]); try congruence;
    symmetry in HINV; inv HINV;
    rewrite <- iblock_istep_run_equiv in EXEC6;
    inv EXEC6;
    try rewrite iblock_istep_run_equiv in *;
    destruct HPRO as (bal & HBAL & HSZ);

    (* run loop *)
    exploit run_split_memcpy_loop_forward; try apply LOOP; eauto; try lia;
    try (rewrite <- XPmap; auto);
    try (unfold comp_loop_tripcount;
      destruct HBAL as [HBAL|[HBAL ?]]; rewrite HBAL; simpl;
      destruct HVALID as [HVALID1 HVALID2]; rewrite HBAL in HVALID2;
      assert (bal / bal <= Zpos (cpy_sz chk') / bal)%Z as HDIV
      by (apply Z_div_le; lia);
      rewrite Z.div_same in HDIV; subst; lia);
    intros (rs8 & m8 & EXEC8 & rs9 & m9 & EXEC9 & rs10 & EXEC10 & AGREE10 &
            [(? & ? & ?)|(? & HINV & HMODE'')]);
    try congruence; try (symmetry in HINV; inv HINV); subst.

    (* run end *)
    1: 
      exploit run_split_memcpy_end_loop_forward; eauto;
      intros (rs11 & EXEC11 & AGREE11).

    (* insert EXECs in run *)
    all:
      eapply iblock_step_preserv in EXEC2; eauto;
      destruct EXEC2 as (rs1'' & EXEC2 & AGREE1);
      eexists; split; eauto;
      eapply (xp_branch_fresh ct 1); try lia;
      try (replace (1 + cn ct - 1) with (cn ct) by lia;
        constructor; simpl;
        rewrite EXEC3; simpl;
        rewrite EXEC5; simpl;
        rewrite EXEC0; simpl;
        eauto);
      eapply (xp_branch_fresh ct 2); try lia;
      try (replace (2 + cn ct - 1) with (cn ct + 1) by lia;
        rewrite <- XPmap, Pos.add_1_r; eauto);
      constructor; rewrite <- XPmap; simpl;
      try (rewrite EXEC11; simpl); eauto.

    all:
      eapply iblock_step_preserv in EXEC2; eauto.

    Unshelve.
    all: apply dummy_block_classification.
  Qed.

  Lemma run_expanse_iblocks_loop: forall junk (ct: basic_simu_ctx) chk asrc adst ib2 rs0 rs0' m0 rs1 m1 rs2 m2 fin pro loop epi iinfo binfo
    (XPrun: expanse_iblocks_loop chk asrc adst iinfo (xps (cn ct) (cr ct)) =
            OK (pro, loop, epi, xps (cn' ct) junk))
    (XPmap: (fun i: positive =>
      match i with
      | 3 => mk_ibinfo (Bseq epi ib2) binfo
      | 2 => mk_ibinfo loop binfo
      | _ => mk_ibinfo pro binfo
      end) = cxp ct)
    (EXEC1: iblock_istep_run (sge ct) (csp ct)
        (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
      Some (out rs2 m2 None))
    (EXEC2: iblock_istep_run (sge ct) (csp ct) ib2 rs2 m2 =
      Some (out rs1 m1 (Some fin)))
    (HTC: (fst (comp_loop_tripcount chk) > Zpos (optim_memcpy_expanse_loop_size ()))%Z)
    (AGREE: agree [fn_brs (sf ct)] rs0 rs0')
    (BND1: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <= [fn_brs (sf ct)])
    (BND2: [iblock_brs ib2] <= [fn_brs (sf ct)]),
    exists rs1' : regset,
    xp_istep ct pro rs0' m0 rs1' m1 fin /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    (* clarify XPrun *)
    intros.
    assert (cpy_mode chk = Some false \/ cpy_mode chk <> Some false) as [HMODE|HMODE].
    { destruct (cpy_mode chk) as [[]|]; intuition. }

    (* backward (aborted) *)
    - monadInv XPrun.
      remember (abort_backward chk) as abort.
      functional inversion Heqabort; subst; try rewrite HMODE in *; simpl in *;
      intuition congruence.

    (* forward *)
    - exploit run_expanse_iblocks_loop_forward; eauto.
  Qed.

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
    (* clarify XP_run *)
    intros.
    destruct ibf as [ib binfo].
    destruct ib; try destruct ib1; do 3 try destruct args as [|? args];
    try (eapply identity_basic_simu; monadInv XPrun; eauto; fail).
    unfold expanse, expanse_iblocks in XPrun. unfold entry in *.
    monadInv XPrun. revert EQ.

    (* execute Bseq memcpy_exp ib2 *)
    generalize IBIS. intros ? XPrun.
    rewrite <- iblock_istep_run_equiv in IBIS. inv IBIS;
    try (rewrite iblock_istep_run_equiv in EXEC; revert EXEC; simpl; do 3 autodestruct).
    rewrite iblock_istep_run_equiv in EXEC1.
    rewrite iblock_istep_run_equiv in EXEC2.
    assert ([iblock_brs (Bmemcpy chk (a :: a0 :: nil) iinfo)] <= [fn_brs (sf ct)]) as BND1.
    { revert BND. simpl. bps_simpl. simpl. lia. }
    assert ([iblock_brs ib2] <= [fn_brs (sf ct)]) as BND2.
    { revert BND. simpl. bps_simpl. simpl. lia. }

    Local Opaque expanse_iblocks_noloop expanse_iblocks_loop.
    revert XPrun. autodestruct; intros ? ?; monadInv XPrun.

    (* expanse no loops *)
    - monadInv EQ0. eapply run_expanse_iblocks_noloop; eauto.

    (* expanse with loop *)
    - destruct x1 as [[pro loop] epi]. monadInv EQ0.
      eapply run_expanse_iblocks_loop; eauto. lia.

    Unshelve.
    all: apply dummy_block_classification.
  Qed.

End BTL_MemcpyExpansion.
