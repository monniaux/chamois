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

  Definition incr_addr_block (rsrc rdst: reg) (asz: positive) (iinfo: inst_info): iblock :=
    Bseq (Bop (Oaddimm_reg (Int.repr (Zpos asz))) (rsrc :: nil) rsrc iinfo)
         (Bop (Oaddimm_reg (Int.repr (Zpos asz))) (rdst :: nil) rdst iinfo).

  Definition incr_abarg_reg (ba: abarg reg) (asz: positive) :=
    match ba with
    | ABA r => ABA_indexed r (Int.repr (Zpos asz))
    | ABA_indexed r ofs => ABA_indexed r (Int.add ofs (Int.repr (Zpos asz)))
    | ABA_addrstack ofs => ABA_addrstack (Ptrofs.add ofs (Ptrofs.of_int (Int.repr (Zpos asz))))
    end.

  Definition incr_atomic_memcpy (asz: positive) (mca: mcpy_addr) (iinfo: inst_info) :=
    match mca with
    | Incr rsrc rdst =>
        let ib :=
          Bseq (Bmemcpy (atomic asz) (ABA rdst :: ABA rsrc :: nil) iinfo)
               (incr_addr_block rdst rsrc asz iinfo) in
(mca, ib)
    | RegOfs asrc adst =>
        let nsrc := incr_abarg_reg asrc asz in
        let ndst := incr_abarg_reg adst asz in
        let ib := Bmemcpy (atomic asz) (adst :: asrc :: nil) iinfo in
        (RegOfs nsrc ndst, ib)
    end.

  Definition decr_addr_block (rsrc rdst: reg) (asz: positive) (iinfo: inst_info): iblock :=
    Bseq (Bop (Oaddimm_reg (Int.repr (Zneg asz))) (rsrc :: nil) rsrc iinfo)
         (Bop (Oaddimm_reg (Int.repr (Zneg asz))) (rdst :: nil) rdst iinfo).

  Definition decr_abarg_reg (ba: abarg reg) (asz: positive) :=
    match ba with
    | ABA r => ABA_indexed r (Int.neg (Int.repr (Zpos asz)))
    | ABA_indexed r ofs => ABA_indexed r (Int.add ofs (Int.repr (Zneg asz)))
    | ABA_addrstack ofs => ABA_addrstack (Ptrofs.add ofs (Ptrofs.of_int (Int.repr (Zneg asz))))
    end.

  Definition decr_atomic_memcpy (asz: positive) (mca: mcpy_addr) (iinfo: inst_info) :=
    match mca with
    | Incr rsrc rdst =>
        let ib :=
          Bseq (decr_addr_block rdst rsrc asz iinfo)
               (Bmemcpy (atomic asz) (ABA rdst :: ABA rsrc :: nil) iinfo) in
        (mca, ib)
    | RegOfs asrc adst =>
        let nsrc := incr_abarg_reg asrc asz in
        let ndst := incr_abarg_reg adst asz in
        let ib := Bmemcpy (atomic asz) (adst :: asrc :: nil) iinfo in
        (RegOfs nsrc ndst, ib)
    end.

  Function mode_invert_exec (chk: cpychunk) (ib1 ib2: iblock) :=
    match cpy_mode chk with
    | Some false => Bseq ib2 ib1
    | _ => Bseq ib1 ib2
    end.

  Function mode_nextaddr (chk: cpychunk) (asz: positive) (mca: mcpy_addr) (iinfo: inst_info) :=
    match cpy_mode chk with
    | Some false => decr_atomic_memcpy
    | _ => incr_atomic_memcpy
    end asz mca iinfo.

  Definition measure_chk (chk: cpychunk) := Pos.to_nat (cpy_sz chk).

  Function split_memcpy_begin' (chk: cpychunk) (mca: mcpy_addr) (iinfo: inst_info)
                               { measure measure_chk chk } :=
    let (asz, ochk) := select_split chk in
    let (mca', ib) := mode_nextaddr chk asz mca iinfo in
    match ochk with
    | Some chk' =>
        match cpy_bal chk' with
        | Some (Zpos _, Zpos _) =>
            let '(ib', chk'', mca'') := split_memcpy_begin' chk' mca' iinfo in
            let ib'' := mode_invert_exec chk ib ib' in
            ((ib'', chk''), mca'')
        | _ => ((ib, Some chk'), mca')
        end
    | None => ((ib, None), mca')
    end.
  Proof.
    intros.
    revert teq. unfold select_split, measure_chk, split.
    repeat autodestruct; intros; inv teq; inv teq2.
    simpl. apply Pos2Nat.inj_lt. apply Pos.ltb_lt.
    rewrite Pos2Z.inj_ltb. apply Z.ltb_lt.
    assert (0 < two_power_nat (al_Z mlal z1))%Z.
    { unfold two_power_nat. lia. }
    lia.
  Qed.

  Function split_memcpy_begin (chk: cpychunk) (mca: mcpy_addr) (iinfo: inst_info) :=
    match cpy_bal chk with
    | Some (0%Z, _) | None => ((Bnop (Some iinfo), Some chk), mca)
    | _ => split_memcpy_begin' chk mca iinfo
    end.

  Definition comp_loop_tripcount (chk: cpychunk): Z * Z :=
    let (ofs, bal) :=
      match cpy_bal chk with
      | Some (ofs, al) => (ofs, al)
      | None => (0%Z, cpy_al chk)
      end in
    ((Zpos (cpy_sz chk) - ofs) / bal, bal).

  Definition split_memcpy_loop_init (chk: cpychunk) (rsrc ra: reg) (pc1: positive) (iinfo: inst_info): iblock :=
    let (div, bal) := comp_loop_tripcount chk in
    let ofs :=
      match cpy_mode chk with
      | Some false => Int.neg (Int.repr (div * bal))
      | _ => Int.repr (div * bal)
      end in
    (Bseq (Bop (Oaddimm ofs) (rsrc :: nil) ra iinfo)
    (BF (Bgoto pc1) iinfo)).

  Definition split_memcpy_loop_body (chk: cpychunk) (rsrc rdst ra: reg) (pc1 pc2: positive) (iinfo: inst_info): iblock * option cpychunk :=
    let (div, bal) := comp_loop_tripcount chk in
    let sz := cpy_sz chk in
    let sz' := sz - Z.to_pos ((div - 1) * bal) in
    let mode := cpy_mode chk in
    let chk' := cpy mode sz' (cpy_al chk) (cpy_bal chk) in
    let ochk' := snd (select_split chk') in
    let (_, ib) :=
      match mode with
      | Some false => decr_atomic_memcpy
      | _ => incr_atomic_memcpy
      end (Z.to_pos bal) (Incr rsrc rdst) iinfo in
    (Bseq ib
    (Bcond (Ccompu Ceq) (rsrc :: ra :: nil) (BF (Bgoto pc2) iinfo) (BF (Bgoto pc1) iinfo) iinfo), ochk').

  Definition mcpy_addr_to_abarg (mca: mcpy_addr) :=
    match mca with
    | Incr rsrc rdst => (ABA rsrc, ABA rdst)
    | RegOfs asrc adst => (asrc, adst)
    end.

  Function split_memcpy_end (chk: cpychunk) (mca: mcpy_addr) (iinfo: inst_info)
                            { measure measure_chk chk }: (iblock * mcpy_addr) :=
    let (asz, ochk) := select_split chk in
    let (mca', ib) := mode_nextaddr chk asz mca iinfo in
    match ochk with
    | Some chk' =>
        match cpy_bal chk', cpy_al chk' with
        | Some (_, Zpos _), _ | None, Zpos _ =>
            let (ib', mca'') := split_memcpy_end chk' mca' iinfo in
            let ib'' := mode_invert_exec chk ib ib' in
            (ib'', mca'')
        | _, _ =>
            let (asrc', adst') := mcpy_addr_to_abarg mca' in
            (Bseq ib (Bmemcpy chk' (adst' :: asrc' :: nil) iinfo), mca')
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

  Definition extract_block (ba: abarg reg) (r': reg) (iinfo: inst_info): iblock :=
    match ba with
    | ABA r => Bop Omove (r :: nil) r' iinfo
    | ABA_indexed r ofs => Bop (Oaddimm ofs) (r :: nil) r' iinfo
    | ABA_addrstack ofs => Bop (Oaddrstack ofs) nil r' iinfo
    end.

  Function mode_invert_ret_noloop (chk: cpychunk) (bbegin bend: iblock) :=
    match cpy_mode chk with
    | Some false => (bend, bbegin)
    | _ => (bbegin, bend)
    end.

  Function mode_init_addr (mode: option bool) (sz: positive) (asrc adst: abarg reg) :=
    match mode with
    | Some false =>
        let asrc' := incr_abarg_reg asrc sz in
        let adst' := incr_abarg_reg adst sz in
        RegOfs asrc' adst'
    | _ => RegOfs asrc adst
    end.

  Definition expanse_iblocks_noloop (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    (* expanse with offsets inside memcpys *)
    let mca := mode_init_addr (cpy_mode chk) (cpy_sz chk) asrc adst in
    let '(bbegin, ochk', mca') := split_memcpy_begin chk mca iinfo in
    let bend :=
      match ochk' with
      | None => Bnop (Some iinfo)
      | Some chk' => fst (split_memcpy_end chk' mca' iinfo)
      end in
    mode_invert_ret_noloop chk bbegin bend.

  Function mode_invert_ret_loop (mode: option bool) (sz: positive) (rsrc rdst: reg)
                                (bsrc bdst binit bbegin bloop bend: iblock) (iinfo: inst_info) :=
    match mode with
    | Some false =>
        let binc := incr_addr_block rsrc rdst sz iinfo in
        let bend := Bseq bsrc (Bseq bdst (Bseq binc (Bseq bend binit))) in
        ((bend, bloop), bbegin)
    | _ =>
        let bbegin := Bseq bsrc (Bseq bdst (Bseq bbegin binit)) in
        ((bbegin, bloop), bend)
    end.

  Definition expanse_iblocks_loop (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    (* expanse loop and pre/post increments *)
    XPBIND ra <- fresh_reg;; XPBIND rsrc <- fresh_reg;; XPBIND rdst <- fresh_reg;;
    XPBIND pc1 <- fresh_pc;; XPBIND pc2 <- fresh_pc;;
    let bsrc := extract_block asrc rsrc iinfo in
    let bdst := extract_block adst rdst iinfo in
    let '(bbegin, ochk', mca) := split_memcpy_begin chk (Incr rsrc rdst) iinfo in
    XPBIND r <-
      match ochk' with
      | None =>
          ret_err (msg "expanse_iblocks: unexpected expansion termination")
      | Some chk' =>
          let binit := split_memcpy_loop_init chk' rsrc ra pc1 iinfo in
          let (bloop, ochk'') := split_memcpy_loop_body chk' rsrc rdst ra pc1 pc2 iinfo in
          match ochk'' with
          | Some chk'' =>
              let bend := fst (split_memcpy_end chk'' mca iinfo) in
              ret (binit, bloop, bend)
          | None => ret (binit, bloop, Bnop (Some iinfo))
          end
      end;;
    let '(binit, bloop, bend) := r in
    ret (mode_invert_ret_loop (cpy_mode chk) (cpy_sz chk) rsrc rdst bsrc bdst binit bbegin bloop bend iinfo).

  Definition expanse_iblocks (chk: cpychunk) (asrc adst: abarg reg) (iinfo: inst_info) :=
    let n := fst (comp_loop_tripcount chk) in
    if Z.leb n (optim_memcpy_expanse_loop_size ())
    then ret (inl (expanse_iblocks_noloop chk asrc adst iinfo))
    else
      XPBIND r <- expanse_iblocks_loop chk asrc adst iinfo;;
      ret (inr r).

  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    match entry ibf with
    | Bseq (Bmemcpy chk (adst :: asrc :: nil) iinfo) nib =>
        XPBIND iblocks <- expanse_iblocks chk asrc adst iinfo;;
        match iblocks with
        | inl (pro, epi) =>
            ret (fun _ => mk_ibinfo (Bseq (Bseq pro epi) nib) (binfo ibf))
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

  Lemma select_split_keeps_mode:
    forall chk1 chk2 sz
    (SELECT: select_split chk1 = (sz, Some chk2)),
    cpy_mode chk1 = cpy_mode chk2.
  Proof.
    intros until sz.
    unfold select_split, split.
    repeat autodestruct; intros; inv SELECT; auto.
  Qed.

  Lemma evalopt_incr_abarg_reg_same: forall ge rs sp m (a: abarg reg) b o n
    (HBA: evalopt_builtin_arg ge (fun r : positive => rs # r) sp m a = Some (Vptr b o)),
    forall m', evalopt_builtin_arg ge (fun r : positive => rs # r) sp m' (incr_abarg_reg a n) =
    Some (Val.add (Vptr b o) (Vint (Int.repr (Z.pos n)))).
  Proof.
    destruct a; intros; subst; simpl in *; inv HBA.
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

  Lemma run_split_memcpy_begin_noloop_forward_ind:
    forall chk asrc adst iinfo (ct: basic_simu_ctx) ochk' bal mca' asrc' adst' rs0 m0 rs1 m1 rs1' bbegin ib'
    (CPIB: split_memcpy_begin' chk (RegOfs asrc adst) iinfo =
           (bbegin, ochk', mca'))
    (HARG: mcpy_addr_to_abarg mca' = (asrc', adst'))
    (EXEC: iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
           Some (out rs1 m1 None))
    (AGREE: agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (HBAL: cpy_bal chk = Some bal /\ fst bal <> 0%Z /\ cpy_bal chk <> None)
    (REST: match ochk' with
           | Some chk' => Bmemcpy chk' (adst' :: asrc' :: nil) iinfo
           | None => Bnop (Some iinfo)
           end = ib')
    (BND: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <=
          [fn_brs (sf ct)]),
    exists rs1': regset,
    iblock_istep_run (cge ct) (csp ct) (Bseq bbegin ib') rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    ((exists chk', ochk' = Some chk' /\
      cpy_mode chk' <> Some false /\
      [iblock_brs (Bmemcpy chk' (adst' :: asrc' :: nil) iinfo)] <= [fn_brs (sf ct)])
     \/ ochk' = None).
  Proof.
    intros until iinfo. remember (RegOfs asrc adst) as mca. revert Heqmca.
    generalize dependent asrc. generalize dependent adst.
    functional induction (split_memcpy_begin' chk mca iinfo);
    intros; inv CPIB;
    try (remember (mode_invert_exec chk ib ib') as minv;
         functional inversion Heqminv; try congruence);
    functional inversion e0; try congruence; subst;
    revert EXEC; simpl; do 3 autodestruct; intros HMEM ASRC ADST ?; inv EXEC.
    1,2:
      exploit memcpy_split_forward; eauto; autodestruct; intros HAT HMEM';
      simpl in *; revert HAT; do 2 autodestruct; intros; subst.
    - eapply IHp; eauto.
      + eapply evalopt_incr_abarg_reg_same in ASRC.
        eapply evalopt_incr_abarg_reg_same in ADST.
        rewrite ASRC, ADST. simpl in *.
        erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite <- HMEM'. eauto.
      + erewrite <- select_split_keeps_mode; eauto.
      + split. eauto. simpl. intuition.
      + destruct adst, asrc; simpl in *; eauto.
    - eapply evalopt_incr_abarg_reg_same in ASRC.
      eapply evalopt_incr_abarg_reg_same in ADST.
      inv HARG. rewrite ASRC, ADST. simpl in *.
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite <- HMEM'. eexists. repeat split.
      left. eexists. split. auto.
      split. erewrite <- select_split_keeps_mode; eauto.
      revert BND. destruct asrc, adst; simpl; lia.
    - exploit memcpy_select_split_None; eauto. intros HAT. inv HARG.
      rewrite <- HAT. simpl. eexists. unfold agree. eauto.
  Qed.

  Lemma run_split_memcpy_begin_noloop_forward:
    forall (ct: basic_simu_ctx) chk ochk' asrc adst asrc' adst' rs0 m0 rs1 m1 bbegin ib' iinfo
    (CPIB: split_memcpy_begin chk (RegOfs asrc adst) iinfo =
           (bbegin, ochk', RegOfs asrc' adst'))
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
           Some (out rs1 m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (REST: match ochk' with
           | Some chk' => Bmemcpy chk' (adst' :: asrc' :: nil) iinfo
           | None => Bnop (Some iinfo)
           end = ib')
    (BND: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <=
          [fn_brs (sf ct)]),
    exists rs1': regset,
    iblock_istep_run (cge ct) (csp ct) (Bseq bbegin ib') rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    ((exists chk', ochk' = Some chk' /\
      cpy_mode chk' <> Some false /\
      [iblock_brs (Bmemcpy chk' (adst' :: asrc' :: nil) iinfo)] <= [fn_brs (sf ct)])
     \/ ochk' = None).
  Proof.
    intros. destruct EXEC as (rs1' & EXEC & AGREE).
    functional inversion CPIB; subst.
    1,2: eexists; repeat split; simpl in *; eauto.
    - assert (exists bal, cpy_bal chk = Some bal /\ fst bal <> 0%Z /\ cpy_bal chk <> None) as (bal & HBAL).
      { revert H1. autodestruct; try destruct 2. eexists.
        destruct p, z; eauto; simpl; intuition. }
      eapply run_split_memcpy_begin_noloop_forward_ind; eauto.
  Qed.

  Lemma split_memcpy_begin_regofs:
    forall chk asrc adst iinfo, exists asrc' adst',
    snd (split_memcpy_begin chk (RegOfs asrc adst) iinfo) = RegOfs asrc' adst'.
  Proof.
    intros.
    remember (split_memcpy_begin chk (RegOfs asrc adst) iinfo) as spl.
    functional inversion Heqspl; subst; try (repeat eexists; fail). clear Heqspl H0.
    remember (RegOfs asrc adst) as mca. generalize dependent asrc. generalize dependent adst.
    functional induction (split_memcpy_begin' chk mca iinfo); intros;
    functional inversion e0; subst; simpl in *; inv H; try (repeat eexists; fail);
    exploit IHp; eauto; intros (asrc' & adst' & H); repeat eexists; rewrite <- H, e3; auto.
  Qed.

  Lemma run_split_memcpy_end_noloop_forward:
    forall chk asrc adst iinfo (ct: basic_simu_ctx) rs0 m0 rs1 m1 bend
    (CPIB: fst (split_memcpy_end chk (RegOfs asrc adst) iinfo) = bend)
    (EXEC: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (adst :: asrc :: nil) iinfo) rs0 m0 =
           Some (out rs1 m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (BND: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <=
          [fn_brs (sf ct)]),
    exists rs1': regset,
    iblock_istep_run (cge ct) (csp ct) bend rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros until iinfo. remember (RegOfs asrc adst) as mca. revert Heqmca.
    generalize dependent asrc. generalize dependent adst.
    functional induction (split_memcpy_end chk mca iinfo);
    intros; inv CPIB;
    try (remember (mode_invert_exec chk ib ib') as minv;
         functional inversion Heqminv; try congruence);
    functional inversion e0; try congruence; subst;
    destruct EXEC as (rs1' & EXEC & AGREE'); revert EXEC;
    simpl; do 3 autodestruct; intros HMEM ASRC ADST ?; inv EXEC.
    1-3:
      exploit memcpy_split_forward; eauto; autodestruct; intros HAT HMEM';
      simpl in *; revert HAT; do 2 autodestruct; intros; subst.
    1,2:
      eapply IHp; eauto;
      try (rewrite e4; auto);
      try (erewrite <- select_split_keeps_mode; eauto);
      try (destruct adst, asrc; simpl in *; eauto; fail);
      eapply evalopt_incr_abarg_reg_same in ASRC;
      eapply evalopt_incr_abarg_reg_same in ADST;
      rewrite ASRC, ADST; simpl in *;
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      rewrite <- HMEM'; eauto.
    - eapply evalopt_incr_abarg_reg_same in ASRC.
      eapply evalopt_incr_abarg_reg_same in ADST.
      inv e4. rewrite ASRC, ADST. simpl in *.
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite <- HMEM'. repeat eexists.
    - exploit memcpy_select_split_None; eauto. intros HAT.
      rewrite <- HAT. repeat eexists.
  Qed.

  Lemma run_expanse_iblocks_noloop: forall (ct: basic_simu_ctx) chk asrc adst ib2 rs0 rs0' m0 rs1 m1 rs2 m2 fin pro epi iinfo
    (CPIB: expanse_iblocks_noloop chk asrc adst iinfo = (pro, epi))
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
    xp_istep ct (Bseq (Bseq pro epi) ib2) rs0' m0 rs1' m1 fin /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    (* clarify CPIB *)
    intros.
    revert CPIB. unfold expanse_iblocks_noloop.
    destruct (split_memcpy_begin _ _ _) as [[bbegin ochk'] mca'] eqn:CPIB'. intros.

    (* getting rid of sge in EXEC1 *)
    eapply iblock_step_preserv in EXEC1; eauto.
    destruct EXEC1 as (rs2' & EXEC1 & AGREE1).

    (* destruct mode *)
    remember (mode_init_addr (cpy_mode chk) (cpy_sz chk) asrc adst).
    functional inversion CPIB; functional inversion Heqm; subst;
    try assert (cpy_mode chk <> Some false) as HMODE by
    (destruct (cpy_mode chk) as [[]|]; congruence);
    try congruence; clear Heqm CPIB.

    (* backward *)
    - admit.

    (* forward *)
    - clear H2 H4.
      exploit split_memcpy_begin_regofs; rewrite CPIB'; simpl; intros (asrc' & adst' & ?); subst.
      exploit run_split_memcpy_begin_noloop_forward; eauto.
      { eexists. rewrite EXEC1. repeat eexists. }
      intros (rs2'' & EXEC3 & AGREE3 & HPOST).
      destruct ochk' as [chk'|];
      eapply iblock_istep_run_equiv in EXEC3; inv EXEC3;
      eapply iblock_istep_run_equiv in EXEC0.

      (* expansion continues after prologue *)
      + eapply iblock_istep_run_equiv in EXEC4.
        destruct HPOST as [[chk'' [? [HMODE' BND']]]|?]; try congruence. inv H.
        remember (fst (split_memcpy_end chk'' (RegOfs asrc' adst') iinfo)) as bend. symmetry in Heqbend.
        exploit run_split_memcpy_end_noloop_forward; eauto.
        { eexists. rewrite EXEC4. unfold agree. eauto. }
        intros (rs2''' & EXEC5 & AGREE5).

        (* getting rid of sge in EXEC2 *)
        assert (agree [fn_brs (sf ct)] rs2 rs2''') as AGREE15.
        { unfold agree. intros. rewrite AGREE1. rewrite AGREE3. all: auto. }
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs1' & EXEC2 & AGREE2).

        (* insert steps in run *)
        eexists. split. constructor. simpl.
        rewrite EXEC0. simpl.
        rewrite EXEC5. simpl.
        eauto. auto.

      (* expansion stops after prologue *)
      + inv EXEC4.

        (* getting rid of sge in EXEC2 *)
        assert (agree [fn_brs (sf ct)] rs2 rs2'') as AGREE13.
        { unfold agree. intros. rewrite AGREE1; auto. }
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs1' & EXEC2 & AGREE2).

        (* insert steps in run *)
        eexists. split. constructor. simpl.
        rewrite EXEC0. simpl.
        eauto. auto.

    Unshelve.
    all: apply dummy_block_classification.
  Admitted.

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
    (AGREE: agree [fn_brs (sf ct)] rs0 rs0')
    (BND1: [iblock_brs (Bmemcpy chk (adst :: asrc :: nil) iinfo)] <= [fn_brs (sf ct)])
    (BND2: [iblock_brs ib2] <= [fn_brs (sf ct)]),
    exists rs1' : regset,
    xp_istep ct pro rs0' m0 rs1' m1 fin /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
  Admitted.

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
    revert XPrun. autodestruct; intros _ ?; monadInv XPrun.

    (* expanse no loops *)
    - destruct (expanse_iblocks_noloop _ _ _ _) as [pro epi] eqn:HEXP. monadInv EQ0.
      eapply run_expanse_iblocks_noloop; eauto.

    (* expanse with loop *)
    - destruct x1 as [[pro loop] epi]. monadInv EQ0.
      eapply run_expanse_iblocks_loop; eauto.

    Unshelve.
    all: apply dummy_block_classification.
  Qed.

End BTL_MemcpyExpansion.
