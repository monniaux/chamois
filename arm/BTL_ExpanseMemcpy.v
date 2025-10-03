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

  Fixpoint split_memcpy_loop_pro_fw' (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option (iblock * option cpychunk) :=
    let (asz, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        match cpy_bal chk' with
        | None => None (* should never occur *)
        | Some (ofs, _) =>
            if (ofs =? 0)%Z then
              Some (Bseq (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo)
                   (post_incr_block r1 r2 (Int.repr (Zpos asz)) iinfo), Some chk')
            else
              SOME ret <- split_memcpy_loop_pro_fw' fuel chk' r1 r2 iinfo IN
              let (ib', chk'') := ret in
              Some (Bseq (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo)
                   (Bseq (post_incr_block r1 r2 (Int.repr (Zpos asz)) iinfo)
                   ib'), chk'')
        end
    | None, _ => Some (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo, None)
    | _, _ => None
    end.

  Definition split_memcpy_loop_pro_fw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option (iblock * option cpychunk) :=
    match cpy_bal chk with
    | None => Some (Bnop None, Some chk)
    | Some (ofs, _) =>
        if (ofs =? 0)%Z
        then Some (Bnop None, Some chk)
        else split_memcpy_loop_pro_fw' fuel chk r1 r2 iinfo
    end.

  Fixpoint split_memcpy_loop_epi_bw' (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option (iblock * option cpychunk) :=
    let (asz, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        match cpy_bal chk' with
        | None => None (* should never occur *)
        | Some (ofs, _) =>
            if (ofs =? 0)%Z then
              Some (Bseq (post_decr_block r1 r2 (Int.repr (Zpos asz)) iinfo)
                   (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo), Some chk')
            else
              SOME ret <- split_memcpy_loop_epi_bw' fuel chk' r1 r2 iinfo IN
              let (ib', chk'') := ret in
              Some (Bseq ib'
                   (Bseq (post_decr_block r1 r2 (Int.repr (Zpos asz)) iinfo)
                   (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo)), chk'')
        end
    | None, _ =>
        Some (Bseq (post_decr_block r1 r2 (Int.repr (Zpos asz)) iinfo)
             (Bmemcpy (atomic asz) (ABA r1 :: ABA r2 :: nil) iinfo), None)
    | _, _ => None
  end.

  Definition split_memcpy_loop_epi_bw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option (iblock * option cpychunk) :=
    match cpy_bal chk with
    | None => Some (Bnop None, Some chk)
    | Some (ofs, _) =>
        if (ofs =? 0)%Z
        then Some (Bnop None, Some chk)
        else split_memcpy_loop_epi_bw' fuel chk r1 r2 iinfo
    end.

  Fixpoint consume_chk_loop_body (ochk: option cpychunk) (n: nat): option cpychunk :=
    match ochk, n with
    | Some chk, S n =>
        let (_, ochk') := select_split chk in
        consume_chk_loop_body ochk' n
    | Some chk, O => Some chk
    | _, _ => None
    end.

  Definition comp_loop_tripcount (chk: cpychunk) :=
    (* compute loop stop condition *)
    let bal :=
      match cpy_bal chk with
      | Some (_, bal) => bal
      | None => cpy_al chk
      end in
    let (n, r) := Z.div_eucl (Zpos (cpy_sz chk)) bal in
    ((n, r), bal).

  Definition split_memcpy_loop_init_fw (chk: cpychunk) (r1 ra: reg) (pc1: positive) (iinfo: inst_info): iblock :=
    let (div, bal) := comp_loop_tripcount chk in
    (Bseq (Bop (Oaddimm (Int.repr (fst div * bal))) (r1 :: nil) ra iinfo)
    (BF (Bgoto pc1) iinfo)).

  (* ra contains the address of the last read-address of the copy loop (computed in init) *)
  Definition split_memcpy_loop_body_fw (chk: cpychunk) (r1 r2 ra: reg) (pc1 pc2: positive) (iinfo: inst_info): iblock * option cpychunk :=
    let (n, bal) := comp_loop_tripcount chk in
    let chk' := consume_chk_loop_body (Some chk) (Z.to_nat (fst n)) in
    (Bseq (Bmemcpy (atomic (Z.to_pos bal)) (ABA r1 :: ABA r2 :: nil) iinfo)
    (Bseq (post_incr_block r1 r2 (Int.repr bal) iinfo)
    (Bcond (Ccompu Ceq) (r1 :: ra :: nil) (BF (Bgoto pc2) iinfo) (BF (Bgoto pc1) iinfo) iinfo)), chk').

  Definition split_memcpy_loop_init_bw (chk: cpychunk) (r1 ra: reg) (pc1: positive) (iinfo: inst_info): iblock :=
    let (div, bal) := comp_loop_tripcount chk in
    (Bseq (Bop (Oaddimm (Int.repr (-fst div * bal))) (r1 :: nil) ra iinfo)
    (BF (Bgoto pc1) iinfo)).

  (* ra contains the address of the last read-address of the copy loop (computed before) *)
  Definition split_memcpy_loop_body_bw (chk: cpychunk) (r1 r2 ra: reg) (pc1 pc2: positive) (iinfo: inst_info): (iblock * option cpychunk) :=
    let (n, bal) := comp_loop_tripcount chk in
    let chk' := consume_chk_loop_body (Some chk) (Z.to_nat (fst n)) in
    (Bseq (post_decr_block r1 r2 (Int.repr bal) iinfo)
    (Bseq (Bmemcpy (atomic (Z.to_pos bal)) (ABA r1 :: ABA r2 :: nil) iinfo)
    (Bcond (Ccomp Ceq) (ra :: r1 :: nil) (BF (Bgoto pc2) iinfo) (BF (Bgoto pc1) iinfo) iinfo)), chk').

  Fixpoint split_memcpy_loop_epi_fw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option iblock :=
    let (al, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        SOME ib' <- split_memcpy_loop_epi_fw fuel chk' r1 r2 iinfo IN
        Some (Bseq (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)
             (Bseq (post_incr_block r1 r2 (Int.repr (Zpos al)) iinfo) ib'))
    | None, _ => Some (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)
    | _, _ => None
    end.

  Fixpoint split_memcpy_loop_pro_bw (fuel: nat) (chk: cpychunk) (r1 r2: reg) (iinfo: inst_info): option iblock :=
    let (al, ochk) := select_split chk in
    match ochk, fuel with
    | Some chk', S fuel =>
        SOME ib' <- split_memcpy_loop_pro_bw fuel chk' r1 r2 iinfo IN
        Some (Bseq ib'
             (Bseq (post_decr_block r1 r2 (Int.repr (Zpos al)) iinfo)
             (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo)))
    | None, _ =>
        Some (Bseq (post_decr_block r1 r2 (Int.repr (Zpos al)) iinfo)
             (Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo))
    | _, _ => None
    end.

  Definition expanse_iblocks_forward (fuel: nat) (chk: cpychunk) (r1 r2 ra: reg) (pc1 pc2: positive) (iinfo: inst_info) :=
    (* forward prologue *)
    SOME pro <- split_memcpy_loop_pro_fw fuel chk r1 r2 iinfo IN
    let (pro, ochk') := pro in
    match ochk' with
    | None => Some (inl (pro, Bnop None))
    | Some chk' =>
        let div := fst (comp_loop_tripcount chk') in
        (* decide whether we expanse a loop (forward) *)
        if Z.leb (fst div) (optim_memcpy_expanse_loop ())
        then
          (* expanse the rest as epilogue *)
          SOME epi <- split_memcpy_loop_epi_fw fuel chk' r1 r2 iinfo IN
          Some (inl (pro, epi))
        else
          (* expanse loop (forward) *)
          let init := split_memcpy_loop_init_fw chk' r1 ra pc1 iinfo in
          let (loop, ochk'') := split_memcpy_loop_body_fw chk' r1 r2 ra pc1 pc2 iinfo in
          match ochk'' with
          | Some chk'' =>
              SOME epi <- split_memcpy_loop_epi_fw fuel chk'' r1 r2 iinfo IN
              Some (inr (pro, init, loop, epi))
          | None =>
              Some (inr (pro, init, loop, Bnop None))
          end
    end.

  Definition expanse_iblocks_backward (fuel: nat) (chk: cpychunk) (r1 r2 ra: reg) (pc1 pc2: positive) (iinfo: inst_info) :=
    (* backward epilogue *)
    let inc := post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo in
    SOME epi <- split_memcpy_loop_epi_bw fuel chk r1 r2 iinfo IN
    let (epi, ochk') := epi in
    match ochk' with
    | None =>
        Some (inl (inc, epi))
    | Some chk' =>
        let div := fst (comp_loop_tripcount chk') in
        (* decide whether we expanse a loop (backward) *)
        if Z.leb (fst div) (optim_memcpy_expanse_loop ())
        then
          (* expanse the rest as prologue *)
          SOME pro <- split_memcpy_loop_pro_bw fuel chk' r1 r2 iinfo IN
          Some (inl (Bseq inc pro, epi))
        else
          (* expanse loop (backward) *)
          let init := split_memcpy_loop_init_bw chk' r1 ra pc1 iinfo in
          let (loop, ochk'') := split_memcpy_loop_body_bw chk' r1 r2 ra pc1 pc2 iinfo in
          match ochk'' with
          | Some chk'' =>
              SOME pro <- split_memcpy_loop_pro_bw fuel chk'' r1 r2 iinfo IN
              Some (inr (Bseq inc pro, init, loop, epi))
          | None =>
              Some (inr (inc, init, loop, epi))
          end
    end.

  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    match entry ibf with
    | Bseq (Bmemcpy chk (a1 :: a2 :: nil) iinfo) nib =>
        (* creating new resources for expansion *)
        XPBIND (r1, b1) <- extract_offset a1 iinfo;;
        XPBIND (r2, b2) <- extract_offset a2 iinfo;;
        XPBIND ra <- fresh_reg;;
        XPBIND pc1 <- fresh_pc;;
        XPBIND pc2 <- fresh_pc;;

        (* fuel computation *)
        let fuel := comp_fuel chk in
        let iblocks :=
          match cpy_mode chk with
          | Some false => (* backward *)
              (*
              expanse_iblocks_backward fuel chk r1 r2 ra pc1 pc2 iinfo
               *)
              None
          | _ => (* forward *)
              expanse_iblocks_forward fuel chk r1 r2 ra pc1 pc2 iinfo
          end in

        (* return expansed code (loop or not) *)
        match iblocks with
        | Some (inl (pro, epi)) =>
            ret (fun _ => mk_ibinfo (Bseq (Bseq b1 b2) (Bseq (Bseq pro epi) nib)) (binfo ibf))
        | Some (inr (pro, init, loop, epi)) =>
            (* FIXME: use match instead *)
            ret (fun i =>
              if i =? 2 then mk_ibinfo loop (binfo ibf) else
              if i =? 3 then mk_ibinfo (Bseq epi nib) (binfo ibf) else
              mk_ibinfo (Bseq (Bseq b1 b2) (Bseq pro init)) (binfo ibf))
        | _ => ret (fun _ => ibf)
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

  Lemma memcpy_run_convert:
    forall chk b1 i1 b2 i2 m,
    memcpy chk (bmal_of (Mem.block_align m) b1 b2) b1 (Ptrofs.unsigned i1) b2 (Ptrofs.unsigned i2) m m =
    memcpy_run chk (Vptr b1 i1 :: Vptr b2 i2 :: nil) m.
  Proof.
    auto.
  Qed.

  Lemma val_ptr_add_convert:
    forall b i v,
    Vptr b (Ptrofs.add i (Ptrofs.repr v)) =
    Val.add (Vptr b i) (Vint (Int.repr v)).
  Proof.
    intros. simpl.
    erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
  Qed.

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

  Lemma split_memcpy_loop_pro_fw_end_exp:
    forall fuel chk r1 r2 iinfo ib
    (HSPLF: split_memcpy_loop_pro_fw' fuel chk r1 r2 iinfo = Some (ib, None)),
    exists chk' asz, select_split chk' = (asz, None).
  Proof.
    induction fuel.
    - intros. simpl in HSPLF. destruct (select_split _) as [asz ochk] eqn:HSPL.
      destruct ochk; try congruence. inv HSPLF.
      eexists. eauto.
    - intros. simpl in HSPLF. destruct (select_split _) as [asz ochk] eqn:HSPL.
      destruct ochk as [chk'|].
      + destruct (cpy_bal chk') as [bal|]; try congruence.
        destruct bal as [ofs _].
        destruct (ofs =? 0)%Z.
        * inv HSPLF.
        * revert HSPLF. autodestruct. destruct p as (ib' & ?). intros.
          inv HSPLF. eapply IHfuel. eauto.
      + inv HSPLF. repeat eexists. eauto.
  Qed.

  Lemma run_split_memcpy_loop_pro_fw:
    forall fuel chk ochk' (ct: basic_simu_ctx) rs rs1 m m' r1 r2 iinfo ib ib'
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (CPIB: split_memcpy_loop_pro_fw fuel chk r1 r2 iinfo = Some (ib, ochk'))
    (REST: match ochk' with
           | Some chk' => Bseq ib (Bmemcpy chk' (ABA r1 :: ABA r2 :: nil) iinfo)
           | None => ib
           end = ib')
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib' rs m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    ((exists chk' ofs bal,
      ochk' = Some chk' /\
      cpy_bal chk' = Some (ofs, bal) /\
      (ofs =? 0)%Z = true /\
      (bal <= Zpos (cpy_sz chk'))%Z /\
      cpy_mode chk' = cpy_mode chk) \/
     (ochk' = Some chk /\ cpy_bal chk = None /\ (cpy_al chk <= Zpos (cpy_sz chk))%Z) \/
     (exists chk' asz, ochk' = None /\ select_split chk' = (asz, None))).
  Proof.
    induction fuel.
    - intros. destruct IBIS as (rs1' & IBIS & AGREE').
      unfold split_memcpy_loop_pro_fw in CPIB. simpl in CPIB.
      revert CPIB. destruct cpy_bal as [[ofs bal]|] eqn:HBAL.
      + destruct (ofs =? 0)%Z eqn:HOFS.
        * intros. inv CPIB.
          revert IBIS. simpl. do 3 autodestruct.
          eexists. do 2 try split; eauto.
          left. repeat eexists; eauto.
          revert EQ. unfold memcpy. autodestruct.
          intros OK _. apply Decidable_sound in OK.
          rewrite Z.eqb_eq in HOFS. subst.
          exploit select_split_bal_sz; eauto.
          destruct (select_split _) as [sz [chk' |]] eqn:HSPL; simpl; intros HSZ.
          -- exploit memcpy_args_ok_split; eauto. lia.
          -- exploit select_split_None; eauto. lia.
        * destruct (select_split _) as [asz ochk''] eqn:HSPL, ochk''; try congruence.
          intros. inv CPIB.
          revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
          rewrite memcpy_run_convert in EQ.
          exploit memcpy_select_split_None; eauto. simpl. intros.
          rewrite <- H.
          eexists. do 2 try split; eauto.
          do 2 right. repeat eexists. eauto.
      + intros. inv CPIB.
        revert IBIS. simpl. do 3 autodestruct.
        eexists. do 2 try split; eauto.
        right. left. repeat eexists; eauto.
        revert EQ. unfold memcpy. autodestruct.
        intros OK _. apply Decidable_sound in OK.
        exploit select_split_nobal_sz; eauto.
        destruct (select_split _) as [sz [chk' |]] eqn:HSPL; simpl; intros HSZ.
        * exploit memcpy_args_ok_split; eauto. lia.
        * exploit select_split_None; eauto. lia.
    - intros. destruct IBIS as (rs1' & IBIS & AGREE').
      unfold split_memcpy_loop_pro_fw in CPIB. simpl in CPIB.
      revert CPIB. destruct cpy_bal as [[ofs bal]|] eqn:HBAL.
      + destruct (ofs =? 0)%Z eqn:HOFS.
        * intros. inv CPIB.
          revert IBIS. simpl. do 3 autodestruct. intros.
          eexists. do 2 try split; eauto.
          left. repeat eexists; eauto.
          revert EQ. unfold memcpy. autodestruct.
          intros OK _. apply Decidable_sound in OK.
          rewrite Z.eqb_eq in HOFS. subst.
          exploit select_split_bal_sz; eauto.
          destruct (select_split _) as [sz [chk' |]] eqn:HSPL; simpl; intros HSZ.
          -- exploit memcpy_args_ok_split; eauto. lia.
          -- exploit select_split_None; eauto. lia.
        * destruct (select_split _) as [asz ochk''] eqn:HSPL, ochk'' as [chk''|].
          -- destruct (cpy_bal chk'') as [[ofs' bal']|] eqn:HBAL'; try congruence.
             destruct (ofs' =? 0)%Z eqn:HOFS'.
             ++ intros. inv CPIB.
                revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
                rewrite memcpy_run_convert in EQ.
                exploit memcpy_split_forward; eauto.
                simpl. autodestruct. intros. simpl.
                repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                rewrite EQ0, EQ1. simpl.
                erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                rewrite <- H.
                eexists. split. auto. split.
                unfold agree. intros. rewrite !PMap.gso; auto; lia.
                left. repeat eexists; eauto;
                try (apply select_split_keeps_mode in HSPL; inv HSPL; auto).
                revert H. unfold memcpy. autodestruct.
                intros OK _. apply Decidable_sound in OK.
                rewrite Z.eqb_eq in HOFS'. subst.
                exploit select_split_bal_sz; eauto.
                destruct (select_split chk'') as [sz [chk' |]] eqn:HSPL'; simpl; intros HSZ.
                ** exploit memcpy_args_ok_split; eauto. lia.
                ** exploit select_split_None; eauto. lia.
           ++ autodestruct. destruct p as [ib'' ?]. intros.
               inv CPIB. destruct ochk' as [chk'''|].
               ** revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
                  rewrite memcpy_run_convert in EQ0.
                  exploit memcpy_split_forward; eauto.
                  simpl. autodestruct. simpl. intros.
                  repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                  rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  generalize HSPL. intros HMODE'.
                  apply select_split_keeps_mode in HMODE'.
                  rewrite HMODE' in HMODE.
                  exploit IHfuel; eauto. simpl.
                  assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz))))
                                # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos asz))))) # r1 =
                          Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz)))).
                  { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
                  rewrite H0. rewrite PMap.gss.
                  rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  rewrite <- H.
                  eexists. split. auto.
                  unfold agree. intros. rewrite !PMap.gso; eauto; lia.
                  unfold split_memcpy_loop_pro_fw. rewrite HBAL', HOFS'. eauto.
                  simpl. rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  intros. destruct H0 as (rs1'' & IBIS'' & AGREE'' & POST).
                  eexists. split. eauto.
                  split. unfold agree. intros. rewrite AGREE'; auto.
                  destruct POST as [?|[(_ & ? & _)|(_ & _ & ? & _)]]; try congruence.
                  rewrite <- HMODE' in H0. intuition.
               ** revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
                  rewrite memcpy_run_convert in EQ0.
                  exploit memcpy_split_forward; eauto.
                  simpl. autodestruct. simpl. intros.
                  repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                  rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  assert (cpy_mode chk'' <> Some false) as HMODE'.
                  { apply select_split_keeps_mode in HSPL. inv HSPL. auto. }
                  exploit IHfuel; try apply HMODE'; eauto. simpl.
                  assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz))))
                                # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos asz))))) # r1 =
                          Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz)))).
                  { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
                  rewrite H0. rewrite PMap.gss.
                  rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  rewrite <- H.
                  eexists. split. auto.
                  unfold agree. intros. rewrite !PMap.gso; eauto; lia.
                  unfold split_memcpy_loop_pro_fw. rewrite HBAL', HOFS'. eauto.
                  simpl.
                  rewrite EQ1, EQ2. simpl.
                  erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                  intros. destruct H0 as (rs1'' & IBIS'' & AGREE'' & POST).
                  eexists. split. eauto.
                  split. unfold agree. intros. rewrite AGREE'; auto.
                  destruct POST as [(? & _ & _ & ? & _)|[(? & ? & _)|?]]; try congruence.
                  exploit split_memcpy_loop_pro_fw_end_exp; eauto.
          -- intros. inv CPIB.
             revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
             rewrite memcpy_run_convert in EQ.
             exploit memcpy_select_split_None; eauto. simpl. intros.
             rewrite <- H.
             eexists. do 2 try split; eauto.
             do 2 right. repeat eexists. eauto.
      + intros. inv CPIB.
        revert IBIS. simpl. do 3 autodestruct.
        eexists. do 2 try split; eauto.
        right. left. repeat eexists; auto.
        revert EQ. unfold memcpy. autodestruct.
        intros OK _. apply Decidable_sound in OK.
        exploit select_split_nobal_sz; eauto.
        destruct (select_split _) as [sz [chk' |]] eqn:HSPL; simpl; intros HSZ.
        * exploit memcpy_args_ok_split; eauto. lia.
        * exploit select_split_None; eauto. lia.
  Qed.

  Lemma run_split_memcpy_loop_epi_fw:
    forall fuel chk (ct: basic_simu_ctx) rs rs1 m m' r1 r2 iinfo ib
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (CPIB: split_memcpy_loop_epi_fw fuel chk r1 r2 iinfo = Some ib)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib rs m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    induction fuel; intros;
    destruct IBIS as (rs1' & IBIS & AGREE); simpl in CPIB;
    destruct (select_split _) as [asz ochk'] eqn:HSPL, ochk' as [chk'|];
    try congruence.
    2: {
      revert CPIB. autodestruct. rename i into epi. intros. inv CPIB.
      revert IBIS. simpl. do 3 autodestruct. intros. inv IBIS.
      rewrite memcpy_run_convert in EQ0.
      exploit memcpy_split_forward; eauto. simpl.
      autodestruct. intros. simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite EQ1, EQ2. simpl.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      assert (cpy_mode chk' <> Some false) as HMODE'.
      { apply select_split_keeps_mode in HSPL. inv HSPL. auto. }
      eapply IHfuel; eauto.
      simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite <- H.
      eexists. split. auto.
      unfold agree. intros. rewrite !PMap.gso; auto; lia. }
    all:
      inv CPIB; revert IBIS; simpl; do 3 autodestruct; intros; inv IBIS;
      rewrite memcpy_run_convert in EQ;
      exploit memcpy_select_split_None; eauto; simpl; intros;
      rewrite <- H;
      eexists; split; auto.
  Qed.

  Lemma cmpu_ptr_fw_valid_pointer:
    forall n sz1 sz2 i1 b1 m
    (PERM: Mem.range_perm m b1 (Ptrofs.unsigned i1) (Ptrofs.unsigned i1 + Zpos sz1) Cur Writable)
    (HP: (Ptrofs.unsigned i1 + Zpos sz1 <= Ptrofs.max_unsigned)%Z)
    (HS: (Zpos sz2 <= Zpos sz1 <= Ptrofs.max_unsigned)%Z)
    (HN: (0 < n <= Zpos sz2)%Z),
    Val.cmpu_bool (Mem.valid_pointer m) Ceq
      (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr n)))
      (Vptr b1 (Ptrofs.add i1 (Ptrofs.repr (Zpos sz2)))) = Some (n =? Zpos sz2)%Z.
  Proof.
    intros.
    simpl. rewrite peq_true.
    autodestruct; intros HPTR.
    - f_equal.
      rewrite !(Ptrofs.add_commut i1).
      rewrite Ptrofs.translate_eq.
      destruct (n =? Zpos sz2)%Z eqn:HEQ.
      + rewrite Z.eqb_eq in HEQ. inv HEQ.
        rewrite Ptrofs.eq_true. auto.
      + rewrite Z.eqb_neq in HEQ.
        unfold Ptrofs.eq. rewrite !Ptrofs.unsigned_repr; try lia.
        rewrite zeq_false; auto.
    - set (ofs := fun n => (Ptrofs.unsigned (Ptrofs.add i1 (Ptrofs.repr n)) - 1)%Z).
      assert (forall x,
        (0 < x <= Zpos sz1)%Z ->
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
      [ specialize GENPERM with n | specialize GENPERM with (Zpos sz2) ];
      rewrite <- Mem.valid_pointer_nonempty_perm in GENPERM;
      rewrite GENPERM in HPTR; lia.
  Qed.

  Lemma comp_loop_tripcount_specs:
    forall chk bmal n r asz bdst odst bsrc osrc
    (OK: memcpy_args_ok chk bmal bdst odst bsrc osrc)
    (BAL: cpy_bal chk = Some (0, asz)%Z \/ cpy_bal chk = None)
    (HSZ: (asz <= Zpos (cpy_sz chk))%Z)
    (HN: ((n, r), asz) = comp_loop_tripcount chk),
    (0 < n <= (Zpos (cpy_sz chk)))%Z.
  Proof.
    intros.
    destruct BAL as [BAL|BAL];
    [ exploit select_split_bal_sz
    | exploit select_split_nobal_sz ]; eauto;
    intros HBAL; revert HN; unfold comp_loop_tripcount;
    destruct (Z.div_eucl _ _) eqn:EUCL;
    rewrite BAL in *; intros;
    symmetry in HN; inv HN;
    generalize dependent chk; intros chk;
    [ set (asz := Z.pos (fst (select_split chk)))
    | set (asz := cpy_al chk) ]; intros;
    assert (asz / asz <= Z.pos (cpy_sz chk) / asz)%Z as HSZ' by (apply Z_div_le; lia);
    rewrite Z_div_same in HSZ'; try lia;
    assert (n = Zpos (cpy_sz chk) / asz) as DIV by (unfold Z.div; rewrite EUCL; auto);
    exploit Z.div_eucl_eq; try rewrite EUCL; try lia;
    intros MUL; rewrite MUL, DIV; split; try lia;
    assert (0 <= r)%Z as RPOS by
      (subst asz; simpl in EUCL;
       destruct (cpy_al chk); try lia;
       exploit Z.pos_div_eucl_bound; try rewrite EUCL;
       simpl; lia);
    set (d := Z.pos (cpy_sz chk) / asz);
    assert (d <= d * asz)%Z by (apply Z.le_mul_diag_r; lia);
    lia.
  Qed.

  Lemma run_split_memcpy_loop_body_fw_bal_body:
    forall n bal r chk chk' ochk' (ct: basic_simu_ctx) rs rs2 m m' r1 r2 ra pc1 pc2 iinfo ib1 ib2
    (IBIS: exists rs2',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m = Some (out rs2' m' None) /\
           agree [fn_brs (sf ct)] rs2 rs2')
    (HMODE: cpy_mode chk <> Some false)
    (HBAL: cpy_bal chk = Some (0%Z, bal) \/ (cpy_bal chk = None /\ cpy_al chk = bal))
    (HN: ((n, r), bal) = comp_loop_tripcount chk)
    (HNSPEC: (0 < n <= (Zpos (cpy_sz chk)))%Z)
    (CPIB1: split_memcpy_loop_body_fw chk r1 r2 ra pc1 pc2 iinfo = (ib1, ochk'))
    (CPIB2: (ochk' = Some chk' /\ ib2 = Bmemcpy chk' (ABA r1 :: ABA r2 :: nil) iinfo) \/
            (ochk' = None /\ ib2 = Bnop None))
    (CXP: entry (cxp ct 2) = ib1)
    (BND1: cn' ct = cn ct + 2 /\ pc1 = cn ct /\ pc2 = cn ct + 1)
    (BND2: [fn_brs (sf ct)] <= r1 /\ r1 < r2 /\ r2 < ra),
    exists rs1' m0,
    xp_istep ct ib1 rs # ra <- (Val.add rs # r1 (Vint (Int.repr (n * bal)))) m rs1' m0 (Bgoto pc2) /\
    exists rs2',
    iblock_istep_run (cge ct) (csp ct) ib2 rs1' m0 = Some (out rs2' m' None) /\
    agree [fn_brs (sf ct)] rs2 rs2' /\
    ((ochk' = Some chk' -> cpy_mode chk' = cpy_mode chk) \/ ochk' = None).
  Proof.
    destruct n; try lia.
    pattern p. apply Pos.peano_ind.
    - intros.
      revert CPIB1. unfold split_memcpy_loop_body_fw. rewrite <- HN. intros.
      inv CPIB1.
      destruct IBIS as (rs2' & IBIS & AGREE).
      revert IBIS. simpl. do 3 autodestruct. intros HMEM RS2 RS1 IBIS. inv IBIS.
      generalize HMEM. unfold memcpy in HMEM. revert HMEM. autodestruct.
      intros OK HMOVE. apply Decidable_sound in OK.
      exploit select_split_sz; eauto.
      intros. subst. simpl.
      destruct (select_split _) as [asz ochk'] eqn:HSPL. unfold fst in *.
      rewrite memcpy_run_convert in HMEM.
      (* i + cpy_sz chk bounds *)
      intros. generalize HMOVE. apply memmove_max_size in HMOVE. revert HMOVE.
      rewrite <- Z.le_add_le_sub_l. rewrite Z.add_comm. rewrite Z.le_add_le_sub_l.
      rewrite Z.max_lub_iff. intros [_ CPBND] ?. apply Z.le_add_le_sub_l in CPBND.
      (* necessary 0 <= i *)
      assert (0 <= Ptrofs.unsigned i)%Z as HI.
      { exploit Ptrofs.unsigned_range_2. intros [? _]. eauto. }
      (* setting hypothsesis about division [chk] *)
      destruct ochk' as [chk''|].
      + exploit memcpy_split_forward; eauto.
        simpl. autodestruct. intros HAT HMEM'.
        exploit memcpy_args_ok_split; eauto. intros (OK1 & HSZ & OK2).
        do 2 eexists. split.
        constructor. simpl.
        rewrite !PMap.gso; try lia.
        rewrite RS1, RS2, HAT. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2. unfold Val.add, Archi.ptr64.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        (* range perm *)
        generalize HAT. unfold memcpy.
        autodestruct. intros _ HatMOVE.
        apply memmove_range_perm in HMOVE. destruct HMOVE as [_ HPERM].
        rewrite memmove_range_perm_preserv in HPERM; try apply HatMOVE.
        erewrite cmpu_ptr_fw_valid_pointer; eauto; try lia.
        autodestruct; try lia. simpl. eauto.
        destruct CPIB2 as [[HINV CPIB2]|[? _]]; try congruence. inv HINV.
        simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite <- HMEM'.
        eexists. repeat split.
        unfold agree. intros. rewrite !PMap.gso; try lia. auto.
        apply select_split_keeps_mode in HSPL. auto.
      + exploit select_split_None; eauto. intros. subst.
        exploit memcpy_select_split_None; eauto. simpl.
        intros HAT. symmetry in HAT.
        do 2 eexists. split.
        constructor. simpl.
        rewrite !PMap.gso; try lia.
        rewrite RS1, RS2, HAT. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2. unfold Val.add, Archi.ptr64.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        (* range perm *)
        generalize HAT. unfold memcpy.
        autodestruct. intros _ HatMOVE.
        apply memmove_range_perm in HMOVE. destruct HMOVE as [_ HPERM].
        rewrite memmove_range_perm_preserv in HPERM; try apply HatMOVE.
        erewrite cmpu_ptr_fw_valid_pointer; eauto; try lia.
        autodestruct; try lia. simpl. eauto.
        destruct CPIB2 as [[? _]|[_ CPIB2]]; try congruence. subst. simpl.
        eexists. repeat split; auto.
        unfold agree. intros. rewrite !PMap.gso; try lia. auto.
    - intros p' IHp. intros.
      revert CPIB1. unfold split_memcpy_loop_body_fw. rewrite <- HN. intros.
      inv CPIB1.
      destruct IBIS as (rs2' & IBIS & AGREE).
      revert IBIS. simpl. do 3 autodestruct. intros HMEM RS2 RS1 IBIS. inv IBIS.
      generalize HMEM. unfold memcpy in HMEM. revert HMEM. autodestruct.
      intros OK HMOVE. apply Decidable_sound in OK.
      exploit select_split_sz; eauto.
      intros. subst. simpl.
      rewrite Pos2Nat.inj_succ in CPIB2. simpl in CPIB2.
      destruct (select_split _) as [asz ochk'] eqn:HSPL. unfold fst in *.
      rewrite memcpy_run_convert in HMEM.
      (* setting hypothsesis about division [chk] *)
      generalize HN.
      unfold comp_loop_tripcount.
      assert (match cpy_bal chk with
              | Some (_, bal) => bal
              | None => cpy_al chk
              end = Zpos asz) as BALSZ
      by (destruct HBAL as [HBAL|[HBAL ?]]; rewrite HBAL; auto).
      rewrite BALSZ.
      simpl. destruct (Z.pos_div_eucl _ _) eqn:EUCL.
      intros HN'. symmetry in HN'. inv HN'.
      assert (Zpos (cpy_sz chk) = Zpos (Pos.succ p') * (Zpos asz) + r)%Z as MUL.
      { exploit Z.pos_div_eucl_eq; try rewrite EUCL; lia. }
      assert (Zpos (Pos.succ p') = Zpos (cpy_sz chk) / Zpos asz) as DIV.
      { unfold Z.div. simpl. try rewrite EUCL. auto. }
      assert (0 <= r)%Z as RPOS.
      { exploit Z.pos_div_eucl_bound; try rewrite EUCL; simpl; lia. }
      destruct ochk' as [chk''|];
      try (exploit select_split_None; eauto; lia).
      exploit memcpy_split_forward; eauto.
      simpl. autodestruct. intros HAT HMEM'.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      exploit memcpy_args_ok_split; eauto. intros (OK1 & HSZ & OK2).
      assert (cpy_bal chk'' = cpy_bal chk) as EQBAL.
      { destruct HBAL as [HBAL|[HBAL ?]]; subst.
        - eapply select_split_bal_loop; eauto.
          replace (2 * Zpos asz)%Z with (Zpos asz + Zpos asz)%Z by lia.
          rewrite MUL.
          rewrite Pos2Z.inj_succ. unfold Z.succ.
          replace ((Zpos p' + 1) * Zpos asz)%Z
          with (Zpos p' * Zpos asz + Zpos asz)%Z by lia.
          assert (Z.pos asz <= Z.pos asz * Z.pos p')%Z;
          try apply Z.le_mul_diag_r; lia.
        - eapply select_split_nobal_loop; eauto. }
      (* setting hypothsesis about division [chk''] *)
      destruct (comp_loop_tripcount chk'') as [[p'' r''] asz'] eqn:HN'.
      generalize HN'.
      unfold comp_loop_tripcount. rewrite EQBAL.
      erewrite <- select_split_al; eauto.
      rewrite BALSZ.
      simpl. destruct (Z.pos_div_eucl (cpy_sz chk'') _) eqn:EUCL'.
      intros HN''. inv HN''.
      assert (Zpos (cpy_sz chk'') = p'' * (Zpos asz) + r'')%Z as MUL'.
      { exploit Z.pos_div_eucl_eq; try rewrite EUCL'; lia. }
      assert (p'' = Zpos (cpy_sz chk'') / Zpos asz) as DIV'.
      { unfold Z.div. simpl. try rewrite EUCL'. auto. }
      replace r'' with r in *
      by (replace r with (Zpos (cpy_sz chk) mod Zpos asz)
          by (unfold Z.modulo; simpl; try rewrite EUCL; auto);
          replace r'' with (Zpos (cpy_sz chk'') mod Zpos asz)
          by (unfold Z.modulo; simpl; try rewrite EUCL'; auto);
          rewrite <- Z_sub_mod_eq_zero; try lia;
          rewrite HSZ, Pos2Z.inj_add, <- Z.add_sub_assoc, Z.sub_diag; simpl;
          rewrite Z.mod_same; lia).
      assert (cpy_sz chk'' = cpy_sz chk - asz) as HSZ' by lia.
      replace p'' with (Zpos p') in *
      by (revert MUL';
          rewrite HSZ', <- (Z.add_cancel_r _ _ (Zpos asz)), Pos2Z.inj_sub, Z.sub_simpl_r; try lia;
          replace (p'' * Z.pos asz + r + Z.pos asz)%Z with ((p'' + 1) * Z.pos asz + r)%Z by lia;
          rewrite Pos2Z.inj_succ in MUL; unfold Z.succ in MUL; rewrite MUL;
          repeat (rewrite Z.add_cancel_r; try rewrite Z.mul_cancel_r); lia).
      exploit IHp; try apply BND2.
      + simpl.
        set (asz' := Vint (Int.repr (Zpos asz))).
        assert ((rs2' # r1 <- (Val.add (rs2' # r1) asz')
                      # r2 <- (Val.add (rs2' # r2) asz')) # r1 =
                Val.add (rs2' # r1) asz') as RS1'.
        { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
        rewrite RS1'. rewrite PMap.gss.
        rewrite RS1, RS2. simpl.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite <- HMEM'.
        eexists. split. auto.
        unfold agree. intros. rewrite !PMap.gso; auto; lia.
      + apply select_split_keeps_mode in HSPL. inv HSPL. auto.
      + rewrite EQBAL. erewrite <- select_split_al; eauto.
      + replace (cpy_bal chk'') with (cpy_bal chk). eauto.
      + split; try lia. rewrite MUL'.
        assert (Z.pos p' <= Z.pos p' * Z.pos asz)%Z; try lia.
        replace (Zpos p')%Z with (Zpos p' * 1)%Z by lia.
        rewrite <- Z.mul_assoc. replace (1 * Zpos asz)%Z with (Zpos asz) by lia.
        apply Z.mul_le_mono_nonneg_l; lia.
      + unfold split_memcpy_loop_body_fw. rewrite HN'. auto.
      + eapply CPIB2.
      + rewrite <- H0. auto.
      + auto.
      + intros (rs1' & m1 & RUN1 & rs2'' & RUN2 & AGREE' & HMODE').
        revert RUN1. rewrite RS1, RS2. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        intros.
        (* i + cpy_sz chk bounds *)
        intros. generalize HMOVE. apply memmove_max_size in HMOVE. revert HMOVE.
        rewrite <- Z.le_add_le_sub_l. rewrite Z.add_comm. rewrite Z.le_add_le_sub_l.
        rewrite Z.max_lub_iff. intros [_ CPBND] ?. apply Z.le_add_le_sub_l in CPBND.
        (* i + cpy_sz chk'' bounds *)
        generalize HMEM'. unfold memcpy. autodestruct. intros _ HMOVE'.
        symmetry in HMOVE'. apply memmove_max_size in HMOVE'. revert HMOVE'.
        rewrite <- Z.le_add_le_sub_l. rewrite Z.add_comm. rewrite Z.le_add_le_sub_l.
        rewrite Z.max_lub_iff. intros [_ CPBND']. apply Z.le_add_le_sub_l in CPBND'.
        (* necessary 0 <= i *)
        assert (0 <= Ptrofs.unsigned i)%Z as HI.
        { exploit Ptrofs.unsigned_range_2. intros [? _]. eauto. }
        do 2 eexists. split.
        eapply (xp_branch_fresh ct 1); try lia.
        constructor.
        replace (1 + cn ct - 1) with (cn ct) by lia.
        destruct BND1 as [_ [BND1 _]]. rewrite <- BND1. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2. rewrite HAT. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2. unfold Val.add, Archi.ptr64.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        (* range perm *)
        generalize HAT. unfold memcpy.
        autodestruct. intros _ HatMOVE.
        apply memmove_range_perm in HMOVE. destruct HMOVE as [_ HPERM].
        rewrite memmove_range_perm_preserv in HPERM; try apply HatMOVE.
        erewrite cmpu_ptr_fw_valid_pointer; eauto; try lia.
        autodestruct; try rewrite Z.eqb_eq; try lia. intros _.
        reflexivity.
        replace (Vptr b (Ptrofs.add i (Ptrofs.repr (Z.pos (Pos.succ p' * asz)))))
        with (Val.add (Vptr b (Ptrofs.add i (Ptrofs.repr (Zpos asz)))) (Vint (Int.repr (Zpos (p' * asz))))).
        revert RUN1.
        set (va := Val.add (Vptr b (Ptrofs.add i (Ptrofs.repr (Z.pos asz))))
                           (Vint (Int.repr (Z.pos (p' * asz))))).
        set (v1 := Vptr b (Ptrofs.add i (Ptrofs.repr (Z.pos asz)))).
        set (v2 := Vptr b0 (Ptrofs.add i0 (Ptrofs.repr (Z.pos asz)))).
        intros.
        replace ((rs2' # ra <- va) # r1 <- v1) with ((rs2' # r1 <- v1) # ra <- va)
        by (rewrite PMap.set_disjoint; auto; lia).
        rewrite PMap.set_disjoint; try lia.
        simpl. rewrite <- H0. simpl. eauto.
        rewrite !Pos2Z.inj_mul. rewrite Pos2Z.inj_succ.
        unfold Z.succ. rewrite Z.mul_add_distr_r. simpl.
        rewrite Pos2Z.inj_add.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite !Ptrofs.add_unsigned, !Ptrofs.unsigned_repr; try lia.
        rewrite <- Z.add_assoc. do 3 f_equal. lia.
        rewrite Ptrofs.unsigned_repr; lia.
        revert RUN2.
        destruct CPIB2 as [[HCONS CPIB2]|[HCONS CPIB2]]; subst; simpl;
        try (do 3 autodestruct); intros; inv RUN2;
        eexists; repeat split; eauto;
        rewrite Pos2Nat.inj_succ; simpl; rewrite HSPL;
        apply select_split_keeps_mode in HSPL; rewrite HSPL;
        simpl in *; auto.
  Qed.

  Lemma run_split_memcpy_loop_body_fw:
    forall n bal r chk chk' ochk' (ct: basic_simu_ctx) rs rs3 m m' r1 r2 ra pc1 pc2 iinfo ib1 ib2 ib3
    (IBIS: exists rs3',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m = Some (out rs3' m' None) /\
           agree [fn_brs (sf ct)] rs3 rs3')
    (HMODE: cpy_mode chk <> Some false)
    (HBAL: cpy_bal chk = Some (0%Z, bal) \/
           (cpy_bal chk = None /\ cpy_al chk = bal))
    (HN: ((n, r), bal) = comp_loop_tripcount chk)
    (HNSPEC: (0 < n <= (Zpos (cpy_sz chk)))%Z)
    (CPIB1: split_memcpy_loop_init_fw chk r1 ra pc1 iinfo = ib1)
    (CPIB2: split_memcpy_loop_body_fw chk r1 r2 ra pc1 pc2 iinfo = (ib2, ochk'))
    (CPIB3: (ochk' = Some chk' /\ ib3 = Bmemcpy chk' (ABA r1 :: ABA r2 :: nil) iinfo) \/
            (ochk' = None /\ ib3 = Bnop None))
    (CXP: entry (cxp ct 2) = ib2)
    (BND1: cn' ct = cn ct + 2 /\ pc1 = cn ct /\ pc2 = cn ct + 1)
    (BND2: [fn_brs (sf ct)] <= r1 /\ r1 < r2 /\ r2 < ra),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib1 rs m = Some (out rs1' m (Some (Bgoto pc1))) /\
    exists rs2' m0,
    xp_istep ct ib2 rs1' m rs2' m0 (Bgoto pc2) /\
    exists rs3',
    iblock_istep_run (cge ct) (csp ct) ib3 rs2' m0 = Some (out rs3' m' None) /\
    agree [fn_brs (sf ct)] rs3 rs3' /\
    ((ochk' = Some chk' -> cpy_mode chk' = cpy_mode chk) \/ ochk' = None).
  Proof.
    intros.
    inv CPIB1.
    unfold split_memcpy_loop_init_fw.
    destruct (comp_loop_tripcount chk) as ((n', r'), bal') eqn:HCOMP.
    symmetry in HN. inv HN. simpl.
    eexists. split. auto.
    eapply run_split_memcpy_loop_body_fw_bal_body; eauto.
  Qed.

  Lemma run_split_memcpy_loop_epi_bw_glue:
    forall fuel chk1 chk2 ochk3 chk3 (ct: basic_simu_ctx) rs m m1 m2 m3 r1 r2 iinfo ib asz b1 i1 b2 i2 n
    (HMEM1: memcpy_run chk1 (Vptr b1 i1 :: Vptr b2 i2 :: nil) m = Some m1)
    (HMEM2: memcpy_run chk2
              (map (fun v => Val.offset_ptr v (Ptrofs.repr (Z.pos asz)))
                (Vptr b1 i1 :: Vptr b2 i2 :: nil)) m = Some m2)
    (HMODE: cpy_mode chk2 = Some false)
    (HSPL: select_split chk1 = (asz, Some chk2))
    (CPIB: split_memcpy_loop_epi_bw' fuel chk2 r1 r2 iinfo = Some (ib, ochk3))
    (HCP: ochk3 = Some chk3 /\ n = Zneg (cpy_sz chk3) /\
            memcpy_run chk3
              (map (fun v => Val.offset_ptr v
                (Ptrofs.repr (Z.pos_sub (asz + cpy_sz chk2) (cpy_sz chk3))))
                  (Vptr b1 i1 :: Vptr b2 i2 :: nil)) m = Some m3 \/
          ochk3 = None /\ n = 0%Z /\ m = m3)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    iblock_istep_run (cge ct) (csp ct) ib
    (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos (asz + cpy_sz chk2) + n))))
        # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos (asz + cpy_sz chk2) + n))))) m3 =
    Some (out (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos asz))))
                  # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos asz))))) m2 None).
  Proof.
    induction fuel; intros; simpl in CPIB;
    destruct (select_split chk2) as [asz' ochk] eqn:HSPL', ochk as [chk2'|];
    try congruence;
    generalize HMEM1; simpl in HMEM1; unfold memcpy in HMEM1; revert HMEM1;
    generalize HMEM2; simpl in HMEM2; unfold memcpy in HMEM2; revert HMEM2;
    do 2 autodestruct; intros OK1 OK2 _ ? _ ?;
    apply Decidable_sound in OK2; apply Decidable_sound in OK1.
    2: {
      destruct (cpy_bal _) as [[ofs bal]|] eqn:HBAL; try congruence.
      exploit memcpy_args_ok_split. try apply HSPL'. eauto. intros (_ & HSZ & _).
      revert CPIB. autodestruct.
      - rewrite Z.eqb_eq. intros. inv CPIB. simpl.
        destruct HCP as [(HINV & ? & HMEM3)|(? & _)]; try congruence. inv HINV.
        exploit memcpy_split_backward; try apply HMEM2; eauto. autodestruct. intros HMEM3' HAT.
        revert HMEM3.
        rewrite HSZ, <- Pos2Z.add_pos_neg, !Pos2Z.inj_add, Z.add_assoc.
        replace (Zpos asz + Zpos asz' + Zpos (cpy_sz chk3) + Zneg (cpy_sz chk3))%Z
        with (Zpos asz + Zpos asz')%Z by lia.
        revert HMEM3'. unfold map, Val.offset_ptr.
        rewrite !val_ptr_add_convert, !val_ptr_int_add. intros.
        rewrite HMEM3 in HMEM3'. inv HMEM3'.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite Int.neg_repr, !val_ptr_add_convert, !val_ptr_int_add, <- Z.add_assoc. simpl.
        rewrite Z.pos_sub_diag.
        erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        simpl in HAT. rewrite <- HAT.
        do 2 (rewrite PMap.set_disjoint; try lia;
              rewrite PMap.set2); auto.
      - autodestruct. destruct p as [ib' ochk']. intros CPIB _ HINV. inv HINV.
        exploit memcpy_split_backward; try apply HMEM2; eauto. autodestruct. intros HMEM' HAT.
        exploit IHfuel; try apply HSPL'; eauto.
        1-2: simpl in *; eauto.
        apply select_split_keeps_mode in HSPL'. inv HSPL'. auto.
        unfold map, Val.offset_ptr. rewrite !val_ptr_add_convert, !val_ptr_int_add, <- HSZ.
        replace (Z.pos asz + Z.pos_sub (cpy_sz chk2) (cpy_sz chk3))%Z
        with (Z.pos_sub (asz + cpy_sz chk2) (cpy_sz chk3))
        by (rewrite <- !Pos2Z.add_pos_neg; lia). simpl in *.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto. eauto.
        rewrite !val_ptr_add_convert, !val_ptr_int_add, HSZ, !Pos2Z.inj_add, !Z.add_assoc.
        intros IBIS.
        rewrite <- iblock_istep_run_equiv.
        econstructor; rewrite iblock_istep_run_equiv; eauto.
        simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add, Pos2Z.inj_add, <- Z.add_assoc. simpl.
        rewrite Z.pos_sub_diag.
        erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        simpl in HAT. rewrite <- HAT.
        do 2 (rewrite PMap.set_disjoint; try lia;
              rewrite PMap.set2); auto. }
    all: 
      inv CPIB; simpl; destruct HCP as [(? & _)|(_ & ? & ?)]; try congruence; subst;
      exploit memcpy_select_split_None; eauto; simpl; intros HAT;
      exploit select_split_None; try eapply HSPL'; eauto; intros; subst;
      exploit memcpy_args_ok_split; eauto; intros (_ & HSZ1 & _);
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      rewrite !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add;
      rewrite Pos2Z.inj_add, <- Z.add_assoc; simpl;
      rewrite Z.pos_sub_diag;
      erewrite Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      rewrite <- HAT;
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto.

    Unshelve. apply dummy_block_classification.
  Qed.

  Lemma run_split_memcpy_loop_epi_bw:
    forall fuel chk ochk' (ct: basic_simu_ctx) rs1 m m' r1 r2 iinfo ib ib'
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs1 m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk = Some false)
    (CPIB: split_memcpy_loop_epi_bw fuel chk r1 r2 iinfo = Some (ib, ochk'))
    (REST: match ochk' with
           | Some chk' =>
               Bseq (post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo)
              (Bseq (post_decr_block r1 r2 (Int.repr (Zpos (cpy_sz chk'))) iinfo) 
              (Bseq (Bmemcpy chk' (ABA r1 :: ABA r2 :: nil) iinfo) ib))
           | None => Bseq (post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo) ib
           end = ib')
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) ib' rs1 m = Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1' /\
    ((exists chk' bal,
      ochk' = Some chk' /\
      cpy_bal chk' = Some (0%Z, bal) /\
      (bal <= Zpos (cpy_sz chk'))%Z /\
      cpy_mode chk' = cpy_mode chk) \/
     (ochk' = Some chk /\ cpy_bal chk = None /\ (cpy_al chk <= Zpos (cpy_sz chk))%Z) \/
     (exists chk' asz, ochk' = None /\ select_split chk' = (asz, None))).
  Proof.
    induction fuel; intros; destruct IBIS as (rs1' & IBIS & AGREE);
    unfold split_memcpy_loop_epi_bw in CPIB;
    destruct (cpy_bal _) as [[ofs val]|] eqn:HBAL;
    revert IBIS; simpl; do 3 autodestruct; intros HMEM RS2 RS1 ?; inv IBIS;
    generalize HMEM; simpl in HMEM; unfold memcpy in HMEM; revert HMEM;
    autodestruct; intros OK _ ?; apply Decidable_sound in OK;
    rewrite memcpy_run_convert in HMEM.
    (* fuel = 0 /\ bal = something *)
    - revert CPIB. autodestruct.
      + rewrite Z.eqb_eq. intros. inv CPIB. simpl in *.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2, !val_ptr_add_neg_eq, HMEM. simpl.
        eexists. repeat split.
        unfold agree. intros. rewrite !PMap.gso; auto; lia.
        left. repeat eexists; eauto.
        exploit select_split_bal_sz; eauto.
        destruct (select_split _) as [asz ochk'] eqn:HSEL, ochk' as [chk'|]; simpl;
        intros; subst;
        [ exploit memcpy_args_ok_split | exploit select_split_None ]; eauto; lia.
      + intros _ ?. simpl in CPIB.
        destruct (select_split _) as [asz ochk] eqn:HSPL, ochk as [chk' |]; try congruence.
        exploit memcpy_select_split_None; eauto. intros HAT.
        exploit select_split_None; eauto. intros. subst.
        inv CPIB. simpl in *.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2, !val_ptr_add_neg_eq, <- HAT.
        eexists. repeat split.
        unfold agree. intros. rewrite !PMap.gso; auto; lia.
        do 2 right. eauto.
    (* fuel = 0 /\ bal = nothing *)
    - inv CPIB. simpl in *.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite RS1, RS2, !val_ptr_add_neg_eq, HMEM.
      eexists. repeat split.
      unfold agree. intros. simpl. rewrite !PMap.gso; auto; lia.
      right. left. repeat split.
      exploit select_split_nobal_sz; eauto.
      destruct (select_split _) as [asz ochk'] eqn:HSEL, ochk' as [chk'|]; simpl;
      intros; subst;
      [ exploit memcpy_args_ok_split | exploit select_split_None ]; eauto; lia.
    (* fuel = S n /\ bal = something *)
    - revert CPIB. autodestruct.
      + rewrite Z.eqb_eq. intros. inv CPIB. simpl in *.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        rewrite RS1, RS2, !val_ptr_add_neg_eq, HMEM. simpl.
        eexists. repeat split.
        unfold agree. intros. simpl. rewrite !PMap.gso; auto; lia.
        left. repeat eexists; eauto.
        exploit select_split_bal_sz; eauto.
        destruct (select_split _) as [asz ochk'] eqn:HSEL, ochk' as [chk'|]; simpl;
        intros; subst;
        [ exploit memcpy_args_ok_split | exploit select_split_None ]; eauto; lia.
      + intros _ ?. simpl in CPIB.
        destruct (select_split _) as [asz ochk] eqn:HSPL, ochk as [chk' |].
        * destruct (cpy_bal chk') as [[ofs' val']|] eqn:HBAL'; try congruence.
          exploit memcpy_split_backward; eauto. autodestruct. intros HMEM' HAT.
          exploit memcpy_args_ok_split; eauto. intros (_ & HSZ & _).
          revert CPIB. autodestruct.
          -- rewrite Z.eqb_eq. intros. inv CPIB. simpl in *.
             repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
             rewrite HSZ, Int.neg_repr, RS1, RS2, !val_ptr_int_add, Pos2Z.inj_add, <- Z.add_assoc.
             simpl. rewrite Z.pos_sub_diag.
             erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
             rewrite HMEM'. simpl.
             repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
             rewrite !val_ptr_add_convert, !val_ptr_add_neg_eq, <- HAT.
             eexists. repeat split.
             unfold agree. intros. simpl. rewrite !PMap.gso; auto; lia.
             left. repeat eexists; eauto.
             revert HMEM'. unfold memcpy. autodestruct.
             intros OK' _. apply Decidable_sound in OK'.
             exploit select_split_bal_sz; eauto.
             destruct (select_split chk') as [asz' ochk'] eqn:HSEL, ochk' as [chk''|]; simpl;
             intros; subst;
             [ exploit memcpy_args_ok_split | exploit select_split_None ]; eauto; lia.
             apply select_split_keeps_mode in HSPL. auto.
          -- intros HOFS'. autodestruct; try congruence. destruct p as [ib' ?].
             intros HIB ?. inv CPIB.
             destruct ochk' as [chk''|]; simpl.
             ++ repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                generalize HSPL. intros HMODE'. apply select_split_keeps_mode in HMODE'.
                rewrite HMODE' in HMODE.
                exploit IHfuel; eauto.
                ** simpl in *.
                   assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz))))
                                 # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos asz))))) # r1 =
                           Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz)))) as RS1'.
                   { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
                   erewrite RS1', PMap.gss, RS1, RS2. simpl.
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   rewrite HMEM'.
                   eexists. repeat split.
                ** unfold split_memcpy_loop_epi_bw.
                   rewrite HBAL', HOFS'. eauto.
                ** intros (rs' & IBIS & AGREE' & POST).
                   revert IBIS. simpl.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   rewrite RS1, RS2, Int.neg_repr, !val_ptr_int_add. simpl.
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   autodestruct. simpl.
                   intros HMEM'' ?. rewrite HSZ, HMEM''. simpl.
                   revert IBIS.
                   do 4 (rewrite PMap.set_disjoint; try lia;
                         rewrite PMap.set2); auto.
                   intros.
                   do 2 (rewrite PMap.set_disjoint; try lia;
                         rewrite PMap.set2); auto.
                   rewrite IBIS. simpl.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   rewrite !val_ptr_add_convert in IBIS.
                   exploit run_split_memcpy_loop_epi_bw_glue; try apply HSPL; eauto.
                   intros IBIS'. rewrite IBIS' in IBIS. inv IBIS.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   simpl in HAT. rewrite !val_ptr_add_convert, !val_ptr_add_neg_eq, <- HAT.
                   eexists. repeat split.
                   unfold agree. intros. rewrite !PMap.gso; auto; lia.
                   destruct POST as [H|[(? & ? & _)|(? & _ & ? & _)]]; try congruence.
                   rewrite <- HMODE' in H. intuition.
             ++ repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                generalize HSPL. intros HMODE'. apply select_split_keeps_mode in HMODE'.
                rewrite HMODE' in HMODE.
                exploit IHfuel; eauto.
                ** simpl in *.
                   assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz))))
                                 # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos asz))))) # r1 =
                           Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz)))) as RS1'.
                   { rewrite PMap.gso; try lia. rewrite PMap.gss. auto. }
                   erewrite RS1', PMap.gss, RS1, RS2. simpl.
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   rewrite HMEM'.
                   eexists. repeat split.
                ** unfold split_memcpy_loop_epi_bw.
                   rewrite HBAL', HOFS'. eauto.
                ** intros (rs' & IBIS & AGREE' & POST).
                   revert IBIS. simpl.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   rewrite RS1, RS2, Int.neg_repr, !val_ptr_int_add. simpl.
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   do 2 (rewrite PMap.set_disjoint; try lia;
                         rewrite PMap.set2); auto. intros.
                   rewrite HSZ. rewrite IBIS. simpl.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   rewrite <- HSZ in IBIS.
                   exploit run_split_memcpy_loop_epi_bw_glue; try apply HSPL; eauto.
                   intros IBIS'. rewrite Z.add_0_r, <- HSZ in IBIS'.
                   rewrite !val_ptr_add_convert, IBIS' in IBIS. inv IBIS.
                   repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
                   erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   rewrite !val_ptr_add_convert, !val_ptr_int_add, Pos2Z.add_pos_neg, Z.pos_sub_diag.
                   simpl. erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
                   rewrite !Ptrofs.add_zero.
                   simpl in HAT. rewrite <- HAT.
                   eexists. repeat split.
                   unfold agree. intros. rewrite !PMap.gso; auto; lia.
                   destruct POST as [(? & _ & ? & _)|[(? & _)|(? & ? & _ & ?)]]; try congruence.
                   do 2 right. repeat eexists. eauto.
        * exploit memcpy_select_split_None; eauto. simpl. intros HAT.
          exploit select_split_None; eauto. intros. subst.
          inv CPIB. simpl.
          repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
          rewrite RS1, RS2, !val_ptr_add_neg_eq, <- HAT.
          eexists. repeat split.
          unfold agree. intros. rewrite !PMap.gso; auto; lia.
          do 2 right. repeat eexists. eauto.
    (* fuel = S n /\ bal = nothing *)
    - inv CPIB. simpl in *.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite RS1, RS2, !val_ptr_add_neg_eq. rewrite HMEM. simpl.
      eexists. repeat split.
      unfold agree. intros. rewrite !PMap.gso; auto; lia.
      right. left. repeat split.
      exploit select_split_nobal_sz; eauto.
      destruct (select_split _) as [asz ochk'] eqn:HSEL, ochk' as [chk'|]; simpl;
      intros; subst;
      [ exploit memcpy_args_ok_split | exploit select_split_None ]; eauto; lia.

      Unshelve. eauto.
  Qed.

  Lemma run_split_memcpy_loop_pro_bw_glue:
    forall fuel chk1 chk2 (ct: basic_simu_ctx) rs m m1 m2 r1 r2 iinfo ib asz b1 i1 b2 i2
    (HMEM1: memcpy_run chk1 (Vptr b1 i1 :: Vptr b2 i2 :: nil) m = Some m1)
    (HMEM2: memcpy_run chk2
              (map (fun v => Val.offset_ptr v (Ptrofs.repr (Z.pos asz)))
                (Vptr b1 i1 :: Vptr b2 i2 :: nil)) m = Some m2)
    (HMODE: cpy_mode chk2 = Some false)
    (HSPL: select_split chk1 = (asz, Some chk2))
    (CPIB: split_memcpy_loop_pro_bw fuel chk2 r1 r2 iinfo = Some ib)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    iblock_istep_run (cge ct) (csp ct) ib
    (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos (cpy_sz chk1)))))
        # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos (cpy_sz chk1)))))) m =
    Some (out (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos asz))))
                  # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos asz))))) m2 None).
  Proof.
    induction fuel; intros; simpl in CPIB;
    destruct (select_split chk2) as [asz' ochk] eqn:HSPL', ochk as [chk2'|]; try congruence;
    generalize HMEM1; simpl; unfold memcpy; autodestruct; intros OK1 _; apply Decidable_sound in OK1;
    generalize HMEM2; simpl; unfold memcpy; autodestruct; intros OK2 _; apply Decidable_sound in OK2;
    exploit memcpy_args_ok_split; try apply HSPL; eauto; intros (_ & HSZ & _).
    2: {
      revert CPIB. autodestruct. intros PRO ?. inv CPIB. simpl.
      exploit memcpy_split_backward; eauto. autodestruct. intros HMEM' HAT.
      generalize HMEM'. simpl in HMEM'. unfold memcpy in HMEM'. revert HMEM'.
      autodestruct. intros OK2' _. apply Decidable_sound in OK2'.
      exploit memcpy_args_ok_split; eauto; intros (_ & HSZ' & _) ?.
      exploit IHfuel; try apply HSPL'; simpl in *; eauto.
      apply select_split_keeps_mode in HSPL'. rewrite <- HSPL'. auto.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite !val_ptr_add_convert, !val_ptr_int_add.
      intros IBIS.
      rewrite HSZ, IBIS. simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add, Pos2Z.inj_add, <- Z.add_assoc.
      simpl. rewrite Z.pos_sub_diag.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite <- HAT.
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto. }
    all:
      inv CPIB; simpl;
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      exploit memcpy_select_split_None; eauto; intros HAT;
      exploit select_split_None; eauto; intros; subst;
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      rewrite HSZ, !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add;
      replace (Zpos (asz + cpy_sz chk2) + - Zpos (cpy_sz chk2))%Z
      with (Zpos asz) by lia; simpl;
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      simpl in HAT; rewrite <- HAT;
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto.
  Qed.
  
  Lemma run_split_memcpy_loop_pro_bw:
    forall fuel chk (ct: basic_simu_ctx) rs1 m m' r1 r2 iinfo ib
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct)
           (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs1 m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk = Some false)
    (CPIB: split_memcpy_loop_pro_bw fuel chk r1 r2 iinfo = Some ib)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct)
    (Bseq (post_incr_block r1 r2 (Int.repr (Zpos (cpy_sz chk))) iinfo) ib) rs1 m =
    Some (out rs1' m' None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    induction fuel; intros; simpl in CPIB;
    destruct (select_split _) as [asz ochk] eqn:HSPL, ochk as [chk'|]; try congruence;
    destruct IBIS as (rs1' & IBIS & AGREE);
    revert IBIS; simpl; do 3 autodestruct; intros HMEM RS2 RS1 ?; inv IBIS;
    rewrite memcpy_run_convert in HMEM; generalize HMEM; simpl; unfold memcpy;
    autodestruct; intros OK _; apply Decidable_sound in OK.
    2: {
      revert CPIB. autodestruct. intros PRO ?. inv CPIB. simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      exploit memcpy_split_backward; eauto. autodestruct. intros HMEM' HAT.
      exploit memcpy_args_ok_split; eauto. intros (_ & HSZ & _).
      generalize HSPL. intros HMODE'.
      apply select_split_keeps_mode in HMODE'. rewrite HMODE' in HMODE.
      exploit IHfuel; eauto.
      + simpl in *.
        assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz))))
                      # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Zpos asz))))) # r1 =
                Val.add (rs1' # r1) (Vint (Int.repr (Zpos asz)))) as RS1'.
        { rewrite PMap.gso, PMap.gss; auto. lia. }
        rewrite RS1', RS1, RS2, PMap.gss. simpl.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite HMEM'.
        eexists. split; unfold agree; auto.
      + simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        do 2 (rewrite PMap.set_disjoint; try lia;
              rewrite PMap.set2); auto.
        rewrite RS1, RS2, val_ptr_add_convert, !val_ptr_int_add, <- Pos2Z.inj_add, <- HSZ.
        intros (rs1'' & IBIS & AGREE').
        rewrite IBIS. simpl.
        erewrite run_split_memcpy_loop_pro_bw_glue in IBIS; eauto.
        inv IBIS.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite !val_ptr_add_convert, !val_ptr_add_neg_eq.
        simpl in HAT. rewrite <- HAT.
        eexists. split. auto.
        unfold agree. intros. rewrite !PMap.gso; auto; lia. }
    all:
      inv CPIB; simpl;
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      exploit memcpy_select_split_None; eauto; intros HAT;
      exploit select_split_None; eauto; intros; subst;
      rewrite RS2, !val_ptr_add_convert, !val_ptr_add_neg_eq;
      simpl in HAT; rewrite <- HAT;
      eexists; split; eauto;
      unfold agree; intros; rewrite !PMap.gso; auto; lia.
  Qed.

  Lemma run_expanse_iblocks_forward_noloop:
    forall chk (ct: basic_simu_ctx) rs0 m0 rs1 m1 r1 r2 ra pc1 pc2 iinfo pro epi
    (IEXP: expanse_iblocks_forward (comp_fuel chk) chk r1 r2 ra pc1 pc2 iinfo =
           Some (inl (pro, epi)))
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct) (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs0 m0 =
           Some (out rs1' m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk <> Some false)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) (Bseq pro epi) rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros. destruct IBIS as (rs1' & IBIS & AGREE).
    revert IEXP. unfold expanse_iblocks_forward.
    repeat autodestruct.

    (* expansion continues after prologue *)
    - intros EPI _ ? ? PRO HINV. inv HINV. rename c into chk'.
      exploit run_split_memcpy_loop_pro_fw; eauto.
      intros (rs2' & EXECP & AGREEP & POSTP).
      destruct POSTP as
      [(chk'' & ofs' & bal' & HINV & _ & _ & _ & HMODE')|
      [(HINV & _ & _)|(_ & _ & ? & _)]];
      subst; try congruence; inv HINV;
      rewrite <- iblock_istep_run_equiv in EXECP; inv EXECP;
      rewrite iblock_istep_run_equiv in EXEC1;
      rewrite iblock_istep_run_equiv in EXEC2;
      exploit run_split_memcpy_loop_epi_fw; try rewrite HMODE'; eauto;
      intros (rs3' & EXECE & AGREEE);
      (* insert runs in step *)
      eexists; split; simpl;
      try rewrite EXEC1; simpl;
      try apply EXECE; auto.

    (* prologue finishes the expansion *)
    - intros ? ? PRO HINV. inv HINV.
      exploit run_split_memcpy_loop_pro_fw; eauto.
      intros (rs2' & EXECP & AGREEP & _).
      (* insert runs in step *)
      eexists. split. simpl.
      rewrite EXECP. reflexivity.
      auto.

    Unshelve.
    all: apply dummy_block_classification.
  Qed.

  Lemma run_expanse_iblocks_forward_loop:
    forall chk (ct: basic_simu_ctx) rs m rs' m' r1 r2 ra pc1 pc2 iinfo pro init loop epi
    (IEXP: expanse_iblocks_forward (comp_fuel chk) chk r1 r2 ra pc1 pc2 iinfo =
           Some (inr (pro, init, loop, epi)))
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct) (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs m =
           Some (out rs1' m' None) /\
           agree [fn_brs (sf ct)] rs' rs1')
    (CXP: loop = entry ((cxp ct) 2))
    (HMODE: cpy_mode chk <> Some false)
    (BNDR: [fn_brs (sf ct)] <= r1 /\ r1 < r2 < ra)
    (BNDL: cn' ct = cn ct + 2 /\ pc1 = cn ct /\ pc2 = cn ct + 1),
    exists rs1' m1,
    iblock_istep_run (cge ct) (csp ct) pro rs m = Some (out rs1' m1 None) /\
    exists rs2',
    iblock_istep_run (cge ct) (csp ct) init rs1' m1 = Some (out rs2' m1 (Some (Bgoto pc1))) /\
    exists rs3' m3,
    xp_istep ct loop rs2' m1 rs3' m3 (Bgoto pc2) /\
    exists rs4',
    iblock_istep_run (cge ct) (csp ct) epi rs3' m3 = Some (out rs4' m' None) /\
    agree [fn_brs (sf ct)] rs' rs4'.
  Proof.
    intros. destruct IBIS as (rs1' & IBIS & AGREE).
    revert IEXP. unfold expanse_iblocks_forward.
    repeat autodestruct.

    (* expansion continues after loop *)
    - intros EPI ? LOOP HCOND ? ? PRO HINV. inv HINV.
      rename c into chk'. rename c0 into chk''.
      exploit run_split_memcpy_loop_pro_fw; eauto; try lia.
      intros (rs2' & EXECP & AGREEP & POSTP).
      destruct POSTP as
      [(chk''' & ofs' & bal' & HINV & HBAL & HOFS & HSZ & HMODE')|
      [(HINV & HBAL & HSZ)|(_ & _ & ? & _)]];
      try congruence; inv HINV;
      rewrite <- iblock_istep_run_equiv in EXECP; inv EXECP;
      rewrite iblock_istep_run_equiv in EXEC1;
      rewrite iblock_istep_run_equiv in EXEC2;
      try (rewrite Z.eqb_eq in HOFS; subst);
      destruct (comp_loop_tripcount _) eqn:HTC; clear HCOND;
      generalize HTC; unfold comp_loop_tripcount;
      rewrite HBAL; autodestruct; intros _ HINV;
      symmetry in HINV; inv HINV;
      generalize EXEC2; simpl; do 3 autodestruct;
      unfold memcpy; autodestruct;
      intros OK _ _ _ _; apply Decidable_sound in OK;
      exploit comp_loop_tripcount_specs; eauto; intros HNSPEC;
      exploit run_split_memcpy_loop_body_fw; eauto;
      try (rewrite HMODE'; auto);
      intros (rs3' & EXECI &
              rs4' & m6 & EXECL &
              rs5' & EXEC3 & AGREEL & HMODEL);
      destruct HMODEL as [HMODEL|?]; try congruence;
      exploit run_split_memcpy_loop_epi_fw; eauto; try lia;
      try rewrite HMODEL; eauto;
      intros (rs6' & EXECE & AGREEE);
      (* insert runs in step *)
      rewrite EXEC1; simpl;
      do 2 eexists; split; eauto;
      eexists; split; eauto;
      do 2 eexists; split; eauto.

    (* expansion stops after loop *)
    - intros ? LOOP HCOND ? ? PRO HINV. inv HINV. rename c into chk'.
      exploit run_split_memcpy_loop_pro_fw; eauto; try lia.
      intros (rs2' & EXECP & AGREEP & POSTP).
      destruct POSTP as
      [(chk'' & ofs' & bal' & HINV & HBAL & HOFS & HSZ & HMODE')|
      [(HINV & HBAL & HSZ)|(_ & _ & ? & _)]];
      try congruence; inv HINV;
      rewrite <- iblock_istep_run_equiv in EXECP; inv EXECP;
      rewrite iblock_istep_run_equiv in EXEC1;
      rewrite iblock_istep_run_equiv in EXEC2;
      try (rewrite Z.eqb_eq in HOFS; subst);
      destruct (comp_loop_tripcount _) eqn:HTC; clear HCOND;
      generalize HTC; unfold comp_loop_tripcount;
      rewrite HBAL; autodestruct; intros _ HINV;
      symmetry in HINV; inv HINV;
      generalize EXEC2; simpl; do 3 autodestruct;
      unfold memcpy; autodestruct;
      intros OK _ _ _ _; apply Decidable_sound in OK;
      exploit comp_loop_tripcount_specs; eauto; intros HNSPEC;
      exploit run_split_memcpy_loop_body_fw; eauto;
      try (rewrite HMODE'; auto);
      intros (rs3' & EXECI &
              rs4' & m6 & EXECL &
              rs5' & EXEC3 & AGREEL & _);
      rewrite EXEC1; simpl;
      do 2 eexists; split; eauto;
      eexists; split; eauto;
      do 2 eexists; split; eauto.

    Unshelve.
    all: auto.
    all: apply dummy_block_classification.
  Qed.

  Lemma run_expanse_iblocks_backward_pro_epi_glue:
    forall fuel (ct: basic_simu_ctx) chk chk' r1 r2 iinfo pro m m' rs b1 i1 b2 i2
    (PRO: split_memcpy_loop_pro_bw fuel chk' r1 r2 iinfo = Some pro)
    (HMODE: cpy_mode chk' = Some false)
    (HMEM: memcpy_run chk' (map (fun v => (Val.add v (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk'))))))
             (Vptr b1 i1 :: Vptr b2 i2 :: nil)) m = Some m')
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    iblock_istep_run (cge ct) (csp ct) pro
      (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Zpos (cpy_sz chk)))))
          # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Zpos (cpy_sz chk)))))) m =
    Some (out (rs # r1 <- (Val.add (Vptr b1 i1) (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk')))))
                  # r2 <- (Val.add (Vptr b2 i2) (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk')))))) m' None).
  Proof.
    induction fuel; intros; simpl in PRO;
    destruct (select_split _) as [al ochk] eqn:HSPL, ochk as [chk''|]; try congruence;
    generalize HMEM; simpl in HMEM; unfold memcpy in HMEM; revert HMEM;
    autodestruct; intros OK _ ?; apply Decidable_sound in OK.
    2: {
      revert PRO. autodestruct. intros PRO HINV. inv HINV.
      exploit memcpy_split_backward; eauto. autodestruct. simpl.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      exploit memcpy_args_ok_split; eauto.
      intros (_ & HSZ & _) HMEM' HAT.
      exploit IHfuel; simpl; eauto.
      apply select_split_keeps_mode in HSPL. inv HSPL. auto.
      revert HMEM'.
      rewrite memcpy_run_convert, !val_ptr_add_convert, !val_ptr_int_add, HSZ.
      rewrite <- !Pos2Z.add_pos_neg, <- Pos2Z.opp_pos, Pos2Z.inj_add, Z.opp_add_distr, Z.add_assoc.
      replace (Zpos (cpy_sz chk) + - Zpos al + - Zpos (cpy_sz chk'') + Zpos al)%Z
      with (Zpos (cpy_sz chk) + - Zpos (cpy_sz chk''))%Z by lia. simpl. eauto.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      intros IBIS.
      rewrite IBIS.
      simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add. simpl.
      revert HAT. rewrite HSZ.
      rewrite <- !Pos2Z.add_pos_neg, <- Pos2Z.opp_pos, Pos2Z.inj_add, Z.opp_add_distr, Z.add_assoc.
      replace (Zpos (cpy_sz chk) + - Zpos al + - Zpos (cpy_sz chk''))%Z
      with (Zpos (cpy_sz chk) + Zneg (cpy_sz chk'') + Zneg al)%Z by lia. intros.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      rewrite <- HAT.
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto. }
    all:
      inv PRO;
      exploit memcpy_select_split_None; eauto; simpl;
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      exploit select_split_None; eauto; intros ? HAT; subst;
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia);
      rewrite !val_ptr_add_convert, Int.neg_repr, !val_ptr_int_add; simpl;
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto;
      rewrite <- HAT;
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto.
  Qed.

  Lemma run_expanse_iblocks_backward_noloop:
    forall chk (ct: basic_simu_ctx) rs0 m0 rs1 m1 r1 r2 ra pc1 pc2 iinfo pro epi
    (IEXP: expanse_iblocks_backward (comp_fuel chk) chk r1 r2 ra pc1 pc2 iinfo =
           Some (inl (pro, epi)))
    (IBIS: exists rs1',
           iblock_istep_run (cge ct) (csp ct) (Bmemcpy chk (ABA r1 :: ABA r2 :: nil) iinfo) rs0 m0 =
           Some (out rs1' m1 None) /\
           agree [fn_brs (sf ct)] rs1 rs1')
    (HMODE: cpy_mode chk = Some false)
    (BND: [fn_brs (sf ct)] <= r1 /\ r1 < r2),
    exists rs1',
    iblock_istep_run (cge ct) (csp ct) (Bseq pro epi) rs0 m0 = Some (out rs1' m1 None) /\
    agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros. destruct IBIS as (rs1' & IBIS & AGREE).
    revert IEXP. unfold expanse_iblocks_backward.
    repeat autodestruct.

    (* expansion continues after prologue *)
    - intros PRO _ ? ? EPI HINV. inv HINV.
      rename i0 into pro. rename c into chk'.
      generalize IBIS. simpl. do 3 autodestruct. intros HMEM RS2 RS1 HINV. inv HINV.
      exploit run_split_memcpy_loop_epi_bw; eauto.
      simpl. rewrite RS1, RS2, HMEM.
      eexists. repeat split.
      intros (rse & EXECE & AGREEE & POSTE).
      revert EXECE. simpl.
      repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
      rewrite RS1, RS2, Int.neg_repr, !val_ptr_int_add.
      simpl.
      erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
      do 2 (rewrite PMap.set_disjoint; try lia;
            rewrite PMap.set2); auto.
      autodestruct. simpl. intros HMEM' ?.
      destruct POSTE as
      [(chk'' & bal' & HINV & _ & _ & HMODE')|[(HINV & _)|(_ & _ & ? & _)]]; try congruence;
      inv HINV.
      + rewrite <- HMODE' in HMODE.
        exploit run_split_memcpy_loop_pro_bw; eauto. simpl.
        assert ((rs1' # r1 <- (Val.add (rs1' # r1) (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk'')))))
                      # r2 <- (Val.add (rs1' # r2) (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk'')))))) # r1 =
                Val.add (rs1' # r1) (Vint (Int.repr (Z.pos_sub (cpy_sz chk) (cpy_sz chk''))))) as RS1'.
        { rewrite PMap.gso, PMap.gss; try lia. auto. }
        rewrite RS1', RS1, RS2.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        simpl.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        rewrite HMEM'.
        eexists. repeat split.
        intros (rsp & EXECP & AGREEP).
        revert EXECP. rewrite RS1, RS2. simpl.
        repeat (try rewrite !PMap.gss; try rewrite PMap.gso; try lia).
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        do 2 (rewrite PMap.set_disjoint; try lia;
              rewrite PMap.set2); auto.
        rewrite !val_ptr_add_convert, !val_ptr_int_add, <- Pos2Z.add_pos_neg, <- Z.add_assoc. simpl.
        rewrite Z.pos_sub_diag.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        intros.
        exploit run_expanse_iblocks_backward_pro_epi_glue; simpl; eauto.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        eauto.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        intros EXECP'.
        (* insert runs in step *)
        eexists. split.
        rewrite EXECP'. simpl. eauto.
        unfold agree. intros. rewrite AGREE; auto.
      + exploit run_split_memcpy_loop_pro_bw; eauto.
        eexists. split; unfold agree; eauto.
        intros (rs1'' & EXECP & AGREEP).
        revert EXECP. simpl.
        rewrite PMap.gso, RS1, RS2; try lia.
        exploit run_expanse_iblocks_backward_pro_epi_glue; simpl; eauto.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        eauto.
        erewrite !Ptrofs.agree32_of_int_eq; try apply Ptrofs.agree32_repr; auto.
        intros EXECP _.
        (* insert runs in step *)
        eexists. split.
        rewrite EXECP. simpl. eauto.
        unfold agree. intros. rewrite AGREE; auto.
    - intros ? ? EPI HINV. inv HINV.
      generalize IBIS. simpl. do 3 autodestruct. intros HMEM RS2 RS1 HINV. inv HINV.
      exploit run_split_memcpy_loop_epi_bw; eauto.
      eexists. split; unfold agree; eauto.
      intros (rs1'' & EXECE & AGREEE & _).
      revert EXECE. rewrite <- RS1. simpl.
      (* insert runs in step *)
      eexists. split. eauto.
      unfold agree. intros. rewrite AGREE; auto.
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
    unfold expanse in XPrun.
    unfold entry in *.
    monadInv XPrun. destruct x.
    monadInv EQ0. destruct x.
    inv EQ2.

    (* execute Bseq memcpy_exp ib2 *)
    generalize IBIS. intros.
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
    destruct (cpy_mode chk) eqn:HMODE; try destruct b.

    (* forward expansion (mode = Some true) *)
    - revert H0. autodestruct;
      (* removing failed expansions *)
      try (intros; eapply identity_basic_simu; inv H0; eauto; fail).
      autodestruct.

      (* splitting with one block *)
      * destruct p as [pro epi]. intros.
        exploit run_expanse_iblocks_forward_noloop; eauto.
        rewrite HMODE. congruence. intros (rs3' & EXEC7 & AGREESPL).
        rewrite <- iblock_istep_run_equiv in EXEC7.
        inv EXEC7.
        rewrite iblock_istep_run_equiv in EXEC0.
        rewrite iblock_istep_run_equiv in EXEC6.
        inv H0.

        (* execute ib2 *)
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs4' & EXEC2 & AGREE2).

        (* insert runs in step *)
        eexists. split. constructor. simpl.
        rewrite EXEC4. simpl.
        rewrite EXEC5. simpl.
        rewrite EXEC0. simpl.
        rewrite EXEC6. simpl.
        apply EXEC2. auto.

      (* splitting with loop *)
      * destruct p as [[[pro init] loop] epi]. intros.
        assert (cn' ct = cn ct + 2).
        2: exploit run_expanse_iblocks_forward_loop; eauto.
        2: inv H0; auto. 2: rewrite HMODE; congruence.
        1-3:
        inv H0;
        revert EQ1; autodestruct; intros; inv EQ1;
        revert EQ; autodestruct; intros; inv EQ0; simpl; lia.
        intros (rs4' & m5 & EXECP &
                rs5' & EXECI &
                rs6' & m6 & EXECL &
                rs7' & EXECE & AGREEE).
        inv H0.

        (* execute ib2 *)
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs8' & EXEC2 & AGREE2).

        (* insert runs in step *)
        eexists. split.
        eapply (xp_branch_fresh ct 1); eauto; try lia.
        replace (1 + cn ct - 1) with (cn ct) by lia.
        constructor. simpl.
        rewrite EXEC4. simpl.
        rewrite EXEC5. simpl.
        rewrite EXECP. simpl.
        replace (cn ct) with (xpn x1) by lia.
        eapply EXECI.
        eapply (xp_branch_fresh ct 2); eauto; try lia.
        replace (2 + cn ct - 1) with (cn ct + 1) by lia.
        rewrite <- H2. simpl.
        replace (cn ct + 1) with (Pos.succ (xpn x1)) by lia. eauto.
        constructor. rewrite <- H2. simpl.
        rewrite EXECE. simpl.
        apply EXEC2. auto.

    (* backward expansion (mode = Some false) *)
    - unfold expanse_iblocks_backward in H0.
      try (intros; eapply identity_basic_simu; inv H0; eauto; fail).

    (* forward expansion (mode = None) *)
    - revert H0. autodestruct;
      (* removing failed expansions *)
      try (intros; eapply identity_basic_simu; inv H0; eauto; fail).
      autodestruct.

      (* splitting with one block *)
      * destruct p as [pro epi]. intros.
        exploit run_expanse_iblocks_forward_noloop; eauto.
        rewrite HMODE. congruence. intros (rs3' & EXEC7 & AGREESPL).
        rewrite <- iblock_istep_run_equiv in EXEC7.
        inv EXEC7.
        rewrite iblock_istep_run_equiv in EXEC0.
        rewrite iblock_istep_run_equiv in EXEC6.
        inv H0.

        (* execute ib2 *)
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs4' & EXEC2 & AGREE2).

        (* insert runs in step *)
        eexists. split. constructor. simpl.
        rewrite EXEC4. simpl.
        rewrite EXEC5. simpl.
        rewrite EXEC0. simpl.
        rewrite EXEC6. simpl.
        apply EXEC2. auto.

      (* splitting with loop *)
      * destruct p as [[[pro init] loop] epi]. intros.
        assert (cn' ct = cn ct + 2).
        2: exploit run_expanse_iblocks_forward_loop; eauto.
        2: inv H0; auto. 2: rewrite HMODE; congruence.
        1-3:
        inv H0;
        revert EQ1; autodestruct; intros; inv EQ1;
        revert EQ; autodestruct; intros; inv EQ0; simpl; lia.
        intros (rs4' & m5 & EXECP &
                rs5' & EXECI &
                rs6' & m6 & EXECL &
                rs7' & EXECE & AGREEE).
        inv H0.

        (* execute ib2 *)
        eapply iblock_step_preserv in EXEC2; eauto.
        destruct EXEC2 as (rs8' & EXEC2 & AGREE2).

        (* insert runs in step *)
        eexists. split.
        eapply (xp_branch_fresh ct 1); eauto; try lia.
        replace (1 + cn ct - 1) with (cn ct) by lia.
        constructor. simpl.
        rewrite EXEC4. simpl.
        rewrite EXEC5. simpl.
        rewrite EXECP. simpl.
        replace (cn ct) with (xpn x1) by lia.
        eapply EXECI.
        eapply (xp_branch_fresh ct 2); eauto; try lia.
        replace (2 + cn ct - 1) with (cn ct + 1) by lia.
        rewrite <- H2. simpl.
        replace (cn ct + 1) with (Pos.succ (xpn x1)) by lia. eauto.
        constructor. rewrite <- H2. simpl.
        rewrite EXECE. simpl.
        apply EXEC2. auto.

    Unshelve.
    all: apply dummy_block_classification.
  Qed.

  (*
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
    2: {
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
    destruct (split_memcpy_loop _ _ _ _) eqn:HSPL;
    try (eapply identity_basic_simu; inv EQ2; eauto).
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
   *)

End BTL_MemcpyExpansion.
