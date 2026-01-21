Require Import Coqlib Integers.
Require Import AST RTL BTL Op.
Require Import Errors BTL_XP_Monad.
Require Import Program.
Require Import Compopts.
Require Import Registers.
Require Import Memcpy.
Require Import OptionMonad.

Local Open Scope xp_monad_scope.
Local Open Scope positive_scope.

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
      ret_err (msg "check_chk: al is <= 0")
  | _, Some (Zneg _, _) =>
      ret_err (msg "check_chk: bal offset is < 0")
  | _, Some (_, Zneg _) | _, Some (_, Z0) =>
      ret_err (msg "check_chk: bal is <= 0")
  | _, _ => ret ()
  end.

Function abort_backward (chk: cpychunk) :=
  match cpy_mode chk with
  | Some false =>
      ret_err (msg "expanse_iblocks_loop: backward mode invalid")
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

Definition chk_valid (chk: cpychunk): Prop :=
  (cpy_al chk > 0)%Z /\
  (match cpy_bal chk with
   | Some (ofs, bal) => (ofs >= 0 /\ bal > 0)%Z
   | None => True
   end).

Definition chk_prologue_finished (chk: cpychunk): Prop :=
  exists bal,
  (cpy_bal chk = Some (0%Z, bal) \/ (cpy_bal chk = None /\ cpy_al chk = bal))
  /\ (bal <= Zpos (cpy_sz chk))%Z.
