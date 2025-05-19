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

Local Open Scope bnd.
Local Open Scope xp_monad_scope.
Local Open Scope option_monad_scope.
Local Open Scope Z_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition extract_offset (ba: abarg reg) (iinfo: inst_info): K (reg * iblock) :=
    XPBIND r' <- fresh_reg;;
    match ba with
    | ABA r =>
        let ib := Bnop (Some iinfo) in
        ret (r, ib)
    | ABA_indexed r ofs =>
        let ib := Bop (Oaddimm ofs) (r :: nil) r' iinfo in
        ret (r', ib)
    | ABA_addrstack ofs =>
        XPBIND r' <- fresh_reg;;
        let ib := Bop (Oaddrstack ofs) nil r' iinfo in
        ret (r', ib)
    end.

  Local Open Scope positive_scope.

  Fixpoint split_list (chk: cpychunk) (fuel: nat): list positive :=
    let (al, ochk) := select_split chk in
    match fuel, ochk with
    | S n, Some chk' => al :: (split_list chk' n)
    | _, _ => al :: nil
    end.

  Definition comp_fuel (chk: cpychunk) := (Pos.to_nat (cpy_sz chk)).

  (*Definition chk_example := cpy None 80 1 (Some (7%Z, 8%Z)).
     Compute split_list chk_example (comp_fuel chk_example).*)

  Fixpoint split_prologue (l: list positive) :=
    match l with
    | al1 :: l' =>
        match l' with
        | al2 :: l'' =>
            if al1 =? al2
            then (nil, al1 :: l')
            else
              let (pr, next) := split_prologue l' in
              (al1 :: pr, next)
        | _ => (al1 :: nil, l')
        end
    | _ => (l, nil)
    end.

  Fixpoint split_epilogue (l: list positive) :=
    match l with
    | al1 :: l' =>
        match l' with
        | al2 :: l'' =>
            if al1 =? al2
            then
              let (pr, next) := split_epilogue l' in
              (al1 :: pr, next)
            else (al1 :: nil, l')
        | _ => (al1 :: nil, l')
        end
    | _ => (l, nil)
    end.

  Definition post_incr_block (r1 r2: reg) (incr: int) (iinfo: inst_info) (ni: iblock): iblock :=
    Bseq (Bop (Oaddimm_reg incr) (r1 :: nil) r1 iinfo)
      (Bseq (Bop (Oaddimm_reg incr) (r2 :: nil) r2 iinfo) ni).

  Fixpoint split_memcpy_loop (split: list positive) (pi: bool) (r1 r2: reg) (iinfo: inst_info) (fi: iblock): iblock :=
    match split with
    | al :: nil =>
        let cpib := Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo in
        if pi
        then Bseq cpib (post_incr_block r1 r2 (Int.repr (Zpos al)) iinfo fi)
        else Bseq cpib fi
    | al :: split' =>
        let ib := Bmemcpy (atomic al) (ABA r1 :: ABA r2 :: nil) iinfo in
        let ib' := split_memcpy_loop split' pi r1 r2 iinfo fi in
        Bseq ib (post_incr_block r1 r2 (Int.repr (Zpos al)) iinfo ib')
    | nil =>
        Bseq (Bnop (Some iinfo)) fi
    end.

  Definition expanse_big_loop (r1 r2 ri: reg) (pc1 pc2: positive)
                              (pr split ep: list positive) (splitl: Z) (bal: Z)
                              (iinfo: inst_info) (binfo: block_info) (nib: iblock) :=
    let ibcond := Bcond (Ccompimm Ceq Int.zero) (ri :: nil) (BF (Bgoto pc2) iinfo) (Bnop None) iinfo in
    let ibloop := Bseq ibcond (BF (Bgoto  pc1) iinfo) in
    let ibloop := Bseq (Bop (Oaddimm (Int.repr (-1))) (ri :: nil) ri iinfo) ibloop in
    let ibloop := post_incr_block r1 r2 (Int.repr bal) iinfo ibloop in
    let ibcpy := Bmemcpy (atomic (Z.to_pos bal)) (ABA r1 :: ABA r2 :: nil) iinfo in
    let ibloop := Bseq ibcpy ibloop in
    let ib := Bop (Ointconst (Int.repr splitl)) nil ri iinfo in
    let ib := Bseq ib (BF (Bgoto pc1) iinfo) in
    let ib := split_memcpy_loop pr true r1 r2 iinfo ib in
    let nib' := split_memcpy_loop ep false r1 r2 iinfo nib in
    (ib, ibloop, nib').

  Fixpoint split_traversal (ib: iblock) (fin: (positive * (positive -> iblock_info))) (binfo: block_info): K (iblock * (positive * (positive -> iblock_info))) :=
    match ib with
    | Bseq (Bmemcpy chk (a1 :: a2 :: nil) iinfo) nib =>
        let split := split_list chk (comp_fuel chk) in
        let (pr, split') := split_prologue split in
        let (split'', ep) := split_epilogue split' in
        let n := list_length_z split'' in
        XPBIND (r1, b1) <- extract_offset a1 iinfo;;
        XPBIND (r2, b2) <- extract_offset a2 iinfo;;
        if Z.leb n (optim_memcpy_expanse_loop ())
        then (* small memecpy *)
          XPBIND (nib', fin') <- split_traversal nib fin binfo;;
          let ib' := split_memcpy_loop split false r1 r2 iinfo nib' in
          ret (Bseq b1 (Bseq b2 ib'), fin')
        else (* big memcpy *)
          XPBIND ri <- fresh_reg;;
          XPBIND pc1 <- fresh_pc;;
          XPBIND pc2 <- fresh_pc;;
          let (pc, fi) := fin in
          XPBIND (nib', fin') <- split_traversal nib (pc + 2, fi) binfo;;
          (* this bal computation might be hard to prove *)
          let bal :=
            match cpy_bal chk with
            | Some bal => snd bal
            | None => cpy_al chk
            end in
          let '(ib', ibloop, nib'') := expanse_big_loop r1 r2 ri pc1 pc2 pr split'' ep n bal iinfo binfo nib in
          let (pc', fi') := fin' in
          ret (Bseq b1 (Bseq b2 ib'), (pc', fun i =>
            if i =? pc + 1 then mk_ibinfo ibloop binfo else
            if i =? pc + 2 then mk_ibinfo nib'' binfo else
            fi' i))
    | Bseq ib1 ib2 =>
        XPBIND (ib1', f1n) <- split_traversal ib1 fin binfo;;
        XPBIND (ib2', f2n) <- split_traversal ib2 f1n binfo;;
        ret (Bseq ib1' ib2', f2n)
    | _ => ret (ib, fin)
    end.

  Definition expanse (pc0: RTL.node) (ibf: iblock_info): K (positive -> iblock_info) :=
    XPBIND (ib', fin) <- split_traversal (entry ibf) (1, fun _ => ibf) (binfo ibf);;
    let (_, fi) := fin in
    ret (fun i =>
      if i =? 1 then mk_ibinfo ib' (binfo ibf) else
      fi i).

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin
    (PC: (fn_code (sf ct)) ! (cpc ct) = Some ib)
    (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = OK (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]),
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
    monadInv XPrun.
  Admitted.

End BTL_MemcpyExpansion.
