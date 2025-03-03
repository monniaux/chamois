Require Import Coqlib Integers.
Require Import AST RTL BTL Op Linking IPass.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import Program BPSet.
Require Import Maps.
Require Import Machregs Compopts.
Require Import MemcpyTypes.

Local Open Scope bnd.
Local Open Scope Z_scope.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition split_range (n: Z) (lb: Z) (ub: Z): (Z * option Z) :=
    match n >=? lb, n <=? ub with
    | true, true  => (n, None)
    | false, true => (lb, Some (n - lb))
    | _, _        => (ub, Some (n - ub))
    end.

  Definition split_offset (al: Z) (n: Z): K (Z * option Z) :=
    match Z_to_memcpy_typ al with
    | Some SZ1 | Some SZ4 =>
        if thumb tt
        then ret (split_range n (-255) 4095)
        else ret (split_range n (-4095) 4095)
    | Some SZ2 =>
        if thumb tt
        then ret (split_range n (-255) 4095)
        else ret (split_range n (-255) 255)
    | Some SZ8 =>
        if fpu tt || thumb tt
        then
          if (n mod 4) =? 0
          then ret (split_range n (-1020) 1020)
          else ret_err (msg "split_offset: offset is not a multiple of 4")
        else ret (split_range n (-255) 255)
    | None => ret_err (msg "split_offset: given alignment is invalid")
    end.

  Definition apply_offset (sba: sbarg) (n: Z) (al: Z)
                          (iinfo: inst_info): K (sbarg * option iblock) :=
    match sba with
    | SBA r =>
        XPBIND (n', nofs) <- split_offset al n;;
        match nofs with
        | None => ret (SBA_addptr (SBA r) (SBA_int (Int.repr n')), None)
        | Some nofs' =>
            XPBIND r' <- fresh_reg;;
            let ib := Bop (Oaddimm (Int.repr nofs')) (r :: nil) r' iinfo in
            ret (SBA_addptr (SBA r') (SBA_int (Int.repr n')), Some ib)
        end
    | SBA_addrstack ofs =>
        XPBIND (n', nofs) <- split_offset al (n + (Ptrofs.intval ofs));;
        match nofs with
        | None => ret (SBA_addrstack (Ptrofs.repr n'), None)
        | Some nofs' =>
            XPBIND r' <- fresh_reg;;
            let ib := Bop (Oaddrstack (Ptrofs.repr nofs')) nil r' iinfo in
            ret (SBA_addptr (SBA r') (SBA_int (Int.repr n')), Some ib)
        end
    | SBA_addptr (SBA r) (SBA_int m) =>
        XPBIND (n', nofs) <- split_offset al (n + (Int.intval m));;
        match nofs with
        | None => ret (SBA_addptr (SBA r) (SBA_int (Int.repr n')), None)
        | Some ofs' =>
            XPBIND r' <- fresh_reg;;
            let ib := Bop (Oaddimm (Int.repr ofs')) (r :: nil) r' iinfo in
            ret (SBA_addptr (SBA r') (SBA_int (Int.repr n')), Some ib)
        end
    | _ => ret_err (msg "apply_offset: given sbarg is invalid!")
    end.

  Fixpoint split_memcpy (n: nat) (al: Z) (args: list sbarg)
                        (iinfo: inst_info) (fi: iblock): K iblock :=
    match n, args with
    | S n, sba1 :: sba2 :: nil =>
        let i := (Z.of_nat n) * al in
        XPBIND (sba1', b1) <- apply_offset sba1 i al iinfo;;
        XPBIND (sba2', b2) <- apply_offset sba2 i al iinfo;;
        XPBIND ib' <- split_memcpy n al args iinfo fi;;
        let args' := (sba1' :: sba2' :: nil) in
        match b1, b2 with
        | Some b1, Some b2 =>
            ret (Bseq b1 (Bseq b2 (Bseq (Bmemcpy al al args' iinfo) ib')))
        | Some b, _ | _, Some b =>
            ret (Bseq b (Bseq (Bmemcpy al al args' iinfo) ib'))
        | _, _ => ret (Bseq (Bmemcpy al al args' iinfo) ib')
        end
    | _, _ => ret fi
    end.

Local Open Scope positive_scope.

  Fixpoint traverse_block (ib: iblock): K iblock :=
    match ib with
    | Bseq (Bmemcpy sz al args iinfo) fi =>
        let n := Z.to_nat (sz / al) in
        XPBIND ib' <- traverse_block fi;;
        split_memcpy n al args iinfo ib'
    | Bseq ib1 ib2 =>
        XPBIND ib1' <- traverse_block ib1;;
        XPBIND ib2' <- traverse_block ib2;;
        ret (Bseq ib1' ib2')
    | _ => ret ib
    end.

  Definition expanse (pc0: RTL.node) (ib: iblock_info): K (positive -> iblock_info) :=
    XPBIND ib' <- traverse_block (entry ib);;
    ret ((fun _ => mk_ibinfo ib' (binfo ib))).

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin
    (PC: (fn_code (sf ct)) ! (cpc ct) = Some ib)
    (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = OK (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]),
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
  Admitted.

End BTL_MemcpyExpansion.
