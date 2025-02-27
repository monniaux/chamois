Require Import Coqlib Integers.
Require Import AST RTL BTL Linking IPass.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import Program BPSet.
Require Import Maps.
Require Import Machregs Compopts.

Local Open Scope bnd.
Local Open Scope Z_scope.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition is_valid_offset (al: Z) (n: Z) :=
    match Z_to_memcpy_typ al with
    | Some SZ1 =>
        if thumb tt
        then (n >=? 0) && (n <=? 31)
        else (n >=? -4095) && (n <=? 4095)
    | Some SZ2 | Some SZ4 =>
        if thumb tt
        then (n >=? -255) && (n <=? 4095)
        else (n >=? -4095) && (n <=? 4095)
    | Some SZ8 =>
        if fpu tt || thumb tt
        then ((n mod 4) =? 0) && (n >=? -1020) && (n <=? 1020)
        else (n >=? -255) && (n <=? 255)
    | None => false
    end.

  Definition apply_offset (sba: sbarg) (i: Z) (al: Z) (iinfo: inst_info): res (sbarg * option iblock) :=
    match sba with
    | SBA r =>
        if is_valid_offset al i
        then OK (SBA_addptr (SBA r) (SBA_int (Int.repr i)), None)
        else OK (SBA_addptr (SBA r) (SBA_int (Int.repr i)), None)
    | SBA_addrstack ofs =>
        OK (SBA_addrstack (Ptrofs.add ofs (Ptrofs.repr i)), None)
    | SBA_addptr (SBA r) (SBA_int j) =>
        OK (SBA_addptr (SBA r) (SBA_int (Int.add (Int.repr i) j)), None)
    | _ => Error (msg "apply_offset: given sbarg is invalid!")
    end.

  Fixpoint split_memcpy (n: nat) (al: Z) (args: list sbarg) (iinfo: inst_info) (fi: iblock): res iblock :=
    match n, args with
    | S O, sba1 :: sba2 :: nil =>
        OK (Bseq (Bmemcpy al al args iinfo) fi)
    | S n, sba1 :: sba2 :: nil =>
        let i := (Z.of_nat n) * al in
        do (sba1', b1) <- apply_offset sba1 i al iinfo;
        do (sba2', b2) <- apply_offset sba2 i al iinfo;
        do ib' <- split_memcpy n al args iinfo fi;
        match b1, b2 with
        | Some b1, Some b2 => OK (Bseq b1 (Bseq b2 (Bseq (Bmemcpy al al (sba1' :: sba2' :: nil) iinfo) ib')))
        | Some b, _ | _, Some b => OK (Bseq b (Bseq (Bmemcpy al al (sba1' :: sba2' :: nil) iinfo) ib'))
        | _, _ => OK (Bseq (Bmemcpy al al (sba1' :: sba2' :: nil) iinfo) ib')
        end
    | _, _ => OK fi
    end.

Local Open Scope positive_scope.

  Fixpoint traverse_block (ib: iblock): K iblock :=
    match ib with
    | Bseq (Bmemcpy sz al args iinfo) fi =>
        let n := Z.to_nat (sz / al) in
        XPBIND ib' <- traverse_block fi;;
        match split_memcpy n al args iinfo ib' with
        | OK r => ret r
        | _ => ret_err (msg "error")
        end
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
    (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]), (* enable to apply AGREE on registers within [ib] *)
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
  Admitted.

End BTL_MemcpyExpansion.
