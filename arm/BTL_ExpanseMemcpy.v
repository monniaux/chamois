Require Import Coqlib Integers.
Require Import AST RTL BTL Linking IPass.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import Program BPSet.
Require Import Maps.

Local Open Scope bnd.
Local Open Scope positive.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition apply_offset (sba: sbarg) (i: Z): sbarg :=
    match sba with
    | SBA r => SBA_addptr (SBA r) (SBA_int (Int.repr i))
    | SBA_addrstack ofs => SBA_addrstack (Ptrofs.add ofs (Ptrofs.repr i))
    | SBA_addptr (SBA r) (SBA_int j) => SBA_addptr (SBA r) (SBA_int (Int.add (Int.repr i) j))
    | _ => sba (* TODO: error monad *)
    end.

  Fixpoint split_memcpy (n: nat) (al: Z) (args: list sbarg) (iinfo: inst_info) (fi: iblock): iblock :=
    match n, args with
    | S O, sba1 :: sba2 :: nil =>
        Bseq (Bmemcpy al al args iinfo) fi
    | S n, sba1 :: sba2 :: nil =>
        let i := Z.mul (Z.of_nat n) al in
        let sba1' := apply_offset sba1 i in
        let sba2' := apply_offset sba2 i in
        let args' := sba1' :: sba2' :: nil in
        Bseq (Bmemcpy al al args' iinfo) (split_memcpy n al args iinfo fi)
    | _, _ => fi
    end.

  Fixpoint traverse_block (ib: iblock): iblock :=
    match ib with
    | Bseq (Bmemcpy sz al args iinfo) fi =>
        let n := Z.to_nat (sz / al) in
        split_memcpy n al args iinfo (traverse_block fi)
    | Bseq ib1 ib2 =>
        Bseq (traverse_block ib1) (traverse_block ib2)
    | _ => ib
    end.

  Definition expanse (pc0: RTL.node) (ib: iblock_info): K (positive -> iblock_info) :=
    let ib' := traverse_block (entry ib) in
    ret (fun _ => mk_ibinfo ib' (binfo ib)).

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin 
    (PC: (fn_code (sf ct)) ! (cpc ct) = Some ib)
    (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ib)] <= cr ct), (* enable to apply AGREE on registers within [ib] *)
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
  Admitted.

End BTL_MemcpyExpansion.
