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

  Fixpoint split_memcpy (n: nat) (al sz: Z) (args: list sbarg) (iinfo: inst_info) (fi: iblock): iblock :=
    match n with
    | O => fi
    | S n => Bseq (Bmemcpy al al args iinfo) (split_memcpy n al sz args iinfo fi)
    end.

  Fixpoint traverse_block (ib: iblock): iblock :=
    match ib with
    | Bseq (Bmemcpy sz al args iinfo) fi =>
        let n := Z.to_nat (sz / al) in
        split_memcpy n al sz args iinfo (traverse_block fi)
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
