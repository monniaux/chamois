Require Import Coqlib Integers.
Require Import AST RTL BTL Op Linking IPass.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import Program BPSet.
Require Import Maps.
Require Import Machregs Compopts.
Require Import MemcpyTypes.

Local Open Scope bnd.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.

Local Open Scope positive_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition expanse (pc0: RTL.node) (ib: iblock_info): K (positive -> iblock_info) :=
    ret (fun _ => ib).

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
    assert (cxp ct 1 = (fun _ : positive => ib) 1) by (rewrite <- H0; auto). inv H.
    eapply identity_basic_simu; eauto.
  Qed.

End BTL_MemcpyExpansion.
