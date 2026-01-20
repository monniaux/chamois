Require Import Coqlib.
Require Import BTL Op.
Require Import Errors BTL_XP_Monad BTL_XP_Monadproof.
Require Import BPSet.
Require Import Maps.
Require Import Machregs.
Require Import BTL_ExpanseMemcpy.

Local Open Scope bnd.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.
Local Open Scope positive_scope.

Module BTL_MemcpyExpansion <: BTL_Expansion.

  Definition expanse (pc0: RTL.node) (ib: iblock_info): K (positive -> iblock_info) :=
    BTL_ExpanseMemcpy.expanse pc0 ib.

  Definition basic_simu: forall junk (ct: basic_simu_ctx) ibf rs0 rs0' m0 rs1 m1 fin
    (XPrun: expanse (cpc ct) ibf (xps (cn ct) (cr ct)) = OK (cxp ct, xps (cn' ct) junk))
    (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ibf) rs0 m0 = Some (out rs1 m1 (Some fin)))
    (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
    (BND: [iblock_brs (entry ibf)] <= [fn_brs (sf ct)]),
    exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\
                 agree [fn_brs (sf ct)] rs1 rs1'.
  Proof.
    intros.
    monadInv XPrun.
    assert (cxp ct 1 = (fun _ : positive => ibf) 1) by (rewrite <- H0; auto). inv H.
    eapply identity_basic_simu; eauto.
  Qed.

End BTL_MemcpyExpansion.
