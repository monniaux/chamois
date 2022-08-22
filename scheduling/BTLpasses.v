Require Import Linking Errors Globalenvs Smallstep.
Require Import Coqlib RTL Maps.
Require Import RTLtoBTL RTLtoBTLproof.
Require Import BTLtoRTL BTLtoRTLproof.
Require Import BTL_Invariants.
Require Import BTL_BlockSimulation BTL_BlockSimulationproof.

(** * RTL to BTL passes *)

(** Translate from RTL to BTL with basic-blocks and synthetic nodes insertion *)
Module RTLtoBTL_BBlocksSNodesOracle <: RTLtoBTL_TranslationOracle.
  Axiom rtl2btl: RTL.function -> BTL.code * node * function_info * (PTree.t node).
  Extract Constant rtl2btl => "RTLtoBTLaux.rtl2btl_BBSN".
End RTLtoBTL_BBlocksSNodesOracle.

Module RTLtoBTL_BBlocksSNodesproof := RTLtoBTL_Translationproof RTLtoBTL_BBlocksSNodesOracle.

Module RTLtoBTL_BBlocksSNodes := RTLtoBTL_BBlocksSNodesproof.

(** Translate from RTL to BTL with superblocks *)
Module RTLtoBTL_SuperBlocksOracle <: RTLtoBTL_TranslationOracle.
  Axiom rtl2btl: RTL.function -> BTL.code * node * function_info * (PTree.t node).
  Extract Constant rtl2btl => "RTLtoBTLaux.rtl2btl_SB".
End RTLtoBTL_SuperBlocksOracle.

Module RTLtoBTL_SuperBlocksproof := RTLtoBTL_Translationproof RTLtoBTL_SuperBlocksOracle.

Module RTLtoBTL_SuperBlocks := RTLtoBTL_SuperBlocksproof.

(** * BTL to RTL passes *)

(** Translate from BTL to RTL *)
Module BTLtoRTL_ClassicOracle <: BTLtoRTL_TranslationOracle.
  Axiom btl2rtl: BTL.function -> RTL.code * node * (PTree.t node).
  Extract Constant btl2rtl => "BTLtoRTLaux.btl2rtl".
End BTLtoRTL_ClassicOracle.

Module BTLtoRTL_Classicproof := BTLtoRTL_Translationproof BTLtoRTL_ClassicOracle.

Module BTLtoRTL_Classic := BTLtoRTL_Classicproof.

(** * BTL Block Simulation passes *)

(** Lazy Code Transformations pass
    (operates over basic-blocks + synthetic nodes) *)
Module BTL_LazyCodeOracle <: BTL_BlockSimulationOracle.
  Axiom btl_optim_oracle: ValueDomain.romem -> BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "fun _ -> BTL_BlockOptimizer.btl_lazy_code_oracle".
End BTL_LazyCodeOracle.

Module BTL_LazyCodeproof := BTL_BlockSimulationproof BTL_LazyCodeOracle.

Module BTL_LazyCode := BTL_LazyCodeproof.

(** Superblocks scheduling pass *)
Module BTL_SchedulingOracle <: BTL_BlockSimulationOracle.
  Axiom btl_optim_oracle: ValueDomain.romem -> BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "fun _ -> BTL_BlockOptimizer.btl_scheduling_oracle".
End BTL_SchedulingOracle.

Module BTL_Schedulingproof := BTL_BlockSimulationproof BTL_SchedulingOracle.

Module BTL_Scheduling := BTL_Schedulingproof.

(** * BTL composed passes (to have a single RTL to RTL pass in the end) *)

Local Open Scope linking_scope.
Local Open Scope error_monad_scope.

(** Lazy Code Transformations composed passes:
    RTL -> BTL (basic-blocks + synthetic nodes) -> BTL (Lazy code optim) -> RTL
 *)
Module BTL_LazyCodePasses.

  Definition lazycode_passes :=
        mkpass RTLtoBTL_BBlocksSNodes.match_prog
    ::: mkpass BTL_LazyCode.match_prog
    ::: mkpass BTLtoRTL_Classic.match_prog
    ::: pass_nil _.

  Definition transf_program (p: RTL.program) : res RTL.program :=
    do btlp <- RTLtoBTL_BBlocksSNodes.transf_program p;
    do optp <- BTL_LazyCode.transf_program btlp;
    BTLtoRTL_Classic.transf_program optp.

End BTL_LazyCodePasses.

Module BTL_LazyCodePassesproof.

  Include BTL_LazyCodePasses.

  Definition match_prog := pass_match (compose_passes lazycode_passes).

  Lemma transf_program_match:
    forall p tp, transf_program p = OK tp -> match_prog p tp.
  Proof.
    intros p tp H.
    unfold transf_program in H. apply bind_inversion in H. destruct H.
    inversion_clear H. apply bind_inversion in H1. destruct H1.
    inversion_clear H.
    unfold match_prog; simpl.
    exists x; split. apply RTLtoBTL_BBlocksSNodes.transf_program_match; auto.
    exists x0; split. apply BTL_LazyCode.transf_program_match; auto.
    exists tp; split. apply BTLtoRTL_Classic.transf_program_match; auto.
    auto.
  Qed.

  Section PRESERVATION.

  Variable prog: RTL.program.
  Variable tprog: RTL.program.
  Hypothesis TRANSF: match_prog prog tprog.
  Let ge := Genv.globalenv prog.
  Let tge := Genv.globalenv tprog.

  Theorem transf_program_correct:
    forward_simulation (RTL.semantics prog) (RTL.semantics tprog).
  Proof.
    unfold match_prog in TRANSF. simpl in TRANSF.
    inv TRANSF. inv H. inv H1. inv H. inv H2. inv H.
    eapply compose_forward_simulations.
    { apply RTLtoBTL_BBlocksSNodes.transf_program_correct; eauto. }
    eapply compose_forward_simulations.
    { apply BTL_LazyCode.transf_program_correct; eauto. }
    apply BTLtoRTL_Classic.transf_program_correct; eauto.
  Qed.

  End PRESERVATION.

  Instance TransfBTL_LazyCodePasses: TransfLink match_prog := pass_match_link (compose_passes lazycode_passes).

End BTL_LazyCodePassesproof.

(** Superblocks scheduling composed passes:
    RTL -> BTL (superblocks) -> BTL (scheduled) -> RTL
 *)
Module BTL_SchedulingPasses.

  Definition sbscheduling_passes :=
        mkpass RTLtoBTL_SuperBlocks.match_prog
    ::: mkpass BTL_Scheduling.match_prog
    ::: mkpass BTLtoRTL_Classic.match_prog
    ::: pass_nil _.

  Definition transf_program (p: RTL.program) : res RTL.program :=
    do btlp <- RTLtoBTL_SuperBlocks.transf_program p;
    do optp <- BTL_Scheduling.transf_program btlp;
    BTLtoRTL_Classic.transf_program optp.

End BTL_SchedulingPasses.

Module BTL_SchedulingPassesproof.

  Include BTL_SchedulingPasses.

  Definition match_prog := pass_match (compose_passes sbscheduling_passes).

  Lemma transf_program_match:
    forall p tp, transf_program p = OK tp -> match_prog p tp.
  Proof.
    intros p tp H.
    unfold transf_program in H. apply bind_inversion in H. destruct H.
    inversion_clear H. apply bind_inversion in H1. destruct H1.
    inversion_clear H.
    unfold match_prog; simpl.
    exists x; split. apply RTLtoBTL_SuperBlocks.transf_program_match; auto.
    exists x0; split. apply BTL_Scheduling.transf_program_match; auto.
    exists tp; split. apply BTLtoRTL_Classic.transf_program_match; auto.
    auto.
  Qed.

  Section PRESERVATION.

  Variable prog: RTL.program.
  Variable tprog: RTL.program.
  Hypothesis TRANSF: match_prog prog tprog.
  Let ge := Genv.globalenv prog.
  Let tge := Genv.globalenv tprog.

  Theorem transf_program_correct:
    forward_simulation (RTL.semantics prog) (RTL.semantics tprog).
  Proof.
    unfold match_prog in TRANSF. simpl in TRANSF.
    inv TRANSF. inv H. inv H1. inv H. inv H2. inv H.
    eapply compose_forward_simulations.
    { apply RTLtoBTL_SuperBlocks.transf_program_correct; eauto. }
    eapply compose_forward_simulations.
    { apply BTL_Scheduling.transf_program_correct; eauto. }
    apply BTLtoRTL_Classic.transf_program_correct; eauto.
  Qed.

  End PRESERVATION.

  Instance TransfBTL_SchedulingPasses: TransfLink match_prog := pass_match_link (compose_passes sbscheduling_passes).

End BTL_SchedulingPassesproof.
