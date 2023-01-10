Require Import Linking Errors Globalenvs Smallstep.
Require Import Coqlib RTL Maps Compopts.
Require Import RTLtoBTL RTLtoBTLproof.
Require Import BTLtoRTL BTLtoRTLproof.
Require Import BTL_Invariants BTL_SEsimuref.
Require Import BTL_BlockSimulation BTL_BlockSimulationproof BTL_AnalysisLib.
Require BTL_ValueAnalysis BTL_ZIntervalAnalysis.

(** * RTL to BTL passes *)

(** Translate from RTL to BTL with basic-blocks *)
Module RTLtoBTL_BBlocksOracle <: RTLtoBTL_TranslationOracle.
  Axiom rtl2btl: RTL.function -> BTL.code * node * function_info * (PTree.t node).
  Extract Constant rtl2btl => "RTLtoBTLaux.rtl2btl_BB".
End RTLtoBTL_BBlocksOracle.

Module RTLtoBTL_BBlocksproof := RTLtoBTL_Translationproof RTLtoBTL_BBlocksOracle.

Module RTLtoBTL_BBlocks := RTLtoBTL_BBlocksproof.

(** Translate from RTL to BTL with basic-blocks *and* synthetic nodes insertion *)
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

(* TODO? MOVE *)
Lemma forward_simulation_refl l : forward_simulation l l.
Proof.
  apply forward_simulation_step with eq; intuition (subst; eauto).
Qed.

Definition pass_if {L : Language} (flag : unit -> bool) (p : Pass L L) : Pass L L :=
  if flag tt then p else pass_identity L.

Module BTL_NoAnalysis <: BTL_AnalysisPass.
   Definition transf_program (p : program) := p.
   Definition pass := pass_identity (Language_gen (Linker_prog fundef ())).
   
   Lemma transf_program_match p:
     pass p (transf_program p).
   Proof. reflexivity. Qed.

   Lemma transf_program_correct prog tprog:
     pass prog tprog ->
     forward_simulation (sem AnnotTrap prog) (sem AnnotTrap tprog).
   Proof. intros <-. apply forward_simulation_refl. Qed.
End BTL_NoAnalysis.

Module Type BTL_CondAnalysisConfig.
  Parameter btl_annotate_analysis : unit -> bool.
End BTL_CondAnalysisConfig.

Module BTL_CondAnalysis (C : BTL_CondAnalysisConfig) (A : BTL_AnalysisPass) <: BTL_AnalysisPass.
   Definition transf_program (p : program) :=
     if C.btl_annotate_analysis ()
     then A.transf_program p
     else p.
   Definition pass := pass_if C.btl_annotate_analysis A.pass.

   Lemma transf_program_match p:
     pass p (transf_program p).
   Proof.
     unfold pass, pass_if, transf_program.
     case C.btl_annotate_analysis.
     - apply A.transf_program_match.
     - reflexivity.
   Qed.

   Lemma transf_program_correct prog tprog:
     pass prog tprog ->
     forward_simulation (sem AnnotTrap prog) (sem AnnotTrap tprog).
   Proof.
     unfold pass, pass_if.
     case C.btl_annotate_analysis.
     - apply A.transf_program_correct.
     - intros <-. apply forward_simulation_refl.
   Qed.
End BTL_CondAnalysis.

(** Expansions (unfolding RTL pseudo-instructions) pass
    (can operates on any kind of btl block) *)
Module BTL_ExpansionsOracle <: BTL_BlockSimulationConfig.
  Axiom btl_optim_oracle: BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "BTL_BlockOptimizer.btl_expansions_oracle".
  Axiom btl_rrules: unit -> rrules_set.
  Extract Constant btl_rrules => "BTL_BlockOptimizer.btl_expansions_rrules".
End BTL_ExpansionsOracle. 

Module BTL_Expansionsproof := BTL_BlockSimulationCompproof BTL_ExpansionsOracle BTL_NoAnalysis.

Module BTL_Expansions := BTL_Expansionsproof.

(** Int promotion pass *)

Module BTL_IntPromotionOracle <: BTL_BlockSimulationConfig.
  Axiom btl_optim_oracle: BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "BTL_BlockOptimizer.btl_int_promotion_oracle".
  Definition btl_rrules (_ : unit) := RRpromotion.
End BTL_IntPromotionOracle.

Module BTL_IntPromotionAnalysis :=
  BTL_AnnotateAnalysis BTL_ZIntervalAnalysis.BTL_ZIntervalAADomain_Annotate.

Module BTL_IntPromotionproof :=
  BTL_BlockSimulationCompproof BTL_IntPromotionOracle BTL_IntPromotionAnalysis.

Module BTL_IntPromotion := BTL_IntPromotionproof.

Module ValueAnalysis_AnnotConfig <: BTL_ValueAnalysis.AnnotConfig.
  Definition conservative_bot : bool := true.
End ValueAnalysis_AnnotConfig.
Module ValueAnalysis_AnnotD := BTL_ValueAnalysis.BTL_ValueAADomain_Annotate ValueAnalysis_AnnotConfig.
Module ValueAnalysis_Annot := BTL_AnnotateAnalysis ValueAnalysis_AnnotD.

(** Lazy Code Transformations pass
    (operates over basic-blocks + synthetic nodes) *)
Module BTL_LazyCodeOracle <: BTL_BlockSimulationConfig.
  Axiom btl_optim_oracle: BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "BTL_BlockOptimizer.btl_lazy_code_oracle".
  Axiom btl_rrules: unit -> rrules_set.
  Extract Constant btl_rrules => "BTL_BlockOptimizer.btl_lazy_code_rrules".
  Axiom btl_annotate_analysis: unit -> bool.
  Extract Constant btl_annotate_analysis => "BTL_BlockOptimizer.btl_lazy_code_annotate_analysis".
End BTL_LazyCodeOracle.

Module BTL_LazyCodeAnalysis := BTL_CondAnalysis BTL_LazyCodeOracle ValueAnalysis_Annot.

Module BTL_LazyCodeproof := BTL_BlockSimulationCompproof BTL_LazyCodeOracle BTL_LazyCodeAnalysis.

Module BTL_LazyCode := BTL_LazyCodeproof.

(** Store motion *)

Module BTL_StoreMotionOracle <: BTL_BlockSimulationConfig.
  Axiom btl_optim_oracle: BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "BTL_BlockOptimizer.btl_store_motion_oracle".
  Definition btl_rrules (_ : unit) : rrules_set
    := RRstoreMotion.
End BTL_StoreMotionOracle.

Module BTL_StoreMotionproof := BTL_BlockSimulationCompproof BTL_StoreMotionOracle BTL_NoAnalysis.

Module BTL_StoreMotion := BTL_StoreMotionproof.

(** Superblocks scheduling pass *)
Module BTL_SchedulingOracle <: BTL_BlockSimulationConfig.
  Axiom btl_optim_oracle: BTL.function -> BTL.code * function_info * gluemap.
  Extract Constant btl_optim_oracle => "BTL_BlockOptimizer.btl_scheduling_oracle".
  Axiom btl_rrules: unit -> rrules_set.
  Extract Constant btl_rrules => "BTL_BlockOptimizer.btl_scheduling_rrules".
  Axiom btl_annotate_analysis: unit -> bool.
  Extract Constant btl_annotate_analysis => "BTL_BlockOptimizer.btl_scheduling_annotate_analysis".
End BTL_SchedulingOracle.

Module BTL_SchedulingAnalysis := BTL_CondAnalysis BTL_SchedulingOracle ValueAnalysis_Annot.

Module BTL_Schedulingproof := BTL_BlockSimulationCompproof BTL_SchedulingOracle BTL_SchedulingAnalysis.

Module BTL_Scheduling := BTL_Schedulingproof.

(** * BTL composed passes (to have a single RTL to RTL pass in the end) *)

Local Open Scope linking_scope.
Local Open Scope error_monad_scope.

(** Int Promotion pass:
    This pass aims to replace some int instruction by instructions on long, that are supported by the SR of
    the LCT pass. It is called before the move forwarding pass. *)

Module BTL_IntPromotionpasses.

  Definition prom_passes :=
    mkpass RTLtoBTL_BBlocks.match_prog
    ::: BTL_IntPromotion.pass
    ::: mkpass BTLtoRTL_Classic.match_prog
    ::: pass_nil _.
  
  Definition transf_program (p: RTL.program) : res RTL.program :=
    do p0 <- RTLtoBTL_BBlocks.transf_program p;
    do p1 <- BTL_IntPromotion.transf_program p0;
    BTLtoRTL_Classic.transf_program p1.

End BTL_IntPromotionpasses.

Module BTL_IntPromotionpassesproof.

  Include BTL_IntPromotionpasses.

  Definition match_prog := pass_match (compose_passes prom_passes).

  Lemma transf_program_match:
    forall p tp, transf_program p = OK tp -> match_prog p tp.
  Proof.
    intros p tp H. unfold transf_program in H; unfold match_prog, prom_passes.
    apply bind_inversion in H as (p0 & P0 & H).
    apply bind_inversion in H as (p1 & P1 & TP).
    exists p0; split. {
      apply RTLtoBTL_BBlocks.transf_program_match; auto. }
    exists p1; split. {
      apply BTL_IntPromotion.transf_program_match; auto. }
    exists tp; split. {
      apply BTLtoRTL_Classic.transf_program_match; auto. }
    reflexivity.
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
    revert TRANSF; unfold match_prog, prom_passes; simpl.
    intros (p0 & P0 & p1 & P1 & ? & P2 & ?); subst.
    apply compose_forward_simulations with (L2 := sem AnnotNone p0); [|
    apply compose_forward_simulations with (L2 := sem AnnotNone p1)  ].
    - revert P0; apply RTLtoBTL_BBlocks.transf_program_correct.
    - revert P1; apply BTL_IntPromotion.transf_program_correct.
    - revert P2; apply BTLtoRTL_Classic.transf_program_correct.
  Qed.

  End PRESERVATION.

  Global Instance TransfBTL_IntPromotionpasses: TransfLink match_prog := pass_match_link (compose_passes prom_passes).

End BTL_IntPromotionpassesproof.

(** Basic-blocks transformations composed passes:
    If Compopts.btl_bb is false, the pass is not called;
    Activated if either expansions, lct or store motion are on;
    Convert into BTL with basic-blocks, and with synthetic nodes
    only in the lct and store motion cases;
    LCT, store motion and expansion are applied sequentially and
    verified separately (not using the same set of rewriting rules);
    Code is translated back to RTL using the classical way.
   RTL -> BTL (BB \/ BBSN) -> BTL (Lazy code optim) -> BTL (Store motion) -> BTL (Expansed) -> RTL
 *)
Module BTL_BBpasses.

  Definition need_snodes (_ : unit) :=
    Compopts.optim_lct tt || Compopts.optim_store_motion tt.

  Definition bb_passes :=
    (if negb (need_snodes tt) then
      mkpass RTLtoBTL_BBlocks.match_prog
    else mkpass RTLtoBTL_BBlocksSNodes.match_prog)
    ::: pass_if Compopts.optim_lct BTL_LazyCode.pass
    ::: pass_if Compopts.optim_store_motion BTL_StoreMotion.pass
    ::: pass_if Compopts.optims_expanse BTL_Expansions.pass
    ::: mkpass BTLtoRTL_Classic.match_prog
    ::: pass_nil _.

  Definition transf_program (p: RTL.program) : res RTL.program :=
    assertion (Compopts.btl_bb tt);
    do btlp <- if negb (need_snodes tt) then
      RTLtoBTL_BBlocks.transf_program p
    else RTLtoBTL_BBlocksSNodes.transf_program p;
    do p1 <- if Compopts.optim_lct tt then
      BTL_LazyCode.transf_program btlp else OK btlp;
    do p2 <- if Compopts.optim_store_motion tt then
      BTL_StoreMotion.transf_program p1 else OK p1;
    do p3 <- if Compopts.optims_expanse tt then
      BTL_Expansions.transf_program p2 else OK p2;
    BTLtoRTL_Classic.transf_program p3.

End BTL_BBpasses.

Module BTL_BBpassesproof.

  Include BTL_BBpasses.

  Definition match_prog := pass_match (compose_passes bb_passes).

  Lemma transf_program_match:
    forall p tp, transf_program p = OK tp -> match_prog p tp.
  Proof.
    intros p tp H. unfold transf_program in H; unfold match_prog, bb_passes, pass_if.
    destruct btl_bb; simpl; [| discriminate H].
    apply bind_inversion in H as (btlp & P0 & H).
    apply bind_inversion in H as (p1   & P1 & H).
    apply bind_inversion in H as (p2   & P2 & H).
    apply bind_inversion in H as (p3   & P3 & TP).
    exists btlp; split. {
      destruct need_snodes.
      - apply RTLtoBTL_BBlocksSNodes.transf_program_match; auto.
      - apply RTLtoBTL_BBlocks.transf_program_match; auto. }
    exists p1; split. {
      destruct optim_lct; [|congruence].
      apply BTL_LazyCode.transf_program_match; auto. }
    exists p2; split. {
      destruct optim_store_motion; [|congruence].
      apply BTL_StoreMotion.transf_program_match; auto. }
    exists p3; split. {
      destruct optims_expanse; [|congruence].
      apply BTL_Expansions.transf_program_match; auto. }
    exists tp; split. {
      apply BTLtoRTL_Classic.transf_program_match; auto. }
    reflexivity.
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
    revert TRANSF; unfold match_prog, bb_passes, pass_if; simpl.
    intros (p1 & P1 & p2 & P2 & p3 & P3 & p4 & P4 & ? & P5 & ?); subst.
    apply compose_forward_simulations with (L2 := sem AnnotNone p1); [|
    apply compose_forward_simulations with (L2 := sem AnnotNone p2); [|
    apply compose_forward_simulations with (L2 := sem AnnotNone p3); [|
    apply compose_forward_simulations with (L2 := sem AnnotNone p4) ]]].
    - revert P1; case need_snodes; simpl.
      + apply RTLtoBTL_BBlocksSNodes.transf_program_correct.
      + apply RTLtoBTL_BBlocks.transf_program_correct.
    - revert P2; case optim_lct; simpl.
      + apply BTL_LazyCode.transf_program_correct.
      + intros ->. apply forward_simulation_refl.
    - revert P3; case optim_store_motion.
      + apply BTL_StoreMotion.transf_program_correct.
      + intros ->. apply forward_simulation_refl.
    - revert P4; case optims_expanse.
      + apply BTL_Expansions.transf_program_correct.
      + intros ->. apply forward_simulation_refl.
    - revert P5. apply BTLtoRTL_Classic.transf_program_correct.
  Qed.

  End PRESERVATION.

  Global Instance TransfBTL_BBpasses: TransfLink match_prog := pass_match_link (compose_passes bb_passes).

End BTL_BBpassesproof.

(** Superblocks scheduling composed passes:
    RTL -> BTL (superblocks) -> BTL (scheduled) -> RTL
 *)
Module BTL_SBpasses.

  Definition sbscheduling_passes :=
        mkpass RTLtoBTL_SuperBlocks.match_prog
    ::: BTL_Scheduling.pass
    ::: mkpass BTLtoRTL_Classic.match_prog
    ::: pass_nil _.

  Definition transf_program (p: RTL.program) : res RTL.program :=
    do btlp <- RTLtoBTL_SuperBlocks.transf_program p;
    do optp <- BTL_Scheduling.transf_program btlp;
    BTLtoRTL_Classic.transf_program optp.

End BTL_SBpasses.

Module BTL_SBpassesproof.

  Include BTL_SBpasses.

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
    revert TRANSF; unfold match_prog, sbscheduling_passes.
    intros (p1 & P1 & p2 & P2 & p3 & P3 & E3); simpl in E3; subst p3.
    eapply compose_forward_simulations.
    { apply RTLtoBTL_SuperBlocks.transf_program_correct; eauto. }
    eapply compose_forward_simulations.
    { apply BTL_Scheduling.transf_program_correct; eauto. }
    { apply BTLtoRTL_Classic.transf_program_correct; eauto. }
  Qed.

  End PRESERVATION.

  Global Instance TransfBTL_SBpasses: TransfLink match_prog := pass_match_link (compose_passes sbscheduling_passes).

End BTL_SBpassesproof.
