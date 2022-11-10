(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*              David Monniaux, CNRS, VERIMAG                          *)
(*                                                                     *)
(* *********************************************************************)

Require Import Coqlib.
Require Import BTL AnalysisDomain BTL_AnalysisLib ZIntervalAnalysis ZIntervalDomain.
Require Import Op Registers Integers Values Memory IntPromotionCommon IntPromotion.

Module AAD := ZIntervalAADomain BTL_IRspec.
Module AA  := BTL_AbstractAnalysis AAD.
Definition analyze : function -> Maps.PMap.t (option aenv) := AA.analyze tt.

(* Annotation *)

Module BTL_ZIntervalAADomain_Annotate <: BTL_AnalysisLib.BTL_AADomain_Annotate.
  Include AAD.
 
  Definition unreachable_inst_promotable (op : operation + condition) (args : list reg) : inst_promotion_info :=
    (* Using [intconst 0] since [promote_operation]/[promote_condition] do not expect the arguments to
       be [Ibot]. *)
    let fake_args := map (fun _ => intconst Int.zero) args in
    match op with
    | inl op   => IPromotableOp   (promote_operation op   fake_args)
    | inr cond => IPromotableCond (promote_condition cond fake_args)
    end.
  Definition unreachable_addr_aval : option ValueDomain.aval := None.

  Definition op_inst_promotable   (_ : prog_info) (aa : astate) (op : operation) (args : list reg)
    : inst_promotion_info :=
    IPromotableOp (promote_operation op (aregs aa args)).
  Definition cond_inst_promotable (_ : prog_info) (aa : astate) (cond : condition) (args : list reg)
    : inst_promotion_info :=
    IPromotableCond (promote_condition cond (aregs aa args)).
  Definition get_addr_aval (_ : prog_info) (_ : astate) (_ : addressing) (_ : list reg) : option ValueDomain.aval :=
    None.

  Section SOUNDNESS.
    Variables (pi : prog_info) (ge : genv) (gh : ghost_env) (sp : block) (rs : RTL.regset) (m : mem)
              (aa : astate).

  Lemma op_inst_promotable_correct op prom args
    (MATCH : asmatch pi ge gh sp rs m aa)
    (PROM : op_inst_promotable pi aa op args = IPromotableOp prom)
    (ALIVE : eval_operation ge (Vptr sp Ptrofs.zero) op rs##args m <> None):
    adp_op_promotable ge (Vptr sp Ptrofs.zero) m op prom rs##args.
  Proof.
    injection PROM as <-.
    unfold adp_op_promotable; intro sgn.
    pose proof (E := promote_operation_sound _ _ ge (Vptr sp Ptrofs.zero) m op (rs##args) (aregs aa args)).
    exploit E; eauto using aregs_sound.
    unfold promotable_op, promotable_op_strong.
    destruct eval_operation eqn:EVAL in ALIVE; [rewrite EVAL|congruence].
    exact (fun H => H).
  Qed.
  
  Lemma cond_inst_promotable_correct cond prom args
    (MATCH : asmatch pi ge gh sp rs m aa)
    (PROM : cond_inst_promotable pi aa cond args = IPromotableCond prom)
    (ALIVE : eval_condition cond rs##args m <> None):
    adp_cond_promotable m cond prom rs##args.
  Proof.
    injection PROM as <-.
    unfold adp_cond_promotable; intro sgn.
    pose proof (E := promote_condition_sound m cond (rs##args) (aregs aa args)).
    exploit E; eauto using aregs_sound.
    unfold promotable_cond, promotable_cond_strong.
    destruct eval_condition eqn:EVAL in ALIVE; [rewrite EVAL|congruence].
    exact (fun H => H).
  Qed.

  Lemma get_addr_aval_correct addr args a
    (MATCH : asmatch pi ge gh sp rs m aa)
    (EVAL  : eval_addressing ge (Vptr sp Ptrofs.zero) addr rs##args = Some a):
    vmatch_opt (Some gh) a (get_addr_aval pi aa addr args).
  Proof.
    simpl; trivial.
  Qed.

  End SOUNDNESS.

End BTL_ZIntervalAADomain_Annotate.
