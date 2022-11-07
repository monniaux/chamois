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
 
  (* The promotion oracle expects that any instruction annotated as promotable is given a
     promotion by [promote_op]/[promote_condition]. We enforce this invariant even on dead code *)
  Definition unreachable_inst_promotable (op : operation + condition) : bool :=
    match op with
    | inl op   => match promote_op op with
                  | OpProm _ _ _ => true
                  | OpNoProm => false
                  end
    | inr cond => match promote_condition cond with
                  | Some _ => true
                  | None   => false
                  end
    end.
  Definition unreachable_addr_aval : option ValueDomain.aval := None.

  Definition is_op_inst_promotable   (_ : prog_info) (aa : astate) (op : operation) (args : list reg) : bool :=
    is_promotable_op op (aregs aa args).
  Definition is_cond_inst_promotable (_ : prog_info) (aa : astate) (cond : condition) (args : list reg) : bool :=
    is_promotable_condition cond (aregs aa args).
  Definition get_addr_aval (_ : prog_info) (_ : astate) (_ : addressing) (_ : list reg) : option ValueDomain.aval :=
    None.

  Section SOUNDNESS.
    Variables (pi : prog_info) (ge : genv) (gh : ghost_env) (sp : block) (rs : RTL.regset) (m : mem)
              (aa : astate).

  Lemma is_op_inst_promotable_correct op args
    (MATCH : asmatch pi ge gh sp rs m aa)
    (PROM : is_op_inst_promotable pi aa op args = true)
    (ALIVE : eval_operation ge (Vptr sp Ptrofs.zero) op rs##args m <> None):
    adp_op_promotable ge (Vptr sp Ptrofs.zero) m op rs##args.
  Proof.
    unfold adp_op_promotable.
    ecase promote_op_sound as (op' & pargs & pres & -> & P); eauto using aregs_sound.
    unfold promotable_op, promotable_op_strong in *.
    destruct eval_operation as [v|] eqn:V in ALIVE. 2:congruence.
    rewrite V. rewrite if_Some_iff in P. apply P in V as ->. reflexivity.
  Qed.
  
  Lemma is_cond_inst_promotable_correct cond args
    (MATCH : asmatch pi ge gh sp rs m aa)
    (PROM : is_cond_inst_promotable pi aa cond args = true)
    (ALIVE : eval_condition cond rs##args m <> None):
    adp_cond_promotable m cond rs##args.
  Proof.
    unfold adp_cond_promotable.
    ecase promote_condition_sound as (cond' & -> & P); eauto using aregs_sound.
    unfold promotable_condition, promotable_condition_strong in *.
    destruct eval_condition as [v|] eqn:V in ALIVE. 2:congruence.
    rewrite V. rewrite if_Some_iff in P. apply P in V as ->. reflexivity.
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
