Require Import Coqlib Maps.
Require Import Classes.Equivalence.
Require Import Registers.
Require Import RTL BTL.
Require Import BTL_SEsimuref BTL_SEtheory OptionMonad.
Require Import BTL_SEimpl_prelude.

Import Notations.
Import HConsing.
Import SvalNotations.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope lazy_bool_scope.
Local Open Scope option_monad_scope.
Local Open Scope impure.


Section CSASV_apply.
  (* The goal of this section is to prove that the evaluation of an invariant expressed as a CSASV
     can be implemented by applying sequentially the assignments on a [sistate]. *)

Record sis_is_fpasv_app (sis0 sis1 : sistate) (si : fpasv) : Prop := {
  SIA_HYP: sis1.(sis_hyp) = sis0.(sis_hyp);
  SIA_OK:  forall ctx, sis_ok ctx sis1 <-> sis_ok ctx sis0 /\ proj1_sig (si_ok_subst sis0 si) ctx;
  SIA_REG: forall r, sis1 r = match si r with
                              | Some sv => Some (sis_sv_subst sis0 sv)
                              | None    => sis0 r
                              end;
  SIA_MEM: sis1.(sis_smem) = sis0.(sis_smem);
}.

Lemma sis_is_fpasv_app_empty sis:
  sis_is_fpasv_app sis sis si_empty.
Proof.
  constructor; try reflexivity.
  intuition auto.
  intros ? [].
Qed.

Lemma sis_get_ireg_ir_subst sis0 sis1 ir si sv
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (GET: sis_get_ireg sis0 sis1 ir = Some sv):
  sv = sis_sv_subst sis0 (ir_subst (ext si) ir).
Proof.
  revert GET; unfold sis_get_ireg, ir_subst, sis_sv_subst.
  case force_input; simpl.
  + intros ->. reflexivity.
  + intros R1; apply SIA_REG with (r:=regof ir) in SIA; revert SIA; rewrite R1.
    unfold ext; case (si (regof ir)); simpl.
    * unfold sis_sv_subst. congruence.
    * intros <-; reflexivity.
Qed.

Lemma sis_get_ival_iv_subst sis0 sis1 iv si sv
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (GET: sis_get_ival sis0 sis1 iv = Some sv):
  sv = sis_sv_subst sis0 (iv_subst (ext si) iv).
Proof.
  revert GET; case iv as [ir|rop rargs]; simpl.
  - apply sis_get_ireg_ir_subst. apply SIA.
  - autodestruct; intros LMAP; injection 1 as <-.
    unfold rop_subst, sis_sv_subst.
    rewrite sv_subst_root_apply.
    f_equal.
    revert l LMAP. induction rargs; intro l; simpl.
    + congruence.
    + do 2 autodestruct; intros _ GET; injection 1 as <-; f_equal.
      * eapply sis_get_ireg_ir_subst; eauto.
      * eapply IHrargs; reflexivity.
Qed.

Lemma sia_set_si sis0 sis1 sis2 r iv si
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (SET : sis_set_ival r iv sis0 sis1 = Some sis2):
  sis_is_fpasv_app sis0 sis2 (si_set r (iv_subst (ext si) iv) si).
Proof.
  revert SET; unfold sis_set_ival; autodestruct; intro GET; injection 1 as <-.
  eapply sis_get_ival_iv_subst in GET as ->; eauto.
  inversion SIA; constructor; auto.
  - intros ctx; rewrite ok_set_sreg, SIA_OK0; unfold si_ok_subst; simpl.
    intuition (subst; eauto).
  - intros r0; simpl; unfold set_sreg, fset.
    case Reg.eq as [<-|]; auto.
Qed.

Lemma sis_exec_seq sis0 sis1 sis2 si (sq : list (reg*ival))
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (SEQ : sis_set_seq sq sis0 sis1 = Some sis2):
  sis_is_fpasv_app sis0 sis2 (exec_seq sq si).
Proof.
  revert sis1 sis2 si SIA SEQ. induction sq as [|(r, iv) tl]; intros sis1 sis2 si SI1; simpl.
  - injection 1 as <-. assumption.
  - autodestruct; intros.
    eapply IHtl; eauto.
    eapply sia_set_si; eauto.
Qed.

Program Definition sis_restrict_alive (out : reg -> bool) (sis : sistate) : sistate :=
  {|
    sis_hyp  := sis.(sis_hyp);
    sis_pre  := fun ctx => sis_ok ctx sis;
    sis_sreg := restrict_alive out (ext sis.(sis_sreg));
    sis_smem := sis.(sis_smem);
  |}.
Next Obligation.
  apply sis_ok_preserved.
Qed.

Lemma sis_restrict_alive_ok ctx out sis:
  sis_ok ctx (sis_restrict_alive out sis) <-> sis_ok ctx sis.
Proof.
  split; intros OK; try apply OK; constructor; try apply OK.
  intros r sv R.
  apply restrict_alive_Some in R as (R & _).
  apply ext_inv in R as [R | ->]; try discriminate.
  eapply OK in R; eauto.
Qed.

Definition alive_list (out : list reg) (r : reg) : bool :=
  in_dec Reg.eq r out.

Lemma tr_sis_siof ctx sis csi sis'
  (SEQ: sis_set_seq csi.(aseq) sis sis = Some sis'):
  let sis1 := tr_sis sis (siof csi) false in
  let sis2 := sis_restrict_alive (alive_list (Regset.elements csi.(outputs))) sis' in
  sistate_eq ctx sis1 sis2.
Proof.
  case (sis_exec_seq sis sis sis' si_empty csi.(aseq)) as [?]; try assumption.
    { apply sis_is_fpasv_app_empty. }
  simpl; constructor.
  - simpl. rewrite SIA_HYP0. reflexivity.
  - rewrite sis_restrict_alive_ok, SIA_OK0, ok_tr_sis.
    reflexivity.
  - intros r; do 2 (unfold siof, restrict_alive, alive_list, regset_in_dec; simpl).
    case in_dec as [|]. 2:reflexivity.
    unfold ext; rewrite SIA_REG0; simpl.
    constructor; autodestruct.
  - simpl. rewrite SIA_MEM0. reflexivity.
Qed.

End CSASV_apply.

Section TotalSistates.
  (* Operations on [sistate] that are total if all registers are live *)

Lemma ris_input_total ctx ris sis
  (RR: ris_refines_ok ctx ris sis)
  (INPUT: ris.(ris_input_init) = true):
  total_sreg sis.
Proof.
  intro r.
  apply REG_EQ with (r := r) in RR; revert RR.
  unfold ris_sreg_get; rewrite INPUT.
  autodestruct; inversion 2; congruence.
Qed.

Section Total2Sistate.
  Variables (sis0 sis1 : sistate).
  Hypothesis (T0 : total_sreg sis0) (T1 : total_sreg sis1).

  Lemma sis_get_ireg_total ir:
    alive (sis_get_ireg sis0 sis1 ir).
  Proof.
    unfold sis_get_ireg. case force_input; [apply T0|apply T1].
  Qed.

  Lemma sis_get_ival_total iv:
    alive (sis_get_ival sis0 sis1 iv).
  Proof.
    case iv as [ir|rop rargs]; simpl.
    - apply sis_get_ireg_total.
    - autodestruct; intros LMAP; exfalso; revert LMAP.
      induction rargs; simpl; repeat autodestruct. congruence.
      intro A; apply sis_get_ireg_total in A as [].
  Qed.

  Lemma sis_set_ival_total r iv:
    exists sis2,
      sis_set_ival r iv sis0 sis1 = Some sis2 /\
      total_sreg sis2.
  Proof.
    unfold sis_set_ival.
    specialize (sis_get_ival_total iv); autodestruct.
    eexists; split. reflexivity.
    apply set_sreg_total; auto.
  Qed.
End Total2Sistate.

Lemma sis_set_seq_total l (sis0 sis1 : sistate):
  total_sreg sis0 ->
  total_sreg sis1 ->
  exists sis2,
    sis_set_seq l sis0 sis1 = Some sis2 /\
    total_sreg sis2.
Proof.
  intros T0; revert sis1; induction l as [|(r,iv) tl]; simpl; intros; eauto.
  ecase sis_set_ival_total with (r:=r) (iv:=iv) as (sis2 & -> & T2); eauto.
Qed.
End TotalSistates.

Section SymbolicInvariants.

  Context `{HCF : HashConsingFcts}.
  Context `{HC : HashConsingHyps HCF}.
  Context `{RRULES: rrules_set}.

Section TrSingle.
  Variable (m : se_mode).

Definition hrs_sv_set r sv (hrs: ristate): ?? ristate :=
  RET (ris_sreg_set hrs (red_PTree_set r sv hrs)).

Definition hrs_ival_set (hrs hrs_old: ristate) (r: reg) (iv: ival): ?? ristate :=
  match iv with
  | Ireg ir =>
      DO sv <~ @hrs_ir_get HCF hrs hrs_old ir;;
      hrs_sv_set r sv hrs
  | Iop rop args => @hrs_rsv_set HCF HC RRULES m r args rop None hrs hrs_old
  end.

Lemma hrs_ival_set_spec ctx sis0 sis1 hrs hrs_old r iv
  (RR0: ris_refines_ok ctx hrs_old sis0)
  (RR1: ris_refines_ok ctx hrs     sis1):
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  exists sis2,
    sis_set_ival r iv sis0 sis1 = Some sis2 /\
    ris_refines m ctx hrs' sis2.
Proof.
  unfold hrs_ival_set, hrs_sv_set, sis_set_ival.
  case iv as [ir|rop args]; try wlp_seq; simpl.
  - intros sv GET.
    eapply hrs_ir_get_spec in GET as [?[GET]]; eauto; rewrite GET.
    eexists; split. reflexivity.
    apply ris_set_reg_refines; auto. apply ok_equivp_intro_eqv; split; intros _.
    + apply RR1.
    + intro; eapply sis_get_ireg_nofail in GET; eauto using SOK.
  - intros hrs' H.
    eapply hrs_rsv_set_spec in H as [sis2 [EQ REF]]; eauto.
    exists sis2.
    revert EQ; unfold sis_set_rop; autodestruct; auto.
Qed.

Lemma hrs_ival_set_rel hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  ris_rel m hrs hrs'.
Proof.
  unfold hrs_ival_set, hrs_sv_set; case iv as [|]; try wlp_seq; simpl.
  - intros ? _. constructor; simpl; try reflexivity.
    all:intros until ctx; rewrite <- ris_ok_set_sreg; auto.
  - intros hrs' ?; eapply hrs_rsv_set_rel; eauto.
Qed.

Global Opaque hrs_ival_set hrs_sv_set.

(** * Applying a sequence of invariant operations *)

Fixpoint exec_seq_imp (hrs hrs_old: ristate) (l: list (reg*ival)): ?? ristate :=
  match l with
  | nil => RET hrs
  | (r,iv)::l =>
      DO hrs' <~ hrs_ival_set hrs hrs_old r iv;;
      exec_seq_imp hrs' hrs_old l
  end.

Lemma exec_seq_imp_rel hrs hrs_old l:
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN
  ris_rel m hrs hrs'.
Proof.
  revert hrs. induction l as [|(r, iv)]; intros; simpl; wlp_seq.
  - reflexivity.
  - intros hrs2 H2 hrs3 H3.
    apply IHl in H3; eapply hrs_ival_set_rel in H2.
    etransitivity; eassumption.
Qed.

Lemma exec_seq_imp_spec ctx sis0 sis1 hrs hrs_old l
  (RR0: ris_refines_ok ctx hrs_old sis0)
  (RR1: ris_refines_ok ctx hrs     sis1):
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN
  (exists sis2,
    sis_set_seq l sis0 sis1 = Some sis2 /\
    ris_refines_ok ctx hrs' sis2)
  \/ (~ris_ok ctx hrs' /\
        (m.(se_ok_equiv) = true -> forall sis2, sis_set_seq l sis0 sis1 = Some sis2 -> ~sis_ok ctx sis2)).
Proof.
  revert sis1 hrs RR1; induction l as [|(r, iv) l]; intros; simpl; wlp_seq.
  - left; eauto.
  - intros hrs2 SET hrs3 SEQ.
    eapply hrs_ival_set_spec in SET as (sis2 & -> & RR2); eauto.
    apply ris_refines_case in RR2 as [RR2|(RKO & SKO)].
    + eapply IHl; eauto.
    + right; split.
      * intro; eapply exec_seq_imp_rel in SEQ; eapply RRL_OK in SEQ; eauto.
      * intros ? sis3 EQ3 OK3. apply SKO; auto.
        eapply sis_set_seq_rel in EQ3; apply EQ3; eauto.
Qed.
Global Opaque exec_seq_imp.

(** ** Building a tree from the compact invariants representation, only on live variables *)

Fixpoint build_alive_imp (loutputs: list reg) (hrs: ristate): ?? (PTree.t sval) :=
  match loutputs with
  | nil => RET (PTree.empty sval)
  | r :: tl =>
      DO sreg <~ build_alive_imp tl hrs;;
      DO hsv <~ @hrs_sreg_get HCF hrs r;;
      RET (PTree.set r hsv sreg)
  end.

Lemma build_alive_imp_spec ctx loutputs hrs sis r
  (RR: ris_refines_ok ctx hrs sis):
  WHEN build_alive_imp loutputs hrs ~> sreg THEN
  optsv_simu ctx (sreg ! r) (restrict_alive (alive_list loutputs) (ext sis) r).
Proof.
  induction loutputs as [|r0 tl]; simpl; wlp_seq.
  - reflexivity.
  - intros sreg REC hsv GET.
    apply  IHtl in REC.
    eapply hrs_sreg_get_spec in GET as [sv [EQ EV]]; eauto.
    unfold restrict_alive.
    rewrite !PTree.gsspec; case peq as [->|].
    + unfold alive_list; rewrite proj_sumbool_is_true by (simpl; tauto).
      unfold ext; rewrite EQ. constructor; exact EV.
    + rewrite REC.
      replace (alive_list (r0 :: tl) r) with (alive_list tl r)
        by (unfold alive_list, proj_sumbool; simpl; repeat autodestruct).
      reflexivity.
Qed.

Global Opaque build_alive_imp.

(** ** Applying a [csasv] *)

Definition tr_hrs_single (hrs: ristate) (csi: csasv): ?? ristate :=
  DO hrs' <~ exec_seq_imp hrs hrs csi.(aseq);;
  DO sreg <~ build_alive_imp (Regset.elements csi.(outputs)) hrs';;
  RET (ris_sreg_set hrs' sreg).

Lemma tr_hrs_single_rel hrs csi:
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_rel m hrs hrs'.
Proof.
  unfold tr_hrs_single; wlp_seq.
  intros hrs' SEQ ? _; apply exec_seq_imp_rel in SEQ as [?].
  constructor; simpl; try assumption; setoid_rewrite <- ris_ok_set_sreg; auto.
Qed.

Section TrSingleSpec.
  Variable (ctx : iblock_common_context).

Lemma tr_hrs_single_spec hrs sis csi
  (RR: ris_refines_ok ctx hrs sis)
  (T : total_sreg sis):
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_refines m ctx (ris_input_false hrs') (tr_sis sis (siof csi) false).
Proof.
  unfold tr_hrs_single; wlp_seq.
  intros hrs' SEQ sreg OUT.
  eapply exec_seq_imp_spec in SEQ as [(sis1 & SEQ & RR2)|(RERR & SERR)]; eauto.
  - eapply ris_refines_morph.
      { symmetry; eapply tr_sis_siof; eauto. }
    inversion RR2; eapply wref; constructor; try apply RR2.
    + rewrite <- ris_input_false_ok, <- ris_ok_set_sreg. assumption.
    + rewrite sis_restrict_alive_ok. assumption.
    + intro r; unfold ris_sreg_get; simpl.
      eapply build_alive_imp_spec with (r := r) in OUT; eauto.
      replace (SOME sv <- sreg ! r IN Some sv) with (sreg ! r)
        by autodestruct.
      apply OUT.
  - apply ris_refines_intro_not_ok.
    + rewrite <- ris_input_false_ok, <- ris_ok_set_sreg. assumption.
    + intro; split. apply RR.
      intro TR_OK.
      ecase (sis_set_seq_total) as (sis2 & SEQ & _); eauto.
      eapply SERR. assumption. exact SEQ.
      apply tr_sis_siof with (ctx:=ctx) in SEQ as [_ EQ_OK _ _].
      rewrite sis_restrict_alive_ok in EQ_OK; apply EQ_OK.
      apply TR_OK.
Qed.

Global Opaque tr_hrs_single.

(* The implementation of [tr_sis] with [input_init=true] can be deduced from the above properties. *)
Lemma tr_hrs_single_spec_input hrs sis csi
  (RR: ris_refines_ok ctx hrs sis)
  (INPUT: hrs.(ris_input_init) = true):
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_refines m ctx hrs' (tr_sis sis (siof csi) true).
Proof.
  intros hrs' TR.
  apply tr_hrs_single_rel in TR as REL; apply RRL_INPUT in REL; rewrite INPUT in REL.
  eapply tr_hrs_single_spec in TR; eauto using ris_input_total.
  inversion TR; apply ris_refines_intro;
    [|intros ROK _; apply ok_ref in TR; [|apply -> ris_input_false_ok; exact ROK];
      inversion TR; constructor].
  - apply (ok_equivp_morph OK_EQUIV); symmetry.
      reflexivity.
      2:apply ris_input_false_ok.
    split; intros []; constructor; simpl in *; auto.
    + intros r sv; specialize (OK_SREG r sv); revert OK_SREG; simpl; autodestruct.
    + intros r sv; autodestruct; intro csi_eq.
      * specialize (OK_SREG r sv); simpl in OK_SREG; rewrite csi_eq in OK_SREG. exact OK_SREG.
      * injection 1 as <-; simpl. congruence.
  - apply MEM_EQ.
  - intros r; generalize (REG_EQ r).
    unfold ris_sreg_get; simpl; repeat (autodestruct; intro); simpl;
    solve [ inversion 1 | reflexivity ].
Qed.

(* When [se_ok_check] is set, we obtain a [ris_refines_ok] refinement. *)
Theorem tr_hrs_single_correct hrs sis csi
  (RINIT: ris_input_init hrs = true)
  (SIM:   se_ok_check m = true)
  (RR:    ris_refines_ok ctx hrs sis):
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_refines_ok ctx (ris_input_false hrs') (tr_sis sis (siof csi) false).
Proof.
  intros hrs' TR; intros.
  eapply ris_input_total in RINIT; eauto.
  eapply tr_hrs_single_spec in TR as RR1; eauto.
  apply tr_hrs_single_rel in TR as [?]; rewrite SIM in RRL_OK_SI.
  eapply ok_ref; eauto.
  rewrite <- ris_input_false_ok; apply RRL_OK_SI; eauto using ROK.
Qed.


(* Compositions of [tr_hrs_single] used to implements [sis_history], [sis_target] and [sis_source] *)

Lemma sis_history_refines (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN
  ris_refines m ctx hrsH (sis_history csix) /\
  ris_input_init hrsH = true.
Proof.
  intros hrsH TR.
  apply tr_hrs_single_rel in TR as REL; apply RRL_INPUT in REL as <-.
  eapply tr_hrs_single_spec_input in TR; eauto using ris_refines_ok_empty.
Qed.

Lemma sis_target_refines csix hrsH
  (RR: ris_refines m ctx hrsH (sis_history csix)):
  WHEN tr_hrs_single hrsH (glue csix) ~> hrsHG THEN
  ris_refines m ctx (ris_input_false hrsHG) (sis_target csix) /\
  ris_input_init hrsH = ris_input_init hrsHG /\
  (ris_ok ctx hrsHG -> ris_ok ctx hrsH).
Proof.
  intros hrsHG TR.
  split. 2:apply tr_hrs_single_rel in TR; split; apply TR.
  apply ris_refines_case in RR as [RR|(RKO & SKO)].
  - eapply tr_hrs_single_spec in TR; eauto using tr_sis_total.
  - apply ris_refines_intro_not_ok.
    + intros ROK1; apply RKO.
      apply tr_hrs_single_rel in TR; apply TR.
      apply ris_input_false_ok; exact ROK1.
    + intro; split. apply SKO; auto.
      intro SOK1; apply SKO; auto.
      eapply sis_target_ok_sis_history; eauto.
Qed.

Lemma sis_source_refines csix hrsH hrsHG
  (SE_M: se_ok_equiv m = true)
  (RR1: ris_refines m ctx          hrsH           (sis_history csix))
  (RR2: ris_refines m ctx (ris_input_false hrsHG) (sis_target  csix))
  (RINIT_EQ: ris_input_init hrsH = ris_input_init hrsHG)
  (OK_IMP: ris_ok ctx hrsHG -> ris_ok ctx hrsH):
  ris_refines m ctx (ris_sreg_set hrsHG (ris_sreg hrsH)) (sis_source csix).
Proof.
  apply ris_refines_intro.
  - eapply ok_equivp_morph. eapply RR2.
    + reflexivity.
    + symmetry. apply sis_source_ok_sis_target.
    + rewrite <- ris_ok_set_sreg, <- ris_input_false_ok. reflexivity.
  - intros ROK SOK.
    apply ok_ref_si in RR1; auto. 2:apply sis_source_ok_sis_history; exact SOK.
    apply ok_ref_si in RR2; auto. 2:apply -> sis_source_ok_sis_target; exact SOK.
    constructor.
    1:apply RR2.
    all:intro r; unfold ris_sreg_get; simpl; rewrite <- RINIT_EQ; apply RR1.
Qed.

End TrSingleSpec.
End TrSingle.


(** ** Combining trees of invariant (union) for jumptables *)

Definition most_defined_sv_imp (sv1 sv2: sval): ?? sval :=
  DO b <~ phys_eq sv1 sv2;;
  if b then RET sv1
  else FAILWITH "most_defined_sv_imp: no most defined symbolic value".

Lemma most_defined_sv_imp_determ: forall sv1 sv2,
  WHEN most_defined_sv_imp sv1 sv2 ~> sv3 THEN
  WHEN most_defined_sv_imp sv1 sv2 ~> sv3' THEN
  sv3 = sv3'.
Proof.
  unfold most_defined_sv_imp; wlp_simplify.
Qed.
Hint Resolve most_defined_sv_imp_determ: core.

Lemma most_defined_sv_imp_eq_and: forall a1 a2 : sval,
  WHEN PTree.f_imp_mostdef most_defined_sv_imp (Some a1) (Some a2) ~> oa
  THEN Some a1 = oa /\ Some a2 = oa.
Proof.
  wlp_simplify.
Qed.
Hint Resolve most_defined_sv_imp_eq_and: core.
Global Opaque most_defined_sv_imp.


Definition tr_sreg_union (sreg1 sreg2: PTree.t sval): ?? PTree.t sval :=
  PTree.combine_imp_mostdef most_defined_sv_imp sreg1 sreg2.

Lemma tr_sreg_union_spec (sreg1 sreg2 : PTree.t sval) (r : reg) sv
  (GET : sreg1 ! r = Some sv \/ sreg2 ! r = Some sv):
  WHEN tr_sreg_union sreg1 sreg2 ~> sreg THEN
  sreg ! r = Some sv.
Proof.
  unfold tr_sreg_union; intros sreg RCb.
  destruct (sreg ! r) eqn:GET'.
  - f_equal.
    eapply PTree.gcombine_imp_mostdef_or_ok in RCb.
    apply RCb in GET; eauto.
  - exfalso; revert GET.
    apply PTree.gcombine_imp_mostdef_none_rev with (i:=r) in RCb; eauto.
    apply RCb in GET' as (-> & ->).
    intros [|]; congruence.
Qed.

(* This direction is needed only because of [fpa_wf] *)
Lemma tr_sreg_union_None (sreg1 sreg2 : PTree.t sval) (r : reg)
  (NONE1 : sreg1 ! r = None)
  (NONE2 : sreg2 ! r = None):
  WHEN tr_sreg_union sreg1 sreg2 ~> sreg THEN
  sreg ! r = None.
Proof.
  unfold tr_sreg_union; intros sreg RCb.
  eapply PTree.gcombine_imp_mostdef_none; eauto.
Qed.

Global Opaque tr_sreg_union.


Definition tr_ris_union (hrsL hrsR : ristate) : ??ristate :=
  DO sreg <~ tr_sreg_union hrsL.(ris_sreg) hrsR.(ris_sreg);;
  let ok_rsval_u := OKset.union hrsL.(ris_pre) hrsR.(ris_pre) in
  RET (ris_sreg_pre_set hrsR sreg ok_rsval_u).

Program Definition fpasv_union (siL siR : fpasv) : fpasv := {|
  fpa_ok  := siL.(fpa_ok) ++ siR.(fpa_ok);
  fpa_reg := fun r => match siL.(fpa_reg) r with Some sv => Some sv | None => siR.(fpa_reg) r end;
|}.
Next Obligation.
  rewrite in_app_iff.
  case (siL r) eqn:SI_L in H.
  - injection H as <-.
    apply fpa_wf in SI_L; tauto.
  - apply fpa_wf in H; tauto.
Qed.

Lemma tr_ris_union_spec ctx (siL siR : fpasv) (hrsL hrsR: ristate) sis
  (RINIT_R: ris_input_init hrsR = false)
  (RRR: ris_refines_ok ctx           hrsR         (tr_sis sis siR false))
  (RRL: ris_refines_ok ctx (ris_input_false hrsL) (tr_sis sis siL false)):
  WHEN tr_ris_union hrsL hrsR ~> hrs THEN
  exists si,
    si_le_on ctx sis siL si /\
    si_le_on ctx sis siR si /\
    ris_refines_ok ctx hrs (tr_sis sis si false) /\
    ris_input_init hrs = false.
Proof.
  unfold tr_ris_union; wlp_seq; intros sreg RU.
  exists (fpasv_union siL siR).
  split. 2:split. 3:split.
  - split. apply incl_appl, incl_refl.
    intros ? ?; simpl; intros ->; repeat esplit.
  - split. apply incl_appr, incl_refl.
    intros r sv_R SI_R; simpl; rewrite SI_R.
    case (siL r) as [sv_L|] eqn:SI_L; repeat esplit.
    eapply ris_refines_reg_some_si with (r:=r) in RRL as (sv_L' & HR_L & ?), RRR as (sv_R' & HR_R & ?).
      2,3:simpl; rewrite ?SI_L, ?SI_R; reflexivity.
    unfold ris_sreg_get in HR_L, HR_R.
    rewrite RINIT_R in HR_R; simpl in HR_L.
    apply elim_SOME_Some in HR_L as [? HR_L E_L], HR_R as [? HR_R E_R].
    injection E_L as ?; injection E_R as ?; subst.
    eapply tr_sreg_union_spec in RU as RU_L. 2:left;  eassumption.
    eapply tr_sreg_union_spec in RU as RU_R. 2:right; eassumption.
    unfold sval_eq_on; congruence.
  - constructor.
    + apply RRR.
    + constructor.
      * apply RRR.
      * simpl. apply OKset.eval_union; split; apply (conj RRL RRR).
    + apply SOK, ok_tr_sis in RRL as (OK0 & OKL), RRR as (_ & OKR).
      apply ok_tr_sis. split. apply OK0.
      intro; simpl; rewrite in_app_iff.
      intros [|]; [apply OKL | apply OKR]; auto.
    + apply RRR.
    + intro r.
      apply REG_EQ with (r:=r) in RRL, RRR; revert RRL RRR.
      unfold ris_sreg_get; simpl.
      rewrite RINIT_R.
      case (hrsL.(ris_sreg) ! r) eqn:HR_L, (siL r); inversion 1; [ intros _ |
      case (hrsR.(ris_sreg) ! r) eqn:HR_R, (siR r); inversion 1 ].
      * eapply tr_sreg_union_spec in RU as ->. 2:left; eassumption.
        constructor; auto.
      * eapply tr_sreg_union_spec in RU as ->. 2:right; eassumption.
        constructor; auto.
      * eapply tr_sreg_union_None in RU as ->; eauto.
  - apply RINIT_R.
Qed.
Global Opaque tr_ris_union.

(** ** Updating an hashed refined state by applying the invariant *)

Fixpoint tr_hrs_rec m (hrs: ristate) (lcsi: list csasv) {struct lcsi}: ?? ristate :=
  match lcsi with
  | nil =>
      DO hrs' <~ tr_hrs_single m hrs csi_empty;;
      RET (ris_input_false hrs')
  | csi :: nil =>
      DO hrs' <~ tr_hrs_single m hrs csi;;
      RET (ris_input_false hrs')
  | csi :: lcsi' =>
      DO hrsR <~ tr_hrs_rec m hrs lcsi';;
      DO hrsL <~ tr_hrs_single m hrs csi;;
      tr_ris_union hrsL hrsR
  end.

Lemma tr_hrs_rec_spec m lcsi ctx hrs sis
  (RINIT: ris_input_init hrs = true)
  (SIM:   se_ok_check m = true)
  (RR:    ris_refines_ok ctx hrs sis):
  WHEN tr_hrs_rec m hrs lcsi ~> hrs' THEN
  exists si,
    Forall (fun csi : csasv => si_le_on ctx sis csi si) lcsi /\
    ris_refines_ok ctx hrs' (tr_sis sis si false) /\
    ris_input_init hrs' = false.
Proof.
  induction lcsi as [|csi lcsi']; simpl tr_hrs_rec.
    2:destruct lcsi' as [|hd1 tl1]; [|set (lcsi' := hd1 :: tl1) in *; clearbody lcsi'; clear hd1 tl1].
    all:simpl; wlp_seq.
  - intros hrs' TR.
    eapply tr_hrs_single_correct in TR; eauto.
  - intros hrs' TR.
    eapply tr_hrs_single_correct in TR; eauto.
    do 3 econstructor; try reflexivity; eauto.
  - intros hrsR TRR hrsL TRL hrs' U.
    apply IHlcsi' in TRR as (si' & LE' & RR' & ?).
    eapply tr_hrs_single_correct in TRL as RRL; eauto.
    eapply tr_ris_union_spec in U as (si & LE_L & LE_R & ? & ?); eauto.
    exists si; do 2 constructor; eauto.
    eapply Forall_impl. 2:apply LE'.
    intros ? ->; auto.
Qed.
Global Opaque tr_hrs_rec.

(** ** Verifying that the input state has [ris_input_init] set to [true] *)

Definition chk_input_init hrs: ?? unit :=
  if ris_input_init hrs then RET tt else FAILWITH "chk_input_init: input_init is false".

(** * Appying an union of invariants *)

Definition tr_hrs m (hrs: ristate) (lcsi: list csasv): ?? ristate :=
  DO _ <~ chk_input_init hrs;;
  tr_hrs_rec (se_mode_set_ok_check m) hrs lcsi.

Lemma tr_hrs_spec m lcsi ctx hrs sis
  (RR: ris_refines_ok ctx hrs sis):
  WHEN tr_hrs m hrs lcsi ~> hrs' THEN
  exists si,
    Forall (fun csi : csasv => si_le_on ctx sis csi si) lcsi /\
    ris_refines_ok ctx hrs' (tr_sis sis si false).
Proof.
  unfold tr_hrs; wlp_simplify.
  eapply tr_hrs_rec_spec in Hexta as (si & U & RR1 & _); eauto.
Qed.
Global Opaque tr_hrs.


(** ** Applying invariant for a hashed refined state *)

Definition tr_sfv m hrs (gm_select: node -> csasv) sfv: ?? ristate :=
  match sfv with
  | Sgoto pc => tr_hrs m hrs [gm_select pc]
  | Scall sig svid args res pc =>
      if test_clobberable (gm_select pc) res then
        tr_hrs m hrs [(csi_remove res (gm_select pc))]
      else FAILWITH "ri_sfv: Scall res not clobberable"
  | Sbuiltin ef args bres pc =>
      match reg_builtin_res bres with
      | Some r =>
          if test_clobberable (gm_select pc) r then
            tr_hrs m hrs [(csi_remove r (gm_select pc))]
          else FAILWITH "ri_sfv: Sbuiltin res not clobberable"
      | None =>
          if test_csifreem (gm_select pc) then tr_hrs m hrs [gm_select pc]
          else FAILWITH "ri_sfv: Sbuiltin memory dependent"
      end
  | Stailcall sig svid args => tr_hrs m hrs []
  | Sreturn osv => tr_hrs m hrs []
  | Sjumptable sv lpc => tr_hrs m hrs (List.map (fun pc => gm_select pc) lpc)
  end.

Lemma tr_sfv_spec m ctx hrs sis gm sfv
  (RR: ris_refines_ok ctx hrs sis):
  WHEN tr_sfv m hrs gm sfv ~> hrs' THEN
  exists si,
    si_sfv ctx sis gm sfv si /\
    ris_refines_ok ctx hrs' (tr_sis sis si false).
Proof.
  unfold tr_sfv, si_sfv, si_sfv_set; repeat autodestruct;
  intros; try solve [wlp_simplify];
  intros hrs' TR;
  eapply tr_hrs_spec in TR as (si & U & RR'); eauto;
  exists si; (split; [split; [solve [auto]|]|exact RR']);
  intros si0 E; decompose [False ex and] E; subst si0;
  (eapply Forall_forall in U; [apply U | simpl; try apply in_map; tauto]).
Qed.
Global Opaque tr_sfv.


Fixpoint tr_hstate m (gm_select: node -> csasv) hst: ?? rstate :=
  match hst with
  | Sfinal hrs sfv =>
      DO hrs' <~ tr_sfv m hrs gm_select sfv;;
      RET (Sfinal hrs' sfv)
  | Scond cond args ifso ifnot =>
      DO ifso'  <~ tr_hstate m gm_select ifso;;
      DO ifnot' <~ tr_hstate m gm_select ifnot;;
      RET (Scond cond args ifso' ifnot')
  end.

Lemma tr_hstate_spec ctx m gm rs ris0 rfv sis0 sfv
  (ROUT : get_routcome ctx rs = sout ris0 rfv)
  (RFV  : sfv_simu ctx rfv sfv)
  (RR   : ris_refines_ok ctx ris0 sis0):
  WHEN tr_hstate m gm rs ~> rs' THEN
  exists si ris1,
    si_sfv ctx sis0 gm sfv si /\
    get_routcome ctx rs' = sout ris1 rfv /\
    ris_refines_ok ctx ris1 (tr_sis sis0 si false).
Proof.
  revert ROUT; induction rs; intro; simpl in *; wlp_seq; simpl.
  - intros rs' TR.
    injection ROUT as -> ->.
    setoid_rewrite <- si_sfv_morph. 2:eassumption.
    eapply tr_sfv_spec in TR as (si & ? & ?); eauto.
  - intros ifso' TR0 ifnot' TR1.
    destruct eval_scondition as [[|]|].
    + apply IHrs1; eauto.
    + apply IHrs2; eauto.
    + exfalso; injection ROUT as <- <-.
      apply ROK, ris_error_not_ok in RR as [ ].
Qed.
Global Opaque tr_hstate.

End SymbolicInvariants.
