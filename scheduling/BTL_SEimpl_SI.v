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
  SIA_OK:  forall ctx, sis_ok ctx sis1 <-> sis_ok ctx sis0 /\ si_ok_subst sis0 si ctx;
  SIA_REG: forall r, sis1 r = match si r with
                              | Some sv => Some (sv_subst sis0.(sis_smem) sis0 sv)
                              | None    => sis0 r
                              end;
  SIA_MEM: sis1.(sis_smem) = sis0.(sis_smem);
}.

Lemma sis_is_fpasv_app_empty sis:
  sis_is_fpasv_app sis sis si_empty.
Proof.
  constructor; try reflexivity.
  intuition auto using si_ok_subst_empty.
Qed.

Lemma sis_get_ireg_ir_subst sis0 sis1 ir si sv
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (GET: sis_get_ireg sis0 sis1 ir = Some sv):
  sv = sv_subst sis0.(sis_smem) sis0 (ir_subst (ext si) ir).
Proof.
  revert GET; unfold sis_get_ireg, ir_subst.
  case force_input; simpl.
  + intros ->. reflexivity.
  + intros R1; apply SIA_REG with (r:=regof ir) in SIA; revert SIA; rewrite R1.
    unfold ext; case (si (regof ir)); simpl.
    * congruence.
    * intros <-; reflexivity.
Qed.

Lemma sis_get_ival_iv_subst sis0 sis1 iv si sv
  (SIA : sis_is_fpasv_app sis0 sis1 si)
  (GET: sis_get_ival sis0 sis1 iv = Some sv):
  sv = sv_subst sis0.(sis_smem) sis0 (iv_subst (ext si) iv).
Proof.
  revert GET; case iv as [ir|rop rargs]; simpl.
  - apply sis_get_ireg_ir_subst. apply SIA.
  - autodestruct; intros LMAP; injection 1 as <-.
    unfold rop_subst.
    assert (l_eq: l = lsv_subst sis0.(sis_smem) sis0 (lsvof (ext si) rargs)). {
      revert l LMAP. induction rargs; intro l; simpl.
      - congruence.
      - do 2 autodestruct; intros _ GET; injection 1 as <-; f_equal.
        + eapply sis_get_ireg_ir_subst; eauto.
        + eapply IHrargs; reflexivity.
    }
    rewrite l_eq; case rop; reflexivity.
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
  - intros r0; unfold set_sreg; simpl.
    case (Pos.eq_dec r r0) as [<-|]; [rewrite si_gss|rewrite si_gso]; auto.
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

Program Definition sis_build_alive (out : reg -> bool) (sis : sistate) : sistate :=
  {|
    sis_pre  := fun ctx => sis.(sis_pre) ctx /\ sreg_ok ctx sis;
    sis_sreg := fun r => ASSERT (out r) IN Some (ext sis.(sis_sreg) r);
    sis_smem := sis.(sis_smem);
  |}.
Next Obligation.
  rewrite sis_pre_preserved.
  unfold sreg_ok; setoid_rewrite eval_sval_preserved.
  reflexivity.
Qed.

Definition alive_list (out : list reg) (r : reg) : bool :=
  if in_dec Reg.eq r out then true else false.

Lemma sis_build_alive_ok ctx out sis:
  sis_ok ctx (sis_build_alive out sis) <-> sis_ok ctx sis.
Proof.
  unfold sis_build_alive; split; intros []; constructor; simpl in *; try tauto.
  intros r sv; autodestruct; injection 2 as <-; unfold ext.
  autodestruct; intro SISR. 2:simpl;congruence.
  eapply OK_SREG; eauto.
Qed.

Lemma tr_sis_siof sis csi sis'
  (SEQ: sis_set_seq csi.(aseq) sis sis = Some sis'):
  let sis1 := tr_sis sis (siof csi) false in
  let sis2 := sis_build_alive (alive_list (Regset.elements csi.(outputs))) sis' in
  (forall ctx, sis_ok ctx sis1 <-> sis_ok ctx sis2) /\
  (forall r, sis1.(sis_sreg) r = sis2.(sis_sreg) r) /\
  sis1.(sis_smem) = sis2.(sis_smem).
Proof.
  case (sis_exec_seq sis sis sis' si_empty csi.(aseq)) as [?]; try assumption.
    { apply sis_is_fpasv_app_empty. }
  simpl; split; [|split]; auto.
  - intros ctx. rewrite sis_build_alive_ok, SIA_OK0.
    split.
    + intros []; simpl in *; split.
      * constructor; tauto.
      * intro. apply OK_PRE.
    + intros [OK SI_OK].
      apply ok_tr_sis; unfold tr_sis_ok; auto.
  - intros r; unfold siof, si_apply; simpl.
    rewrite build_alive_spec; unfold alive_list; case in_dec as [|]. 2:reflexivity.
    unfold ext; rewrite SIA_REG0; unfold si_apply.
    autodestruct.
Qed.

End CSASV_apply.

Section TotalSistates.
  (* Operations on [sistate] that are total if all registers are live *)

Definition is_total_sistate (sis : sistate) : Prop :=
  forall (r : reg), alive (sis r).

Lemma sis_empty_total:
  is_total_sistate sis_empty.
Proof.
  intro; simpl; congruence.
Qed.

Lemma tr_sis_total sis si:
  is_total_sistate (tr_sis sis si true).
Proof.
  intro; simpl; autodestruct.
Qed.

Lemma ris_input_total ctx ris sis
  (RR: ris_refines_ok ctx ris sis)
  (INPUT: ris.(ris_input_init) = true):
  is_total_sistate sis.
Proof.
  intro r; apply ALIVE_EQ with (r:=r) in RR; rewrite <- RR.
  unfold ris_sreg_get; rewrite INPUT; autodestruct.
Qed.

Section Total2Sistate.
  Variables (sis0 sis1 : sistate).
  Hypothesis (T0 : is_total_sistate sis0) (T1 : is_total_sistate sis1).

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
      is_total_sistate sis2.
  Proof.
    unfold sis_set_ival.
    specialize (sis_get_ival_total iv); autodestruct.
    eexists; split. reflexivity.
    intro r0; simpl; autodestruct.
  Qed.
End Total2Sistate.

Lemma sis_set_seq_total l sis0 sis1:
  is_total_sistate sis0 ->
  is_total_sistate sis1 ->
  exists sis2,
    sis_set_seq l sis0 sis1 = Some sis2 /\
    is_total_sistate sis2.
Proof.
  intros T0; revert sis1; induction l as [|(r,iv) tl]; simpl; intros; eauto.
  ecase sis_set_ival_total with (r:=r) (iv:=iv) as (sis2 & -> & T2); eauto.
Qed.
End TotalSistates.

Section SymbolicInvariants.

  Context `{HCF : HashConsingFcts}.
  Context `{HC : HashConsingHyps HCF}.
  Context `{RRULES: rrules_set}.

Definition hrs_sv_set r sv (hrs: ristate): ?? ristate :=
  RET (ris_sreg_set hrs (red_PTree_set r sv hrs)).

Definition hrs_ival_set (hrs hrs_old: ristate) (r: reg) (iv: ival): ?? ristate :=
  match iv with
  | Ireg ir =>
      DO sv <~ @hrs_ir_get HCF hrs hrs_old ir;;
      hrs_sv_set r sv hrs
  | Iop rop args => @hrs_rsv_set HCF RRULES r args rop hrs hrs_old
  end.

Lemma hrs_ival_set_spec ctx sis0 sis1 hrs hrs_old r iv
  (RR0: ris_refines_ok ctx hrs_old sis0)
  (RR1: ris_refines_ok ctx hrs     sis1):
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  exists sis2,
    sis_set_ival r iv sis0 sis1 = Some sis2 /\
    ris_refines ctx hrs' sis2.
Proof.
  unfold hrs_ival_set, hrs_sv_set, sis_set_ival.
  case iv as [ir|rop args]; try wlp_seq; simpl.
  - intros sv GET.
    eapply hrs_ir_get_spec in GET as [?[GET]]; eauto; rewrite GET.
    eexists; split. reflexivity.
    apply ris_set_reg_refines; auto.
    intuition exfalso.
    eapply sis_get_ireg_nofail in GET; eauto using SOK.
  - intros hrs' H.
    eapply hrs_rsv_set_spec in H as [sis2 [EQ REF]]; eauto.
    exists sis2.
    revert EQ; unfold sis_tr_rop; autodestruct; auto.
Qed.

Lemma hrs_ival_set_rel hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  ris_rel hrs hrs'.
Proof.
  unfold hrs_ival_set, hrs_sv_set; case iv as [|]; try wlp_seq; simpl.
  - intros ? _. constructor; simpl; try reflexivity.
    all:intros until ctx; rewrite <- ris_ok_set_sreg; auto.
  - intros hrs' ?; eapply hrs_rsv_set_rel; eauto.
Qed.

Global Opaque hrs_ival_set hrs_sv_set.

(** * Applying symbolic invariants *)

Fixpoint exec_seq_imp (hrs hrs_old: ristate) (l: list (reg*ival)): ?? ristate :=
  match l with
  | nil => RET hrs
  | (r,iv)::l =>
      DO hrs' <~ hrs_ival_set hrs hrs_old r iv;;
      exec_seq_imp hrs' hrs_old l
  end.

Lemma exec_seq_imp_rel hrs hrs_old l:
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN
  ris_rel hrs hrs'.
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
  \/ (~ris_ok ctx hrs' /\ (forall sis2, sis_set_seq l sis0 sis1 = Some sis2 -> ~sis_ok ctx sis2)).
Proof.
  revert sis1 hrs RR1; induction l as [|(r, iv) l]; intros; simpl; wlp_seq.
  - left; eauto.
  - intros hrs2 SET hrs3 SEQ.
    eapply hrs_ival_set_spec in SET as [sis2 [-> RR2]]; eauto.
    case (ris_ok_dec ctx hrs2) as [OK|KO].
    + apply (ok_ref OK) in RR2.
      eapply IHl; eauto.
    + right; split.
      * intro; eapply exec_seq_imp_rel in SEQ; eapply RRL_OK in SEQ; eauto.
      * intros sis3 EQ3 OK3; apply KO; apply RR2.
        eapply sis_set_seq_okpreserv in EQ3; eauto.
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
  optsv_simu ctx (sreg ! r) ((build_alive (fun r' => ext sis r') loutputs) ! r).
Proof.
  induction loutputs as [|r0 tl]; simpl; wlp_seq.
  - reflexivity.
  - intros sreg REC hsv GET.
    apply  IHtl in REC.
    eapply hrs_sreg_get_spec in GET as [sv [EQ EV]]; eauto.
    rewrite !PTree.gsspec; destruct (peq r r0); [subst|].
    + unfold ext; rewrite EQ. constructor; exact EV.
    + apply REC.
Qed.

Global Opaque build_alive_imp.

(** ** Applying a [csasv] *)

Definition tr_hrs_single (hrs: ristate) (csi: csasv): ?? ristate :=
  DO hrs' <~ exec_seq_imp hrs hrs csi.(aseq);;
  DO sreg <~ build_alive_imp (Regset.elements csi.(outputs)) hrs';;
  RET (ris_sreg_set hrs' sreg).

Lemma tr_hrs_single_rel hrs csi:
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_rel hrs hrs'.
Proof.
  unfold tr_hrs_single; wlp_seq.
  intros hrs' SEQ ? _; apply exec_seq_imp_rel in SEQ as [?].
  constructor; simpl; try assumption; setoid_rewrite <- ris_ok_set_sreg; auto.
Qed.

Lemma tr_hrs_single_spec ctx hrs sis csi
  (RR: ris_refines_ok ctx hrs sis)
  (T : is_total_sistate sis):
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_refines ctx (ris_input_false hrs') (tr_sis sis (siof csi) false).
Proof.
  unfold tr_hrs_single; wlp_seq.
  intros hrs' SEQ sreg OUT.
  eapply exec_seq_imp_spec in SEQ as [(sis1 & SEQ & RR2)|(RERR & SERR)]; eauto.
  - apply tr_sis_siof in SEQ as (EQ_OK & EQ_REG & EQ_MEM).
    inversion RR2; eapply wref; constructor.
    4,5:intro r; rewrite EQ_REG; unfold ris_sreg_get; simpl;
        eapply build_alive_imp_spec with (r := r) in OUT; eauto;
        rewrite build_alive_spec in OUT; unfold alive_list;
        inversion OUT; revert H; autodestruct; simpl; try split; congruence.
    + rewrite <- ris_input_false_ok, <- ris_ok_set_sreg. assumption.
    + rewrite EQ_OK, sis_build_alive_ok. assumption.
    + simpl; simpl in EQ_MEM. rewrite MEM_EQ, EQ_MEM; reflexivity.
  - apply ris_refines_intro_not_ok.
    + rewrite <- ris_input_false_ok, <- ris_ok_set_sreg. assumption.
    + intros TR_OK.
      ecase (sis_set_seq_total) as (sis2 & SEQ & _); eauto.
      eapply SERR. exact SEQ.
      apply tr_sis_siof in SEQ as (EQ_OK & _ & _); specialize (EQ_OK ctx).
      rewrite sis_build_alive_ok in EQ_OK; apply EQ_OK.
      apply TR_OK.
Qed.

Global Opaque tr_hrs_single.

Lemma tr_hrs_single_spec_input ctx hrs sis csi
  (RR: ris_refines_ok ctx hrs sis)
  (INPUT: hrs.(ris_input_init) = true):
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  ris_refines ctx hrs' (tr_sis sis (siof csi) true).
Proof.
  intros hrs' TR.
  apply tr_hrs_single_rel in TR as REL; apply RRL_INPUT in REL; rewrite INPUT in REL.
  eapply tr_hrs_single_spec in TR; eauto using ris_input_total.
  inversion TR; apply ris_refines_intro;
    [|intros ROK _; apply ok_ref in TR; [|apply -> ris_input_false_ok; exact ROK];
      inversion TR; constructor].
  - rewrite <- ris_input_false_ok in OK_EQUIV; rewrite <- OK_EQUIV.
    split; intros []; constructor; simpl in *; auto.
    + intros r sv; specialize (OK_SREG r sv); revert OK_SREG; simpl; autodestruct.
    + intros r sv; autodestruct; intro csi_eq.
      * specialize (OK_SREG r sv); simpl in OK_SREG; rewrite csi_eq in OK_SREG. exact OK_SREG.
      * injection 1 as <-; simpl. congruence.
  - apply MEM_EQ.
  - intros r; unfold ris_sreg_get; simpl; repeat autodestruct; split; congruence.
  - intros r; specialize (ALIVE_EQ r); specialize (REG_EQ r); revert ALIVE_EQ REG_EQ.
    unfold ris_sreg_get; simpl; repeat autodestruct; simpl.
    + intros _ _ [_ C]; exfalso. lapply C; congruence.
    + intros _ _ _ [C _]; exfalso. lapply C; congruence.
Qed.

(** ** Verifying that the input state has [ris_input_init] set to [true] *)

Definition chk_input_init hrs: ?? unit :=
  if ris_input_init hrs then RET tt else FAILWITH "chk_input_init: input_init is false".

Definition chk_si_mode hrs: ?? unit :=
  if si_mode hrs then RET tt else FAILWITH "chk_si_mode: si_mode is false".

Lemma chk_si_mode_correct hrs:
  WHEN chk_si_mode hrs ~> _ THEN
  si_mode hrs = true.
Proof. wlp_simplify. Qed.
Global Opaque chk_si_mode.
Hint Resolve chk_si_mode_correct: wlp.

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

Definition tr_sreg_union (sreg1 sreg2: PTree.t sval): ?? PTree.t sval :=
  PTree.combine_imp_mostdef most_defined_sv_imp sreg1 sreg2.

(** ** Updating an hashed refined state by applying the invariant
       NOTE that unlike in theory, here we use the same function for
       every final value.
*)

Fixpoint tr_hrs_rec (hrs: ristate) (lcsi: list csasv) {struct lcsi}: ?? ristate :=
  match lcsi with
  | nil => DO hrs' <~ tr_hrs_single hrs csi_empty;; RET (ris_input_false hrs')
  | csi :: nil => DO hrs' <~ tr_hrs_single hrs csi;; RET (ris_input_false hrs')
  | csi :: lcsi' =>
      DO hrs_r <~ tr_hrs_rec hrs lcsi';;
      DO hrs_l <~ tr_hrs_single hrs csi;;
      DO sreg <~ tr_sreg_union (hrs_l.(ris_sreg)) (hrs_r.(ris_sreg));;
      let ok_rsval_u := hrs_l.(ok_rsval) ++ hrs_r.(ok_rsval) in
      RET (ris_sreg_ok_set hrs_r sreg ok_rsval_u)
  end.

Definition tr_hrs (hrs: ristate) (lcsi: list csasv): ?? ristate :=
  DO _ <~ chk_input_init hrs;;
  DO _ <~ chk_si_mode hrs;;
  DO hrs' <~ tr_hrs_rec hrs lcsi;;
  RET hrs'.


Lemma sis_history_refines ctx (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN
  ris_refines ctx hrsH (sis_history csix)
  /\ ris_input_init hrsH = true
  /\ ris_smem hrsH = fSinit
  /\ si_mode hrsH = false.
Proof.
  intros hrsH TR.
  apply tr_hrs_single_rel in TR as REL; inversion REL as [<- <- <- _ _].
  eapply tr_hrs_single_spec_input in TR; eauto using ris_refines_ok_empty.
Qed.

Lemma sis_invariants_refines ctx (csix: invariants) hrsH:
  WHEN tr_hrs_single hrsH (glue csix) ~> hrsHG THEN forall
  (RR: ris_refines ctx hrsH (sis_history csix))
  (RINIT: ris_input_init hrsH = true)
  (MEM_EQ: ris_smem hrsH = fSinit),
  ris_refines ctx hrsHG (sis_invariants csix)
  /\ ris_smem hrsHG = fSinit
  /\ ris_input_init hrsHG = true
  /\ (ris_ok ctx hrsHG -> ris_ok ctx hrsH)
  /\ (ris_ok ctx hrsHG -> forall r, (ris_sreg hrsHG) ! r = None <-> (glue csix r) = None).
Proof.
  intros hrsHG TR; intros.
  apply tr_hrs_single_rel in TR as REL; inversion REL as [<- ? <- ? ?].
  split; [|do 3 (split; auto)].
  - constructor.
    + unfold sis_invariants; split.
      1:intros SOK; apply ok_ref_si in RR; [|apply tr_sis_okpreserv in SOK; apply SOK].
      2:intros ROK; apply ok_ref    in RR; [|apply RRL_OK in ROK; apply ROK].
      all:eapply tr_hrs_single_spec_input in TR; eauto;
          apply OK_EQUIV in TR; apply TR; assumption.
    + intros ROK; apply ok_ref in RR; [|apply RRL_OK in ROK; apply ROK].
      eapply tr_hrs_single_spec_input in TR; eauto.
      exact (ok_ref ROK TR).
  - intros ROK; apply ok_ref in RR; [|apply RRL_OK in ROK; apply ROK].
    eapply tr_hrs_single_spec in TR; eauto. 2:apply tr_sis_total.
    apply ok_ref in TR. 2:apply -> ris_input_false_ok; exact ROK.
    intro r; eapply ALIVE_EQ with (r:=r) in TR; revert TR.
    unfold ris_sreg_get; simpl; repeat autodestruct.
    + split; congruence.
    + intros _ _ [C _]; exfalso; lapply C; congruence.
Qed.

Lemma sis_source_refines ctx csix hrsH hrsHG
  (RR1: ris_refines ctx hrsH (sis_history csix))
  (RR2: ris_refines ctx hrsHG (sis_invariants csix))
  (MEM_EQ1: ris_smem hrsHG = fSinit)
  (MEM_EQ2: ris_smem hrsHG = ris_smem hrsH)
  (RINIT_EQ: ris_input_init hrsHG = ris_input_init hrsH)
  (OK_IMP: ris_ok ctx hrsHG -> ris_ok ctx hrsH)
  :ris_refines ctx (ris_sreg_set hrsHG (ris_sreg hrsH)) (sis_source csix).
Proof.
  unfold sis_history, sis_invariants, sis_source.
  apply ris_refines_intro.
  - apply OK_EQUIV in RR2.
    split; intros OK; inversion OK.
    + apply sis_source_ok_sis_history in OK as SOKh.
      apply sis_source_ok_sis_invariants in OK as SOKinvs; auto.
      apply ris_ok_set_sreg. apply RR2. assumption.
    + apply ris_ok_set_sreg in OK.
      apply sis_invariants_ok_sis_source. apply RR2. assumption.
  - intros ROK1 _.
    apply ris_ok_set_sreg in ROK1; apply OK_IMP in ROK1.
    apply (ok_ref ROK1) in RR1 as [].
    constructor.
    + simpl; rewrite MEM_EQ1; simpl; congruence.
    + intro r; unfold ris_sreg_set, ris_sreg_get in *; simpl in *.
      rewrite RINIT_EQ, <- ALIVE_EQ. reflexivity.
    + intro r; unfold ris_sreg_set, ris_sreg_get in *; simpl in *.
      rewrite RINIT_EQ, REG_EQ; auto.
Qed.

Lemma sis_target_refines ctx csix hrsH hrsHG
  (RR1: ris_refines ctx hrsH  (sis_history    csix))
  (RR2: ris_refines ctx hrsHG (sis_invariants csix))
  (MEM_EQ1: ris_smem hrsHG = fSinit)
  (MEM_EQ2: ris_smem hrsHG = ris_smem hrsH)
  (RINIT_EQ: ris_input_init hrsHG = ris_input_init hrsH)
  (GLUE_ALIVE: ris_ok ctx hrsHG -> forall r, (ris_sreg hrsHG) ! r = None <-> (glue csix r) = None)
  :ris_refines ctx (ris_input_false hrsHG) (sis_target csix).
Proof.
  unfold sis_history, sis_invariants, sis_source.
  apply ris_refines_intro.
  - apply OK_EQUIV in RR2.
    split; intros OK; inversion OK.
    + apply sis_target_ok_sis_history in OK as SOKh.
      apply sis_target_ok_sis_invariants in OK as SOKinvs; auto.
      rewrite <- ris_input_false_ok.
      apply RR2. assumption.
    + apply ris_input_false_ok in OK.
      apply sis_invariants_ok_sis_target.
      apply RR2. assumption.
  - intros ROK1 _.
    apply ris_input_false_ok in ROK1; auto.
    apply (ok_ref ROK1) in RR2 as [].
    specialize (GLUE_ALIVE ROK1).
    constructor.
    + simpl; rewrite MEM_EQ1; simpl; congruence.
    + intro r; unfold ris_sreg_set, ris_sreg_get in *; simpl in *.
      apply ris_input_false_ok in ROK1; auto. split; repeat autodestruct;
      rewrite GLUE_ALIVE || rewrite <- GLUE_ALIVE; congruence.
    + intro r; unfold ris_sreg_set, ris_sreg_get in *; simpl in *.
      repeat autodestruct.
      2,3: rewrite GLUE_ALIVE || rewrite <- GLUE_ALIVE; congruence.
      intros CSIR GETR; specialize (REG_EQ r).
      rewrite CSIR, GETR in REG_EQ; auto.
Qed.

(** Grouping together properties about the consistency
    of invariants application on a symbolic internal state. *)
Record tr_hrs_coherent ctx (hrs0 hrs: ristate) (sis: sistate) (si: fpasv) : Prop := {
  ALIVE: forall r : positive, hrs r = None -> si r = None;
  REG: forall r sv1 sv2, hrs r = Some sv1 -> si r = Some sv2 ->
       eval_sval ctx sv1 = eval_sval ctx (sv_subst (sis_smem sis) sis sv2);
  TRSOK: tr_sis_ok ctx sis si;
  RR: ris_refines ctx hrs (tr_sis sis si false);
  OKINCL: ris_ok ctx hrs -> ris_ok ctx hrs0 }.

Lemma tr_hrs_coherent_morph [ctx hrs0 hrs1 sis fp0 fp1]:
  fpa_eq fp0 fp1 ->
  tr_hrs_coherent ctx hrs0 hrs1 sis fp0 <-> tr_hrs_coherent ctx hrs0 hrs1 sis fp1.
Proof.
  revert fp0 fp1; eassert (Sym : _). 2:{
    intros fp0 fp1 EQ; split.
    + apply (Sym fp0 fp1 EQ).
    + apply Sym. symmetry; apply EQ.
  }
  intros fp0 fp1 FPA_EQ []; inversion FPA_EQ as [FPA_OK_EQ FPA_REG_EQ]; constructor; auto;
    unfold si_apply, tr_sis_ok, si_ok_subst in *;
    try setoid_rewrite <- FPA_REG_EQ;
    try setoid_rewrite <- FPA_OK_EQ;
    auto.
  - apply (ris_refines_morph (tr_sis_morph FPA_EQ)); auto.
Qed.

Theorem tr_hrs_single_correct hrs csi:
  WHEN tr_hrs_single hrs csi ~> hrs' THEN forall ctx sis
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (RR: ris_refines_ok ctx hrs sis),
  tr_hrs_coherent ctx hrs (ris_input_false hrs') sis csi.
Proof.
  intros hrs' TR; intros.
  eapply ris_input_total in RINIT; eauto.
  eapply tr_hrs_single_spec in TR as RR1; eauto.
  apply tr_hrs_single_rel in TR as [?]; rewrite SIM in RRL_OK_SI.
  apply ok_ref in RR1. 2:{
    rewrite <- ris_input_false_ok.
    apply RRL_OK_SI; eauto using ROK.
  }
  inversion RR1.
  constructor.
  - intros r H; specialize (ALIVE_EQ r); revert ALIVE_EQ; rewrite H.
    unfold tr_sis; simpl; autodestruct.
    intros _ [C _]; exfalso; lapply C; congruence.
  - intros r ? ? HRS CSI; specialize (REG_EQ r); revert REG_EQ.
    simpl; rewrite HRS, CSI; inversion 1; reflexivity.
  - intros _; apply OK_PRE in SOK; simpl in SOK; case SOK as (_ & _ & SOK); exact SOK.
  - apply wref. apply RR1.
  - rewrite <- ris_input_false_ok; auto.
Qed.


Lemma ris_ok_tr_update_app ctx rsvalsL rsvalsR hrs sreg:
  ris_ok ctx (ris_sreg_ok_set hrs sreg rsvalsL) ->
  ris_ok ctx (ris_sreg_ok_set hrs sreg rsvalsR) ->
  ris_ok ctx (ris_sreg_ok_set hrs sreg (rsvalsL ++ rsvalsR)).
Proof.
  unfold ris_sreg_ok_set; intros ROKL ROKR.
  inv ROKL; inv ROKR; constructor; auto; simpl; intros sv HIN.
  apply in_app_or in HIN; destruct HIN; auto.
Qed.

Lemma combine_tr_sis_ok_preserv ctx sis siL siR si
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  (TRSIS_R : tr_sis_ok ctx sis siR)
  (TRSIS_L : tr_sis_ok ctx sis siL)
  :tr_sis_ok ctx sis si.
Proof.
  unfold tr_sis_ok, si_ok_subst, union2_si in *.
  destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [FPAOK FPAREG].
  induction (fpa_reg siL) using PTree.tree_ind; induction (fpa_reg siR) using PTree.tree_ind; simpl.
  all:
    intros SOK sv HIN; rewrite FPAOK in HIN;
    apply in_app_or in HIN; destruct HIN; auto.
Qed.

Lemma combine_sis_ris_none ctx (siL siR si: fpasv) hrsL hrsR sis r
  (RINIT_R: ris_input_init hrsR = false)
  (ROKR: ris_ok ctx hrsR)
  (ROKL: ris_ok ctx (ris_input_false hrsL))
  (ALIVE_EQ_R: ris_ok ctx hrsR ->
    forall r, hrsR r = None <-> tr_sis sis siR false r = None)
  (ALIVE_EQ_L: ris_ok ctx (ris_input_false hrsL) ->
    forall r, (ris_input_false hrsL) r = None <-> tr_sis sis siL false r = None)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  si r = None ->
  sreg ! r = None.
Proof.
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  wlp_simplify; exploit PTree.gcombine_mostdef_none_rev; eauto; intros (HNL & HNR).
  assert (TRHNR: tr_sis sis siR false r = None) by (simpl; unfold si_apply; rewrite HNR; auto).
  assert (TRHNL: tr_sis sis siL false r = None) by (simpl; unfold si_apply; rewrite HNL; auto).
  apply H0 in TRHNR; apply H1 in TRHNL.
  replace (ris_input_false hrsL r) with ((ris_sreg hrsL)!r) in TRHNL by
  ( unfold ris_sreg_get, ris_input_false; simpl; autodestruct).
  replace (hrsR r) with ((ris_sreg hrsR)!r) in TRHNR
  by (unfold ris_sreg_get; rewrite RINIT_R; autodestruct).
  exploit PTree.gcombine_imp_mostdef_none; eauto.
Qed.

Lemma combine_ris_sis_none ctx sis (siL siR si: fpasv) (hrsR hrsL: ristate) r
  (RINIT_R: ris_input_init hrsR = false)
  (ALIVE_R : forall r : positive, hrsR r = None -> siR r = None)
  (ALIVE_L : forall r : positive, ris_input_false hrsL r = None -> siL r = None)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  sreg ! r = None ->
  si r = None.
Proof.
  wlp_simplify. exploit PTree.gcombine_imp_mostdef_none_rev; eauto; intros (HNL & HNR).
  specialize ALIVE_R with r; specialize ALIVE_L with r; unfold si_apply in *.
  replace (hrsR r) with ((ris_sreg hrsR)!r) in ALIVE_R by
  (unfold ris_sreg_get; rewrite HNR, RINIT_R; auto).
  replace (ris_input_false hrsL r) with ((ris_sreg hrsL)!r) in ALIVE_L by
  ( unfold ris_sreg_get, ris_input_false; simpl; rewrite HNL; auto).
  apply ALIVE_R in HNR; apply ALIVE_L in HNL.
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  exploit PTree.gcombine_mostdef; eauto; rewrite HNL, HNR; simpl; auto.
Qed.

Lemma combine_imp_ok_exists_r (hrsR: ristate) (siR: fpasv) r s
  (RINIT_R: ris_input_init hrsR = false)
  (SIR: siR ! r = Some s)
  (ALIVE_R: forall r, hrsR r = None -> siR r = None)
  :exists sv, hrsR r = Some sv.
Proof.
  unfold ris_sreg_get. autodestruct. eauto.
  intros. exploit ALIVE_R; unfold ris_sreg_get; rewrite RINIT_R.
  - rewrite EQ; auto.
  - unfold si_apply; congruence. 
Qed.

Lemma combine_imp_ok_exists_l hrsL (siL: fpasv) r s
  (SIR: siL r = Some s)
  (ALIVE_L: forall r, ris_input_false hrsL r = None -> siL r = None)
  :exists sv, ris_input_false hrsL r = Some sv.
Proof.
  unfold ris_sreg_get, ris_input_false in *; simpl in *.
  destruct ((ris_sreg hrsL)!r) eqn:REM.
  - exists s0; auto.
  - specialize ALIVE_L with r. rewrite REM in ALIVE_L.
    exploit ALIVE_L; auto. congruence.
Qed.

Lemma combine_imp_eval_eq ctx (siL siR si: fpasv) (hrs0 hrsL hrsR: ristate) sis r s1 s2
  (SIR: si ! r = Some s1)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrs0 hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx hrs0 (ris_input_false hrsL) sis siL)
  (UNION2SI : union2_si ctx sis siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  forall (SRR: sreg ! r = Some s2),
  eval_sval ctx s2 = eval_sval ctx (sv_subst (sis_smem sis) sis s1).
Proof.
  inv TRCR; inv TRCL.
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  wlp_simplify. exploit PTree.gcombine_mostdef_ok; eauto.
  unfold PTree.f_mostdef, most_defined_sv. repeat autodestruct; intros; inv H.
  1,3:
    exploit (combine_imp_ok_exists_r hrsR siR); eauto; intros (svR & HSR);
    assert (HSRT: (ris_sreg hrsR)!r=Some svR) by
    ( generalize HSR; clear HSR; unfold ris_sreg_get; simpl; rewrite RINIT_R; autodestruct);
    eapply REG0; eauto; exploit PTree.gcombine_imp_mostdef_or_ok; eauto;
    intros; subst; auto.
  exploit (combine_imp_ok_exists_l hrsL siL); eauto; intros (svL & HSL);
  assert (HSLT: (ris_sreg hrsL)!r=Some svL) by
  (generalize HSL; clear HSL; unfold ris_sreg_get, ris_input_false; simpl; autodestruct);
  eapply REG1; eauto; exploit PTree.gcombine_imp_mostdef_or_ok; eauto;
  intros; subst; auto.
Qed.

Theorem tr_sreg_union_correct ctx (siL siR si: fpasv) (hrs0 hrsL hrsR: ristate) sis
  (SOK: sis_ok ctx sis)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrs0 hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx hrs0 (ris_input_false hrsL) sis siL)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  :WHEN tr_sreg_union (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  tr_hrs_coherent ctx hrs0 (ris_sreg_ok_set hrsR sreg (ok_rsval hrsL ++ ok_rsval hrsR)) sis si.
Proof.
  inversion TRCR; inversion TRCL.
  eapply combine_tr_sis_ok_preserv in UNION2SI as TRSIS; eauto.
  unfold tr_sreg_union; wlp_simplify; inversion RR0; subst; inversion RR1; subst.
  apply (ok_tr_sis ctx sis siR false) in SOK as SOKR; auto.
  apply (ok_tr_sis ctx sis siL false) in SOK as SOKL; auto.
  apply OK_EQUIV  in SOKR as ROKR. case (REF  ROKR) as [?].
  apply OK_EQUIV0 in SOKL as ROKL. case (REF0 ROKL) as [?].
  constructor; auto.
  - intros; eapply combine_ris_sis_none; eauto.
    generalize H; clear H; unfold ris_sreg_ok_set, ris_sreg_get; simpl.
    rewrite RINIT_R; autodestruct.
  - intros; eapply combine_imp_eval_eq; eauto.
    generalize H; clear H; unfold ris_sreg_ok_set, ris_sreg_get; simpl.
    rewrite RINIT_R; autodestruct.
  - apply ris_refines_intro; [|intros ROKLR; constructor].
    + split; [| rewrite ok_tr_sis; auto ]. intros TRSOK.
      rewrite OK_EQUIV in SOKR; rewrite OK_EQUIV0 in SOKL; inv SOKR; inv SOKL.
      apply ris_ok_tr_update_app; econstructor; simpl; eauto.
    + simpl. apply REF.
      rewrite <- OK_EQUIV, ok_tr_sis; auto.
    + split; unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT_R; autodestruct; intros SIR _.
      * exploit combine_ris_sis_none; eauto.
        intros ->; reflexivity.
      * autodestruct; exploit combine_sis_ris_none; eauto; simpl; congruence.
    + unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT_R; intros; repeat autodestruct.
      * unfold eval_osv.
        intros. eapply combine_imp_eval_eq; eauto.
      * intros; exploit combine_sis_ris_none; eauto; congruence.
      * intros; exploit combine_ris_sis_none; eauto; congruence.
Qed.

Theorem tr_sreg_union_nofail ctx (siL siR si: fpasv) (hrs0 hrsL hrsR: ristate) sis
  :WHEN tr_sreg_union (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN forall
  (SOK: sis_ok ctx sis)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrs0 hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx hrs0 (ris_input_false hrsL) sis siL)
  (UNION2SI: union2_si ctx sis siL siR = None),
  False.
Proof.
  unfold tr_sreg_union, union2_si; wlp_simplify.
  destruct (union2_si_gen _ _ _ _); simpl in *; subst.
  exploit PTree.fcombine_mostdef; eauto; intros.
  unfold most_defined_sv, symbolic_eq.
  inv TRCL; inv TRCR. unfold si_apply in *.
  destruct (ris_input_false hrsL i) eqn:EQSIL; [| apply ALIVE0 in EQSIL; congruence ].
  destruct (hrsR i) eqn:EQSIR; [| apply ALIVE1 in EQSIR; congruence ].
  exploit PTree.gcombine_imp_mostdef_and_ok; eauto.
  - revert EQSIL; revert EQSIR; unfold ris_input_false, ris_sreg_get.
    simpl; repeat autodestruct; intros. inv EQSIL; inv EQSIR. intuition eauto.
  - intros SIEQ; subst. erewrite <- REG0; eauto. erewrite <- REG1; eauto.
    autodestruct. destruct (Values.Val.eq v v) eqn: EQV; simpl; congruence.
Qed.
Global Opaque tr_sreg_union.

Lemma tr_hrs_coherent_preserved ctx: forall hrs0 hrs sis si,
  tr_hrs_coherent (bcctx1 ctx) hrs0 hrs sis si
  <-> tr_hrs_coherent (bcctx2 ctx) hrs0 hrs sis si.
Proof.
  split; constructor; inv H; auto;
  unfold tr_sis_ok, si_ok_subst in *; intros;
  try (rewrite <- !sis_ok_preserved in * || rewrite -> !sis_ok_preserved in *);
  try (rewrite <- !eval_sval_preserved in * || rewrite -> !eval_sval_preserved in *);
  eauto.
  all:try solve [apply ris_refines_preserved; auto].
  all:apply ris_ok_preserved; apply OKINCL0; apply ris_ok_preserved; assumption.
Qed.

Definition ctx_switch_prop ctx1 ctx2 :=
  exists ctx, (ctx1 = bcctx1 ctx) /\ (ctx2 = bcctx2 ctx).

Lemma ctx_switch_prop_refl ctx:
  ctx_switch_prop ctx ctx.
Proof.
  destruct ctx.
  unshelve eexists;cycle 1. 2:econstructor.
  unfold bcctx1, bcctx2; simpl; split; reflexivity.
  reflexivity.
Qed.

Ltac destruct_ctx_sw hctx := destruct hctx as [ctx [HCTX1 HCTX2]]; subst; auto.

Lemma tr_hrs_coherent_csi_si_empty ctx hrs0 hrs sis:
  tr_hrs_coherent ctx hrs0 hrs sis csi_empty ->
  tr_hrs_coherent ctx hrs0 hrs sis si_empty.
Proof.
  apply tr_hrs_coherent_morph. apply fpa_eq_csi_si_empty.
Qed.

Lemma tr_hrs_coherent_csi_si ctx hrs0 hrs sis (csi: csasv) (si: fpasv)
  (FPAEQ: fpa_eq (siof csi) si)
  (SOK: sis_ok ctx sis)
  (TRC: tr_hrs_coherent ctx hrs0 hrs sis csi)
  :tr_hrs_coherent ctx hrs0 hrs sis si.
Proof.
  clear SOK.
  apply (tr_hrs_coherent_morph FPAEQ). exact TRC.
Qed.
Hint Resolve tr_hrs_coherent_csi_si_empty tr_hrs_coherent_csi_si: core.

Theorem tr_hrs_single_correct_ctx csi: forall ctx1 ctx2 si hrs sis
  (FPAEQ: fpa_eq (siof csi) si)
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (RR: ris_refines_ok ctx1 hrs sis)
  (HCTX: ctx_switch_prop ctx1 ctx2),
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  tr_hrs_coherent ctx2 hrs (ris_input_false hrs') sis si.
Proof.
  intros; wlp_simplify; inversion RR0.
  exploit tr_hrs_single_correct; eauto; intuition.
  destruct_ctx_sw HCTX; rewrite <- tr_hrs_coherent_preserved; eauto.
Qed.

Theorem tr_hrs_rec_correct lcsi: forall ctx1 ctx2 si hrs sis
  (UNION: union_si ctx2 sis lcsi = Some si)
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (RR: ris_refines_ok ctx1 hrs sis)
  (HCTX: ctx_switch_prop ctx1 ctx2),
  WHEN tr_hrs_rec hrs lcsi ~> hrs' THEN
  tr_hrs_coherent ctx2 hrs hrs' sis si
  /\ ris_input_init hrs' = false.
Proof.
  induction lcsi; intros; inv UNION; inversion RR0; simpl.
  - wlp_xsimplify ltac:(eauto with wlp); intros.
    exploit tr_hrs_single_correct; eauto; intuition.
    destruct_ctx_sw HCTX; rewrite <- tr_hrs_coherent_preserved; auto.
  - destruct lcsi.
    + wlp_simplify; exploit tr_hrs_single_correct_ctx; eauto.
      exploit (union_si_single ctx2 sis a si); eauto.
    + generalize H0; clear H0; autodestruct; intros UNION COMBINE.
      wlp_simplify. exploit tr_hrs_single_correct; eauto; intros TRCL.
      destruct_ctx_sw HCTX.
      rewrite sis_ok_preserved in SOK.
      exploit (tr_sreg_union_correct (bcctx2 ctx) a f si hrs exta0 exta sis); eauto.
      rewrite <- tr_hrs_coherent_preserved; auto.
Qed.

Lemma tr_hrs_rec_nofail lcsi: forall ctx1 ctx2 sis hrs,
  WHEN tr_hrs_rec hrs lcsi ~> _ THEN forall
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (RR: ris_refines_ok ctx1 hrs sis)
  (HCTX: ctx_switch_prop ctx1 ctx2),
  union_si ctx2 sis lcsi <> None.
Proof.
  induction lcsi; intros.
  - wlp_simplify; inv H.
  - simpl. destruct lcsi.
    + wlp_simplify. unfold union2_si in H.
      destruct (union2_si_gen _ _ _ _); simpl in *; subst.
      exploit PTree.fcombine_mostdef; eauto; intros.
      rewrite PTree.gEmpty in H0; discriminate.
    + Local Opaque tr_hrs_rec. wlp_simplify. Local Transparent tr_hrs_rec.
      inversion RR0.
      exploit H; eauto; clear H.
      destruct (SOME si2 <- union_si _ sis lcsi IN union2_si _ sis c si2) eqn:UNION; auto.
      exploit tr_hrs_rec_correct; eauto; [ simpl; eauto |]. intros (TRC_U & RINIT_U).
      eapply tr_hrs_single_correct in Hexta0; eauto.
      destruct_ctx_sw HCTX.
      wlp_exploit (tr_sreg_union_nofail (bcctx2 ctx));
      rewrite <- sis_ok_preserved || rewrite <- tr_hrs_coherent_preserved; auto.
Qed.
Hint Resolve tr_hrs_rec_correct: wlp.

(** ** Applying invariant for a hashed refined state *)

Definition tr_sfv hrs (gm_select: node -> csasv) sfv: ?? ristate :=
  match sfv with
  | Sgoto pc => tr_hrs hrs [gm_select pc]
  | Scall sig svid args res pc =>
      if test_clobberable (gm_select pc) res then
        tr_hrs hrs [(csi_remove res (gm_select pc))]
      else FAILWITH "ri_sfv: Scall res not clobberable"
  | Sbuiltin ef args bres pc =>
      match reg_builtin_res bres with
      | Some r =>
          if test_clobberable (gm_select pc) r then
            tr_hrs hrs [(csi_remove r (gm_select pc))]
          else FAILWITH "ri_sfv: Sbuiltin res not clobberable"
      | None =>
          if test_csifreem (gm_select pc) then tr_hrs hrs [gm_select pc]
          else FAILWITH "ri_sfv: Sbuiltin memory dependent"
      end
  | Stailcall sig svid args => tr_hrs hrs []
  | Sreturn osv => tr_hrs hrs []
  | Sjumptable sv lpc => tr_hrs hrs (List.map (fun pc => gm_select pc) lpc)
  end.

(** Grouping together properties about the consistency
    of invariants application on a symbolic general state. *)
Record tr_hst_coherent ctx1 ctx2 input_init (trss ss: sstate) (rst0 rst: rstate) sfv := {
  TRSS: trss = ss;
  TRSS_OK: trss_ok ctx1 ss;
  REF: rst_refines input_init ctx2 rst ss;
  SYMB: exists sis, symb_exec_ok ctx2 ss sis sfv;
  OKIN: rst_ok_in ctx1 rst0 rst }.

Lemma tr_sfv_correct_aux ctx1 ctx2 sis hrs0 hrs si sfv1 sfv2
  (SOK : sis_ok ctx1 sis)
  (RFV : sfv_simu ctx1 sfv1 sfv2)
  (TRC : tr_hrs_coherent ctx2 (ris_si_mode_true hrs0) hrs sis si)
  (RINIT : ris_input_init hrs = false)
  (HCTX: ctx_switch_prop ctx1 ctx2)
  :exists ss : sstate, tr_hst_coherent ctx1 ctx2 false
    (Sfinal (tr_sis sis si false) sfv2) ss
    (Sfinal hrs0 sfv1) (Sfinal hrs sfv1) sfv2.
Proof.
  unfold symb_exec_ok. inv TRC.
  eexists; repeat (split; eauto).
  - do 3 econstructor; simpl; auto.
    apply ok_tr_sis; auto. unfold tr_sis_ok, si_ok_subst in *.
    destruct_ctx_sw HCTX. intros; rewrite eval_sval_preserved.
    apply TRSOK0; auto. apply sis_ok_preserved; auto.
  - constructor; auto; intros.
    destruct_ctx_sw HCTX. apply sfv_simu_preserved; auto.
  - do 2 econstructor; simpl; auto.
    apply ok_tr_sis; auto.
    destruct_ctx_sw HCTX. apply sis_ok_preserved; auto.
  - rewrite ris_ok_preserv_sim in OKINCL0.
    destruct_ctx_sw HCTX. rewrite <- !ris_ok_preserved in OKINCL0.
    constructor. exact OKINCL0.
Qed.
Hint Resolve tr_sfv_correct_aux: core.
Hint Resolve fpa_eq_refl fpa_eq_csi_si_empty: core.

Lemma tr_sfv_correct ctx1 ctx2 gm_select ss1E hrs1_E rfv sis1 sfv1
  (SOUT : get_soutcome ctx1 ss1E = Some {| _sis := sis1; _sfv := sfv1 |})
  (SOK : sis_ok ctx1 sis1)
  (REF1E : rst_refines true ctx1 (Sfinal (ris_si_mode_true hrs1_E) rfv) ss1E)
  (HCTX: ctx_switch_prop ctx1 ctx2)
  :WHEN tr_sfv (ris_si_mode_true hrs1_E) gm_select rfv ~> hrs1_EI THEN
  exists ss1EI : sstate, tr_hst_coherent ctx1 ctx2 false
    (tr_sstate ctx2 (fun pc => gm_select pc) ss1E) ss1EI
    (Sfinal hrs1_E rfv) (Sfinal hrs1_EI rfv) sfv1.
Proof.
  inv REF1E; simpl in *; inv SOUT.
  apply (ok_ref_si SOK) in RIS.
  unfold tr_sfv; destruct rfv; wlp_ssimplify ltac:(intuition eauto with wlp);
  inversion RFV; subst; simpl; repeat autodestruct.
  1-5,8:
    intros; eapply tr_hrs_single_correct_ctx in Hexta0; eauto; try_simplify_someHyps.
  - intros; eapply tr_hrs_rec_correct in Hexta0; intuition eauto.
  - wlp_exploit tr_hrs_rec_nofail.
Qed.
Global Opaque tr_sfv.
Hint Resolve tr_sfv_correct: wlp.

Fixpoint tr_hstate (gm_select: node -> csasv) hst: ?? rstate :=
  match hst with
  | Sfinal hrs sfv =>
      DO hrs' <~ tr_sfv (ris_si_mode_true hrs) gm_select sfv;;
      RET (Sfinal hrs' sfv)
  | Scond cond args ifso ifnot =>
      DO ifso' <~ tr_hstate gm_select ifso;;
      DO ifnot' <~ tr_hstate gm_select ifnot;;
      RET (Scond cond args ifso' ifnot')
  | Sabort => RET Sabort
  end.

Theorem tr_hstate_correct hst1_E ctx1 ctx2: forall gm_select ss1E sis1 sfv1
  (SOUT: get_soutcome ctx1 ss1E = Some {| _sis := sis1; _sfv := sfv1 |})
  (SOK : sis_ok ctx1 sis1)
  (REF1E: rst_refines true ctx1 hst1_E ss1E)
  (HCTX: ctx_switch_prop ctx1 ctx2),
  WHEN tr_hstate gm_select hst1_E ~> hst1_EI THEN
  exists ss1EI, tr_hst_coherent ctx1 ctx2 false
    (tr_sstate ctx2 (fun pc => gm_select pc) ss1E) ss1EI hst1_E hst1_EI sfv1.
Proof.
  unfold tr_hstate; induction hst1_E; wlp_simplify.
  - eapply tr_sfv_correct in Hexta; eauto.
    inv REF1E. constructor; auto.
    + apply ris_refines_preserv_sim; auto.
  - inversion REF1E; subst; inv SOUT.
    generalize H0; clear H0; repeat autodestruct; intros; subst;
    [ exploit IHhst1_E1; eauto | exploit IHhst1_E2; eauto ]; intros (ss1EI & THC);
    inv THC; destruct SYMB0 as (sis1' & SYMB); simpl in *.
    all:
      eexists; repeat split; simpl; eauto;
      unfold trss_ok, symb_exec_ok in *; simpl.
    3,7: exists sis1'.
    1,3,4,6: destruct_ctx_sw HCTX; simplify_ctx; rewrite EQ0; eauto.
    2,4: eapply Okincond; eauto; rewrite RCOND; congruence.
    all:
      destruct_ctx_sw HCTX; econstructor; simplify_ctx; auto;
      try rewrite RCOND, EQ0; auto; try congruence.
  - inv REF1E; try_simplify_someHyps; congruence.
Qed.
Global Opaque tr_hstate.

End SymbolicInvariants.
