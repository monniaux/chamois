Require Import Coqlib AST.
Require Import Op Registers.
Require Import BTL.
Require Import BTL_SEsimuref BTL_SEtheory OptionMonad.
Require Import BTL_SEsimplify BTL_SEsimplifyproof BTL_SEsimplifyMem BTL_SEimpl_prelude.

Import Notations.
Import HConsing.
Import SvalNotations.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope lazy_bool_scope.
Local Open Scope option_monad_scope.
Local Open Scope impure.

Local Hint Resolve substitution_rule_si_empty: sempty.

Section SymbolicExecution.

  Context `{HCF : HashConsingFcts}.
  Context `{HC : HashConsingHyps HCF}.
  Context `{RRULES: rrules_set}.

  Hint Resolve hSnil_correct: wlp.
  Hint Resolve hScons_correct: wlp.
  Hint Resolve hSstore_correct: wlp.
  Hint Resolve hrs_sreg_get_correct: wlp.
  Hint Resolve fsval_list_proj_correct: wlp.
  Hint Resolve hrs_rsv_set_input_correct: wlp.

(** ** Hash-consed operations on [list_sval] *)

Fixpoint hlist_sreg_get (hrs: ristate) (l: list reg): ?? list_sval :=
  match l with
  | nil => @hSnil HCF ()
  | r::l =>
    DO v   <~ @hrs_sreg_get HCF hrs r;;
    DO lsv <~ hlist_sreg_get hrs l;;
    @hScons HCF v lsv
  end.

Lemma hlist_sreg_get_spec hrs l:
  WHEN hlist_sreg_get hrs l ~> lsv THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists lsv', lmap_sv sis l = Some lsv' /\ list_sval_equiv ctx lsv lsv'.
Proof.
  induction l; simpl; [wlp_simplify|wlp_seq].
  intros v GET lsv' GETL lsv CONS; intros.
  eapply hScons_correct in CONS as ->; try reflexivity; simpl.
  eapply hrs_sreg_get_spec in GET as [? [-> ->]]; eauto.
  eapply IHl in GETL as [? [-> ->]]; eauto.
Qed.
Global Opaque hlist_sreg_get. 

Lemma hlist_sreg_get_nofail hrs l:
  WHEN hlist_sreg_get hrs l ~> lsv THEN forall ctx sis
  (RR: ris_refines_ok ctx hrs sis)
  (LMAP: lmap_sv sis l = None), False.
Proof.
  intros ? H; intros. eapply hlist_sreg_get_spec in H as [? [?]]; eauto. congruence.
Qed.

Lemma hlist_sreg_get_correct hrs l:
  WHEN hlist_sreg_get hrs l ~> lsv THEN forall ctx sis lsv'
  (RR: ris_refines_ok ctx hrs sis)
  (LMAP: lmap_sv sis l = Some lsv'),
  list_sval_equiv ctx lsv lsv'.
Proof.
  intros ? H; intros. eapply hlist_sreg_get_spec in H as [? [?]]; eauto. congruence.
Qed.
Local Hint Resolve hlist_sreg_get_correct: wlp.

(** ** Normalization and rewritings *)

Definition cbranch_expanse (prev: ristate) (cond: condition)
  (args: list reg): ?? (condition * list_sval) :=
  match rewrite_cbranches RRULES prev cond args with
  | Some (cond', vargs) =>
      DO vargs' <~ @fsval_list_proj HCF vargs;;
      RET (cond', vargs')
  | None =>
      DO vargs <~ hlist_sreg_get prev args ;;
      RET (cond, vargs)
  end.

Lemma cbranch_expanse_spec hrs c l:
  WHEN cbranch_expanse hrs c l ~> r THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists lsv, lmap_sv sis l = Some lsv /\
    eval_scondition ctx (fst r) (snd r) = eval_scondition ctx c lsv.
Proof.
  unfold cbranch_expanse.
  case rewrite_cbranches as [(cond', vargs)|] eqn:REW; wlp_seq.
  - intros vargs' PJ; intros; apply fsval_list_proj_correct in PJ.
    case lmap_sv as [lsv|] eqn:LSV.
    + exists lsv; split. reflexivity. simpl.
      eapply rewrite_cbranches_correct in REW as <-; eauto using ROK.
      unfold eval_scondition. rewrite PJ. reflexivity.
    + exfalso. eapply rewrite_cbranches_nofail in REW; eauto using ROK.
  - intros vargs GETL; intros; eapply hlist_sreg_get_spec in GETL as [lsv [? EVAL]]; eauto.
    exists lsv; simpl; unfold eval_scondition; rewrite EVAL; auto.
Qed.
Global Opaque cbranch_expanse.

Lemma cbranch_expanse_lmap_nofail hrs c l:
  WHEN cbranch_expanse hrs c l ~> r THEN forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  lmap_sv sis l = None -> False.
Proof.
  intros ? H; intros. eapply cbranch_expanse_spec in H as [?[?]]; eauto. congruence.
Qed.

Lemma cbranch_expanse_correct hrs c1 l1:
  WHEN cbranch_expanse hrs c1 l1 ~> r THEN forall ctx sis l3
  (RR: ris_refines_ok ctx hrs sis)
  (LMAP: lmap_sv sis l1 = Some l3),
  eval_scondition ctx (fst r) (snd r) = eval_scondition ctx c1 l3.
Proof.
  intros ? H; intros. eapply cbranch_expanse_spec in H as [?[?]]; eauto. congruence.
Qed.
Local Hint Resolve cbranch_expanse_correct: wlp.

(** ** Assignment of memory *)

Definition hrewrite_store (sm: smem)
  (chunk: memory_chunk) (addr: addressing) (lsv: list_sval) (sv : sval)
  : ?? smem :=
  match rewrite_store RRULES sm chunk addr lsv sv with
  | Some fsv => @fsmem_proj HCF fsv
  | None => @hSstore HCF sm chunk addr lsv sv
  end.

(* In order to obtain [hrs_ok_store_okpreserv], we cannot assume here that [sm] evaluates without error. *)
Lemma hrewrite_store_correct sm chunk addr lsv sv:
  WHEN hrewrite_store sm chunk addr lsv sv ~> rew THEN
  forall ctx,
  smem_equiv ctx rew (fSstore sm chunk addr lsv sv).
Proof.
  unfold hrewrite_store.
  case rewrite_store as [rew|] eqn:REW0; intros rew' REW ctx.
  + apply fsmem_proj_correct in REW. rewrite <- REW.
    eapply rewrite_store_correct in REW0; eauto.
  + apply hSstore_correct in REW; eauto.
Qed.
Global Opaque hrewrite_store.


Definition hrexec_store chunk addr args src hrs: ?? ristate :=
  DO hargs <~ hlist_sreg_get hrs args;;
  DO hsrc <~ @hrs_sreg_get HCF hrs src;;
  DO hm <~ hrewrite_store hrs chunk addr hargs hsrc;;
  RET (rset_smem hm hrs).

Lemma hrexec_store_spec chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists sis',
    sexec_store chunk addr args src sis = Some sis' /\
    ris_refines ctx hrs' sis'.
Proof.
  unfold hrexec_store, sexec_store.
  wlp_seq; intros hargs GARGS hsrc GSRC hm REW; intros.
    eapply hlist_sreg_get_spec    in GARGS as [sargs [-> EQA]]; eauto.
    eapply hrs_sreg_get_spec      in GSRC  as [ssrc  [-> EQS]]; eauto.
    eapply hrewrite_store_correct in REW.
  eexists; split. reflexivity.
  apply rset_mem_correct1; auto.
  - rewrite REW. simpl; intros ->. repeat autodestruct.
  - rewrite REW. simpl. erewrite MEM_EQ, EQA, EQS; eauto.
Qed.

Lemma hrexec_store_preserv_rinit chunk addr args src hrs b:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN
  ris_input_init hrs  = b ->
  ris_input_init hrs' = b.
Proof.
  wlp_simplify.
Qed.

Lemma hrexec_store_nofail chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> _ THEN forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  sis src = None -> False.
Proof.
  wlp_simplify. wlp_exploit hrs_sreg_get_nofail.
Qed.

Lemma hrexec_store_lmap_nofail chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> _ THEN forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  lmap_sv sis args = None -> False.
Proof.
  wlp_simplify. wlp_exploit hlist_sreg_get_nofail.
Qed.
  
Lemma hrexec_store_correct chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN forall ctx sis sis'
  (SEXEC: sexec_store chunk addr args src sis = Some sis')
  (RR: ris_refines ctx hrs sis),
  ris_refines ctx hrs' sis'.
Proof.
  wlp_simplify. generalize SEXEC; clear SEXEC.
  exploit hrewrite_store_correct. eassumption. intros H1.
  unfold sexec_store; repeat autodestruct; intros.
  inv SEXEC; eapply rset_mem_correct; simpl; eauto.
  - intros; erewrite H1; eauto.
    simplify_option.
  - intros ROK; apply (ok_ref ROK) in RR. inversion RR.
    erewrite H1; eauto. simpl. erewrite H0 with (sreg:=sis), EQ; eauto.
    rewrite MEM_EQ.
    erewrite H. all:eauto.
Qed.
Local Hint Resolve hrexec_store_correct: wlp.

Lemma hrs_ok_store_okpreserv ctx chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> rst THEN
  ris_ok ctx rst -> ris_ok ctx hrs.
Proof.
  unfold hrexec_store; wlp_simplify.
  exploit hrewrite_store_correct. eassumption. intros H2.
  generalize H1. erewrite ok_rset_mem; intuition.
  erewrite H2; eauto. simpl. rewrite H3. repeat autodestruct.
Qed.
Global Opaque hrexec_store.

(** ** Execution of builtins *)

Fixpoint hbuiltin_arg (hrs: ristate) (arg : builtin_arg reg): ?? builtin_arg sval := 
  match arg with
  | BA r => 
         DO v <~ @hrs_sreg_get HCF hrs r;;
         RET (BA v)
  | BA_int n => RET (BA_int n)
  | BA_long n => RET (BA_long n)
  | BA_float f0 => RET (BA_float f0)
  | BA_single s => RET (BA_single s)
  | BA_loadstack chunk ptr => RET (BA_loadstack chunk ptr)
  | BA_addrstack ptr => RET (BA_addrstack ptr)
  | BA_loadglobal chunk id ptr => RET (BA_loadglobal chunk id ptr)
  | BA_addrglobal id ptr => RET (BA_addrglobal id ptr)
  | BA_splitlong ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hrs ba1;;
    DO v2 <~ hbuiltin_arg hrs ba2;;
    RET (BA_splitlong v1 v2)
  | BA_addptr ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hrs ba1;;
    DO v2 <~ hbuiltin_arg hrs ba2;;
    RET (BA_addptr v1 v2)
  end.

Lemma hbuiltin_arg_spec hrs arg:
  WHEN hbuiltin_arg hrs arg ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists sarg,
    map_builtin_arg_opt sis arg = Some sarg /\
    eval_builtin_sval ctx hargs = eval_builtin_sval ctx sarg.
Proof.
  unfold eval_builtin_sval.
  induction arg; try solve [wlp_simplify; inv SARG; eauto]; simpl; wlp_seq; simpl.
  1  :intros v V; intros. eapply hrs_sreg_get_spec in V as [? [-> ->]]; eauto.
  all:intros v1 V1 v2 V2; intros;
      eapply IHarg1 in V1 as [? [-> ->]]; eauto;
      eapply IHarg2 in V2 as [? [-> ->]]; eauto.
Qed.
Global Opaque hbuiltin_arg.

Lemma hbuiltin_arg_nofail hrs arg:
  WHEN hbuiltin_arg hrs arg ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  map_builtin_arg_opt sis arg = None -> False.
Proof.
  intros ? H; intros. eapply hbuiltin_arg_spec in H as [?[?]]; eauto. congruence.
Qed.

Lemma hbuiltin_arg_correct hrs arg:
  WHEN hbuiltin_arg hrs arg ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis)
  sarg (SARG: map_builtin_arg_opt sis arg = Some sarg),
  eval_builtin_sval ctx hargs = eval_builtin_sval ctx sarg.
Proof.
  intros ? H; intros. eapply hbuiltin_arg_spec in H as [?[?]]; eauto. congruence.
Qed.
Local Hint Resolve hbuiltin_arg_correct: wlp.


Fixpoint hbuiltin_args hrs (args: list (builtin_arg reg)): ?? list (builtin_arg sval) :=
  match args with
  | nil => RET nil
  | a::l =>
    DO ha <~ hbuiltin_arg hrs a;;
    DO hl <~ hbuiltin_args hrs l;;
    RET (ha::hl)
    end.

Lemma hbuiltin_args_spec hrs args:
  WHEN hbuiltin_args hrs args ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists sargs,
    bamap_opt (map_builtin_arg_opt sis) args = Some sargs /\
    bargs_simu ctx hargs sargs.
Proof.
  unfold bamap_opt, bargs_simu, eval_list_builtin_sval; induction args; simpl; wlp_seq; eauto.
  intros ha HA hl HL; intros; simpl.
  eapply hbuiltin_arg_spec in HA as [? [-> ->]]; eauto.
  eapply IHargs in HL as [? [-> ->]]; eauto.
Qed.
Global Opaque hbuiltin_args.

Lemma hbuiltin_args_nofail hrs args:
  WHEN hbuiltin_args hrs args ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  bamap_opt (map_builtin_arg_opt sis) args = None -> False.
Proof.
  intros ? H; intros. eapply hbuiltin_args_spec in H as [?[?]]; eauto. congruence.
Qed.

Lemma hbuiltin_args_correct hrs args:
  WHEN hbuiltin_args hrs args ~> hargs THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis)
  sargs (SARGS: bamap_opt (map_builtin_arg_opt sis) args = Some sargs),
  bargs_simu ctx hargs sargs.
Proof.
  intros ? H; intros. eapply hbuiltin_args_spec in H as [?[?]]; eauto. congruence.
Qed.
Local Hint Resolve hbuiltin_args_correct: wlp.

(** ** Execution of final instructions *)

Definition hsum_left_optmap {A B C} (f: A -> ?? B) (x: A + C): ?? (B + C) :=
  match x with
  | inl r => DO hr <~ f r;; RET (inl hr)
  | inr s => RET (inr s)
  end.

Lemma hsum_left_optmap_spec hrs (ros: reg + ident):
  WHEN hsum_left_optmap (@hrs_sreg_get HCF hrs) ros ~> hsi THEN forall ctx (sis: sistate)
  (RR: ris_refines_ok ctx hrs sis),
  exists svi,
    sum_left_optmap sis ros = Some svi /\
    svident_simu ctx hsi svi.
Proof.
  case ros as [r|]; simpl; wlp_seq.
  - intros hr HR; intros.
    eapply hrs_sreg_get_spec in HR as [? [->]]; eauto.
    repeat econstructor; auto.
  - repeat econstructor.
Qed.
Global Opaque hsum_left_optmap.

Lemma hsum_left_optmap_nofail hrs (ros: reg + ident):
  WHEN hsum_left_optmap (@hrs_sreg_get HCF hrs) ros ~> hsi THEN forall ctx (sis: sistate)
  (RR: ris_refines_ok ctx hrs sis),
  sum_left_optmap sis ros = None -> False.
Proof.
  intros ? H; intros. eapply hsum_left_optmap_spec in H as [?[?]]; eauto. congruence.
Qed.

Lemma hsum_left_optmap_correct hrs ros:
  WHEN hsum_left_optmap (@hrs_sreg_get HCF hrs) ros ~> hsi THEN
  forall ctx sis (svi: sval + ident)
  (RR: ris_refines_ok ctx hrs sis)
  (SUM: sum_left_optmap sis ros = Some svi),
  svident_simu ctx hsi svi.
Proof.
  intros ? H; intros. eapply hsum_left_optmap_spec in H as [?[?]]; eauto. congruence.
Qed.
Local Hint Resolve hsum_left_optmap_correct: wlp.

Definition hrexec_final_sfv (i: final) hrs: ?? sfval := 
  match i with
  | Bgoto pc => RET (Sgoto pc)
  | Bcall sig ros args res pc => 
      DO svos <~ hsum_left_optmap (@hrs_sreg_get HCF hrs) ros;;
      DO sargs <~ hlist_sreg_get hrs args;;
      RET (Scall sig svos sargs res pc)
  | Btailcall sig ros args =>
      DO svos <~ hsum_left_optmap (@hrs_sreg_get HCF hrs) ros;;
      DO sargs <~ hlist_sreg_get hrs args;;
      RET (Stailcall sig svos sargs)
  | Bbuiltin ef args res pc =>
      DO sargs <~ hbuiltin_args hrs args;;
      RET (Sbuiltin ef sargs res pc)
  | Breturn or => 
      match or with
      | Some r => DO hr <~ @hrs_sreg_get HCF hrs r;; RET (Sreturn (Some hr))
      | None => RET (Sreturn None)
      end
  | Bjumptable reg tbl =>
      DO sv <~ @hrs_sreg_get HCF hrs reg;;
      RET (Sjumptable sv tbl)
  end.

Lemma hrexec_final_sfv_spec fi hrs:
  WHEN hrexec_final_sfv fi hrs ~> sfv THEN
  forall ctx sis
  (RR: ris_refines_ok ctx hrs sis),
  exists sfv',
    sexec_final_sfv fi sis = Some sfv' /\
    sfv_simu ctx sfv sfv'.
Proof.
  destruct fi; simpl. 2:destruct res. all:wlp_seq.
  1,3:intros.
  3,7:intros sv SV; intros;
        eapply hrs_sreg_get_spec in SV as [? [->]]; eauto.
  5,6:intros svos SVOS sargs SARGS; intros;
        eapply hsum_left_optmap_spec in SVOS as [? [->]]; eauto;
        eapply hlist_sreg_get_spec in SARGS as [? [->]]; eauto.
  7:  intros sargs SARGS; intros;
        eapply hbuiltin_args_spec in SARGS as [? [->]]; eauto.
  all:repeat econstructor; auto.
Qed.
Global Opaque hrexec_final_sfv.

Lemma hrexec_final_sfv_nofail ctx fi hrs sis:
  WHEN hrexec_final_sfv fi hrs ~> sfv THEN forall
  (RR: ris_refines_ok ctx hrs sis)
  (SEXEC: sexec_final_sfv fi sis = None),
  False.
Proof.
  intros ? H; intros. eapply hrexec_final_sfv_spec in H as [?[?]]; eauto. congruence.
Qed.

Lemma hrexec_final_sfv_correct ctx fi hrs sis:
  WHEN hrexec_final_sfv fi hrs ~> sfv THEN forall sfv'
  (RR: ris_refines_ok ctx hrs sis)
  (SFV: sexec_final_sfv fi sis = Some sfv'),
  sfv_simu ctx sfv sfv'.
Proof.
  intros ? H; intros. eapply hrexec_final_sfv_spec in H as [?[?]]; eauto. congruence.
Qed.

(** ** Symbolic execution of the whole block *)

Fixpoint hrexec_rec ib hrs (k: ristate -> ?? rstate): ?? rstate := 
  match ib with
  | BF fin _ =>
      DO sfv <~ hrexec_final_sfv fin hrs;;
      RET (Sfinal hrs sfv)
  (* basic instructions *)
  | Bnop _ => k hrs
  | Bop op args dst _ =>
      DO next <~ @hrs_rsv_set_input HCF RRULES dst args (Rop op) hrs;;
      k next
  | Bload trap chunk addr args dst _ =>
      DO next <~ @hrs_rsv_set_input HCF RRULES dst args (Rload trap chunk addr) hrs;;
      k next
  | Bstore chunk addr args src _ =>
      DO next <~ hrexec_store chunk addr args src hrs;;
      k next
 (* composed instructions *)
  | Bseq ib1 ib2 =>
      hrexec_rec ib1 hrs (fun hrs2 => hrexec_rec ib2 hrs2 k)
  | Bcond cond args ifso ifnot _ =>
      DO res <~ cbranch_expanse hrs cond args;;
      let (cond, vargs) := res in
      DO ifso <~ hrexec_rec ifso hrs k;;
      DO ifnot <~ hrexec_rec ifnot hrs k;;
      RET (Scond cond vargs ifso ifnot)
  end
  .

Definition hrexec ib hrinit :=
  hrexec_rec ib hrinit (fun _ => RET Sabort).

Local Hint Resolve exec_final_refpreserv: core.
Local Hint Constructors rst_refines: core.


Lemma hrexec_rec_correct1 ctx ib: 
  forall rk k
  (CONTh: forall sis lsis sfv,
    get_soutcome ctx (k sis) = Some (sout lsis sfv) ->
    sis_ok ctx lsis ->
    sis_ok ctx sis)
  (CONT: forall hrs sis lsis sfv ss,
    ris_refines ctx hrs sis ->
    k sis = ss ->
    get_soutcome ctx (k sis) = Some (sout lsis sfv) ->
    sis_ok ctx lsis ->
    ris_input_init hrs = true ->
    WHEN rk hrs ~> rst THEN
    rst_refines true ctx rst (k sis))
  hrs sis lsis sfv ss
  (RR: ris_refines ctx hrs sis)
  (EXEC: sexec_rec ib sis k = ss)
  (SOUT: get_soutcome ctx ss = Some (sout lsis sfv))
  (SOK: sis_ok ctx lsis)
  (RINIT: ris_input_init hrs = true),
  WHEN hrexec_rec ib hrs rk ~> rst THEN
  rst_refines true ctx rst ss.
Proof.
  induction ib; intros;
    (apply ok_ref_si in RR; [|rewrite <- EXEC in SOUT; apply sexec_rec_okpreserv in SOUT; auto]);
    wlp_simplify; simpl in *;
    try (autodestruct; [| solve [inv SOUT]]); inversion RR.
  - (* BF *)
    inv SOUT.
    intros; exploit hrexec_final_sfv_correct; eauto.
  - (* Bop *)
    intros; eapply CONT with (hrs:=exta); eauto.
    + generalize EQ; clear EQ; unfold sexec_op.
      autodestruct; intros. inv EQ0. eapply H; eauto.
      unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
    + wlp_exploit (@hrs_rsv_set_preserv_rinit HCF).
  - (* Bload *)
    intros; eapply CONT with (hrs:=exta); eauto.
    + generalize EQ; clear EQ; unfold sexec_load.
    autodestruct; intros. inv EQ0. eapply H; eauto.
      unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
    + wlp_exploit (@hrs_rsv_set_preserv_rinit HCF).
  - (* Bstore *)
    intros; eapply CONT; eauto.
    wlp_exploit hrexec_store_preserv_rinit.
  - (* Bseq *)
    eapply IHib1. 3-8: eauto.
    + simpl; eapply sexec_rec_okpreserv; eauto.
    + intros; eapply IHib2; eauto.
  - (* Bcond *)
    intros.
    exploit (Refcond true ctx (fst exta) cond (snd exta) l exta0 exta1
               (sexec_rec ib1 sis k) (sexec_rec ib2 sis k));
    exploit H; eauto; intros SEVAL; auto.
    all:
      simpl in SOUT; generalize SOUT; clear SOUT;
      simplify_option.
    + intros; eapply IHib1; eauto.
    + intros; eapply IHib2; eauto.
Qed.

Lemma hrexec_correct1 ctx ib sis sfv sinit hrinit:
  WHEN hrexec ib hrinit ~> rst THEN forall
  (SOUT: get_soutcome ctx (sexec ib sinit) = Some (sout sis sfv))
  (SOK: sis_ok ctx sis)
  (RR: ris_refines ctx hrinit sinit)
  (RINIT: ris_input_init hrinit = true),
  rst_refines true ctx rst (sexec ib sinit).
Proof.
  unfold sexec; intros; wlp_simplify.
  eapply hrexec_rec_correct1; eauto; simpl;
  congruence.
Qed.

Lemma hrexec_rec_okpreserv ctx ib: 
  forall k
  (CONT: forall hrs lhrs rfv,
    WHEN k hrs ~> rst THEN
    get_soutcome ctx rst = Some (sout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_ok ctx hrs)
  hrs lhrs rfv,
  WHEN hrexec_rec ib hrs k ~> rst THEN forall
  (ROUT: get_soutcome ctx rst = Some (sout lhrs rfv))
  (ROK: ris_ok ctx lhrs),
  ris_ok ctx hrs.
Proof.
  induction ib; simpl; try (wlp_simplify; try_simplify_someHyps; fail).
  - (* Bop *)
    wlp_simplify. exploit (@hrs_ok_op_okpreserv HCF); eauto.
  - (* Bload *)
    destruct trap; wlp_simplify; try_simplify_someHyps;
    exploit (@hrs_ok_load_okpreserv HCF); eauto.
  - (* Bstore *)
    wlp_simplify; exploit hrs_ok_store_okpreserv; eauto.
  - (* Bcond *)
    wlp_simplify; generalize ROUT; clear ROUT; simplify_option.
Qed.
Local Hint Resolve hrexec_rec_okpreserv: wlp.

Lemma revert_wlp [A : Type] [k : ?? A] [P : A -> Prop]:
  wlp k P -> forall (a : A), (k ~~> a) -> P a.
Proof.
  auto.
Qed.

Lemma hrexec_rec_correct2 ctx ib: 
  forall rk k
  (CONTh: forall hrs lhrs rfv,
    WHEN rk hrs ~> rst THEN
    get_soutcome ctx rst = Some (sout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_ok ctx hrs)
  (CONT: forall hrs sis lhrs rfv,
    ris_refines ctx hrs sis ->
    WHEN rk hrs ~> rst THEN
    get_soutcome ctx rst = Some (sout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_input_init hrs = false ->
    rst_refines false ctx rst (k sis))
  hrs sis lhrs rfv
  (RR: ris_refines ctx hrs sis),
  WHEN hrexec_rec ib hrs rk ~> rst THEN forall
  (ROUT: get_soutcome ctx rst = Some (sout lhrs rfv))
  (ROK: ris_ok ctx lhrs)
  (RINIT: ris_input_init hrs = false),
  rst_refines false ctx rst (sexec_rec ib sis k).
Proof.
  induction ib;
    intros; intros rst r; intros;
    (apply ok_ref in RR; [revert rst r ROUT; refine (revert_wlp _) |eapply hrexec_rec_okpreserv in r; eauto]);
    simpl in *; wlp_simplify.
  - (* BF *)
    inv ROUT. autodestruct; intros.
    exploit hrexec_final_sfv_correct; eauto.
    exploit hrexec_final_sfv_nofail; eauto; contradiction.
  - (* Bnop *) eapply CONT; eauto.
  - (* Bop *)
    unfold sexec_op.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
      * wlp_exploit (@hrs_rsv_set_preserv_rinit HCF).
    + wlp_exploit (@hrs_rsv_set_input_lmap_nofail _ _ RRULES).
      exploit (@hrs_ok_op_okpreserv HCF); eauto using ok_ref.
      rewrite <- lmap_sv_input_subst; auto.
  - (* Bload *)
    unfold sexec_load.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
      * wlp_exploit (@hrs_rsv_set_preserv_rinit HCF).
    + wlp_exploit (@hrs_rsv_set_input_lmap_nofail _ _ RRULES).
      exploit (@hrs_ok_load_okpreserv HCF); eauto using ok_ref.
      rewrite <- lmap_sv_input_subst; auto.
  - (* Bstore *)
    unfold sexec_store in *.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        rewrite EQ, EQ0. reflexivity.
      * wlp_exploit hrexec_store_preserv_rinit.
    + wlp_exploit hrexec_store_nofail.
    + wlp_exploit hrexec_store_lmap_nofail.
  - (* Bseq *)
    eapply IHib1. 3-7: eauto.
    + simpl; eapply hrexec_rec_okpreserv; eauto.
    + intros; eapply IHib2; eauto.
  - (* Bcond *)
    autodestruct; [ intros | wlp_exploit cbranch_expanse_lmap_nofail;
        generalize H1; clear H1; simplify_option; eauto using ok_ref].
    assert (ROK': ris_ok ctx hrs).
    { simpl in ROUT; generalize ROUT; simplify_option. }
    exploit (Refcond false ctx (fst exta) cond (snd exta) l exta0 exta1
            (sexec_rec ib1 sis k) (sexec_rec ib2 sis k));
    exploit H; eauto; intros SEVAL; auto.
    all:
      simpl in ROUT; generalize ROUT; clear ROUT;
      simplify_option.
    + intros; eapply IHib1; eauto.
    + intros; eapply IHib2; eauto.
    Unshelve. all: auto.
Qed.

Lemma hrexec_correct2 ctx ib hrs rfv sinit hrinit:
  WHEN hrexec ib hrinit ~> rst THEN forall
  (ROUT: get_soutcome ctx rst = Some (sout hrs rfv))
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrinit sinit)
  (RINIT: ris_input_init hrinit = false),
  rst_refines false ctx rst (sexec ib sinit).
Proof.
  unfold hrexec; intros; wlp_simplify.
  eapply hrexec_rec_correct2; eauto; simpl;
  wlp_simplify; congruence.
Qed.

Global Opaque hrexec.

End SymbolicExecution.
