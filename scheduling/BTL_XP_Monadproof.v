(** Some simulation proof for the expansions built with the BTL_XP_Monad

WORK IN PROGRESS !!!

*)

Require Import Coqlib Maps.
Require Import AST Values Events Globalenvs Smallstep.
Require Import Registers Op OptionMonad.
Require Import Program BPSet IPass Linking RTL BTL BTL_XP_Monad.

Local Open Scope bnd.
Local Open Scope positive.
Local Open Scope xp_monad_scope.

(* *****)
(** * Big-step semantics for sub-CFG produced by XP.expanse *)

Section XP_Big_Step.

(** context of the big step execution *)
Record xp_ctx := xpc {
  cf: function;             (* currently: not useful - could be used for expansions in final instructions *)
  cstk: list stackframe;    (* currently: not useful - could be used for expansions in final instructions *)
  cge: genv;
  csp: val;
  cpc: node;
  cn: node;
  cn': node;
  cxp: positive -> iblock_info;
}.

Variable ct: xp_ctx.

(* sequence of internal steps in the sub-CFG *)
Inductive xp_istep: iblock -> regset -> Memory.mem -> regset -> Memory.mem -> final -> Prop :=
 | xp_halt ib rs m rs' m' fin (** reach some expected [fin] *)
    (STEP: iblock_istep_run (cge ct) (csp ct) ib rs m = Some (out rs' m' (Some fin)))
    : xp_istep ib rs m rs' m' fin
 | xp_branch ib0 rs0 m0 ib1 rs1 m1 pc rs2 m2 fin (** Branching in the sub-CFG [cxp] *)
    (STEP1: iblock_istep_run (cge ct) (csp ct) ib0 rs0 m0 = Some (out rs1 m1 (Some (Bgoto pc))))
    (FETCH:     pc = (cpc ct) /\ ib1 = (entry (cxp ct 1))
            \/  cn ct <= pc < cn' ct /\ ib1 = (entry (cxp ct (pc+2 - (cn ct)))))
    (STEP2: xp_istep ib1 rs1 m1 rs2 m2 fin)
    : xp_istep ib0 rs0 m0 rs2 m2 fin
 .

(* NOTE: currently, this def does not support BTL annotations - this could be easily generalized! *)

End XP_Big_Step.

(** Agree relation between source registers [rs] and target register [rs'].

    Here, [bxpr] is [nxt_rs f] where [f] is the source function.
    It gives the frame on which registers coincide.
*)
Definition agree (bxpr: positive) (rs rs': regset) : Prop := 
  forall r, r < bxpr -> rs#r = rs'#r.

Record basic_simu_ctx := bsc {
   sf: function;            (* source function - not useful here ? *)
   sge: genv;               (* source env *)
   tct:> xp_ctx;            (* context of the target function *)
   cr: reg;                 (* first new register *)
   cr_bnd: nxt_rs sf <= cr; (* enable to prove AGREE for fresh registers (above cr) *)
   (* currently, we probably do not need the following hypotheses 
     - relating [sge] and [cge tct] (e.g. on symbols)
     - [match_function sf (cf tct)]
     - [list_forall2 match_stackframes sstk (cstk tct)]
   *)
}.

(* *****)
(** * Basic interface with a local simulation proof 

NB: Only for expansions that only change basic instructions with fresh registers.

In particular, such expansion cannot
- touch to final instructions
- nor change memory
- nor change value of source registers

*)
Module Type BTL_BasicSimu_Expansion.

Include BTL_Expansion.

Parameter basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin 
  (PC: (fn_code (sf ct)) ! (cpc ct) = Some ib)
  (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = (cxp ct, xps (cn' ct) junk))
  (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
  (AGREE : agree (nxt_rs (sf ct)) rs0 rs0')
  (BND: nxt (iblock_rs (entry ib) 0)%bnd <= cr ct), (* enable to apply AGREE on registers within [ib] *)
  exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree (nxt_rs (sf ct)) rs1 rs1'.

End BTL_BasicSimu_Expansion.

(** * DEMO - reasonings on BPSet.transfo. *)

(** first version with rewrite + equiv_switch. *)
Lemma iblock_istep_preserv_rs_bnd ge sp ib: forall rs0 m0 rs1 m1 fin,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin)) ->
   (final_rs fin 0 =< iblock_rs ib 0)%bnd.
Proof.
  induction ib; simplify_option; try_simplify_someHyps.
  - (* seq Some *)
    intros. transfo_simpl. rewrite IHib1 at 1; eauto.
  - (* seq None *) 
    intros. transfo_simpl. rewrite IHib2 at 1; eauto.
    equiv_switch (final_rs fin 0)%bnd.
  - (* cond true *)
    intros; transfo_simpl. rewrite IHib1 at 1; eauto.
    equiv_switch (final_rs fin 0)%bnd.
  - (* cond false *)
    intros; transfo_simpl. rewrite IHib2 at 1; eauto.
    equiv_switch (final_rs fin 0)%bnd.
Qed.

(** using this lemma *)
Goal forall ge sp ib rs0 m0 rs1 m1 fin n,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin)) ->
  nxt (iblock_rs ib 0)%bnd <= n ->
  nxt (final_rs fin 0)%bnd <= n.
Proof.
  intros until n. intro. rewrite iblock_istep_preserv_rs_bnd; eauto.
  simpl; lia.
Qed.

(** using this lemma (alternative proof) *)
Goal forall ge sp ib rs0 m0 rs1 m1 fin n,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin)) ->
  nxt (iblock_rs ib 0)%bnd <= n ->
  nxt (final_rs fin 0)%bnd <= n.
Proof.
  intros; eapply nxt_incl_nxt; eauto.
  eapply iblock_istep_preserv_rs_bnd; eauto.
Qed.

(** an second version of the lemma based on intuition instead of equiv_switch. *)
Goal forall ge sp ib rs0 m0 rs1 m1 fin,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin))
   -> (final_rs fin 0 =< iblock_rs ib 0)%bnd.
Proof.
  intros; rewrite incl_iff.
  revert rs0 m0 rs1 m1 fin H.
  induction ib; simplify_option; try_simplify_someHyps.
  - (* seq Some *)
    intros. transfo_simpl. exploit IHib1; eauto.
    simpl. intuition eauto.
  - (* seq None *) 
    intros. transfo_simpl. exploit IHib2; eauto.
    simpl. intuition eauto.
  - (* cond true *)
    intros; transfo_simpl. exploit IHib1; eauto.
    simpl; intuition eauto.
  - (* cond false *)
    intros; transfo_simpl. exploit IHib2; eauto.
    simpl; intuition eauto.
Qed.

(** another version based on lia instead of equiv_switch. *)
Goal forall ge sp ib, forall rs0 m0 rs1 m1 fin,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin))
   -> nxt (final_rs fin 0)%bnd <= nxt (iblock_rs ib 0)%bnd.
Proof.
  induction ib; simplify_option; try_simplify_someHyps.
  - (* seq Some *)
    intros. transfo_simpl. (* exploit IHib1. *)  (* NB: exploit not appliable here because of Pos.le definition *)
    generalize (IHib1 _ _ _ _ _ EQ0).
    simpl. lia.
  - (* seq None *) 
    intros. transfo_simpl. generalize (IHib2 _ _ _ _ _ H).
    simpl. lia.
  - (* cond true *)
    intros; transfo_simpl. generalize (IHib1 _ _ _ _ _ H).
    simpl. lia.
  - (* cond false *)
    intros; transfo_simpl. generalize (IHib2 _ _ _ _ _ H).
    simpl. lia.
Qed.


(** * Proving that any [xp_step] corresponds to a [plus step] *)  
Section XSTEP_SIMU.

Variable ct: xp_ctx.
Hypothesis Hxp: xp_spec (cxp ct) (cpc ct) (cn ct) (cn' ct) (fn_code (cf ct)).

Lemma xistep_plus_step_simu ib rs m rs' m' fin
  (XSTEP: xp_istep ct ib rs m rs' m' fin): 
  forall ibi bc pc t s
  (Hpc: (fn_code (cf ct))!pc = Some ibi)
  (Hibi: ib = entry ibi)
  (FS : final_step (cge ct) (cstk ct) (cf ct) (csp ct) rs' m' bc fin t s),
      plus (step AnnotNone) (cge ct) (State (cstk ct) (cf ct) (csp ct) pc rs m bc) t s.
Proof.
  induction XSTEP.
  - (* xp_halt *)
    intros; subst.
    rewrite <- iblock_istep_run_equiv in *.
    eapply plus_one, exec_iblock; eauto.
    repeat (econstructor; eauto).
  - (* xp_branch *)
    intros; subst.
    rewrite <- iblock_istep_run_equiv in *.
    eapply plus_left'.
    + eapply exec_iblock; eauto.
      repeat (econstructor; eauto).
    + destruct Hxp.
      destruct FETCH as [(?&?)|(?&?)]; subst;
      eapply IHXSTEP; eauto.
    + traceEq.
Qed.

End XSTEP_SIMU.


(* *****)
(** * Global simulation proof *)
Module BTL_BasicSimu_Expanser (XP: BTL_BasicSimu_Expansion).

Include BTL_XP_Monad.BTL_Expanser XP.

Inductive match_stackframes: stackframe -> stackframe -> Prop :=
  | match_stackframe_intro res f sp pc rs rs' f'
      (TRANSF: match_function f f')
      (AGREE: agree (nxt_rs f) rs rs')
      : match_stackframes (Stackframe res f sp pc rs) (Stackframe res f' sp pc rs).

Inductive match_states: state -> state -> Prop :=
  | match_states_intro 
      st f sp pc rs rs' m bc st' f'
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_function f f')
      (AGREE: agree (nxt_rs f) rs rs')
      : match_states (State st f sp pc rs m bc) (State st' f' sp pc rs' m bc)
  | match_states_call
      st st' f f' args m bc
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_fundef f f')
      : match_states (Callstate st f args m bc) (Callstate st' f' args m bc)
  | match_states_return
      st st' v m bc
      (STACKS: list_forall2 match_stackframes st st')
      : match_states (Returnstate st v m bc) (Returnstate st' v m bc)
   .

Section SIMULATION_PROOF.

Variable prog: program.
Variable tprog: program.

Hypothesis TRANSL: match_prog prog tprog.

Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

(* TODO: when switching to a partial translation, reuse proof scripts from BTLtoRTLproof !

The proofs below are a "simplification" of the BTLtoRTLproof scripts for a total translation.

*)


Lemma symbols_preserved s: Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof.
  rewrite <- (Genv.find_symbol_match TRANSL). reflexivity.
Qed.

Lemma senv_preserved: Senv.equiv ge tge.
Proof.
  eapply (Genv.senv_match TRANSL).
Qed.

Lemma functions_translated (v: val) (f: fundef):
  Genv.find_funct ge v = Some f ->
  exists cunit, Genv.find_funct tge v = Some (transf_fundef f) /\ linkorder cunit prog.
Proof.
  intros. exploit (Genv.find_funct_match TRANSL); eauto.
  intros (cu & tf & A & B & C). subst.
  repeat eexists; intuition eauto.
  + unfold List.incl. auto.
  + eapply linkorder_refl.
Qed.

Lemma function_ptr_translated v f:
  Genv.find_funct_ptr ge v = Some f ->
  Genv.find_funct_ptr tge v = Some (transf_fundef f).
Proof.
  intros.
  exploit (Genv.find_funct_ptr_transf TRANSL); eauto.
Qed.

Lemma function_sig_translated f: funsig (transf_fundef f) = funsig f.
Proof.
  generalize (transf_fundef_correct f).
  destruct 1 as [f f' H|]; simpl; auto.
  eapply preserv_fnsig in H; eauto.
Qed.

Lemma transf_initial_states s1:
  initial_state prog s1 ->
  exists s2, initial_state tprog s2 /\ match_states s1 s2.
Proof.
  intros. inv H.
  exploit function_ptr_translated; eauto. intros FIND.
  eexists. split.
  - econstructor; eauto.
    + eapply (Genv.init_mem_transf TRANSL); eauto.
    + replace (prog_main tprog) with (prog_main prog). rewrite symbols_preserved. eauto.
      symmetry. eapply match_program_main. eauto.
    + erewrite function_sig_translated; eauto.
  - constructor; eauto.
    constructor.
    apply transf_fundef_correct; auto.
Qed.

Lemma transf_final_states s1 s2 r:
  match_states s1 s2 -> final_state s1 r -> final_state s2 r.
Proof.
  intros. inv H0. inv H. inv STACKS. constructor.
Qed.

Lemma find_function_preserved ri rs0 fd
  (FIND : find_function ge ri rs0 = Some fd)
  : find_function tge ri rs0 = Some (transf_fundef fd).
Proof.
  pose symbols_preserved as SYMPRES.
  destruct ri.
  + simpl in FIND; apply functions_translated in FIND.
    destruct FIND as (cunit & GFIND & LO).
    assumption.
  + simpl in FIND. destruct (Genv.find_symbol _ _) eqn:GFS; try discriminate.
    apply function_ptr_translated in FIND.
    simpl. rewrite symbols_preserved.
    rewrite GFS. assumption.
Qed.

Lemma final_simu sp stk stk' f f' rs1 rs1' m1 bc fin t s
  (STACKS : list_forall2 match_stackframes stk stk')
  (TRANSF : match_function f f')
  (AG1 : agree (nxt_rs f) rs1 rs1')
  (FS : final_step ge stk f sp rs1 m1 bc fin t s)
  (BND: nxt (final_rs fin 0)%bnd <= nxt_rs f)
  : exists s', final_step tge stk' f' sp rs1' m1 bc fin t s' /\ match_states s s'.
Proof.
  destruct FS.
  - (* goto *) eexists; split; econstructor; eauto.
  - (* return *)
    eexists; split; try (econstructor; eauto).
    erewrite <- preserv_fnstacksize; eauto.
    revert BND.
    case or; simpl; auto. 2: econstructor; eauto.
    intros; rewrite AG1 by lia.
    econstructor; auto.
  - (* call *)
    exploit find_function_preserved; eauto.
    intros FIND.
    eexists; split; try (econstructor; eauto).
    + revert BND. destruct ros; simpl in *.
      ++  rewrite <- AG1; auto.
Admitted.

Lemma iblock_step_simulation sp stk stk' f f' ib rs0 rs0' m0 rs1 m1 bc pc fin t s
  (STACKS: list_forall2 match_stackframes stk stk')
  (TRANSF: match_function f f')
  (PC : (fn_code f) ! pc = Some ib)
  (IBIS: iblock_istep AnnotNone ge sp bc rs0 m0 (entry ib) rs1 m1 (Some fin))
  (AGREE : agree (nxt_rs f) rs0 rs0')
  (FS : final_step ge stk f sp rs1 m1 bc fin t s)
  : exists s' : state, plus (step AnnotNone) tge (State stk' f' sp pc rs0' m0 bc) t s' /\ match_states s s'.
Proof.
  exploit expanse_correct; eauto.
  destruct 1.
  set (tct := xpc f' stk' tge sp pc (xpn hsi) (xpn hsf) hxp).
  destruct hbnd as (hbnd1 & hbnd2).
  set (ct := bsc f ge tct (xpr hsi) hbnd2).
  rewrite iblock_istep_run_equiv in IBIS.
  exploit (XP.basic_simu (xpr hsf) ct); simpl; eauto.
  { destruct hsi, hsf; simpl in *; eauto. }
  { transitivity (nxt_rs f). 2: lia.
    eapply nxt_rs_elements_incl; eauto.
    eapply PTree.elements_correct; eauto. }
  intros (rs1' & XISTEP & AG1).
  exploit final_simu; eauto.
  - erewrite iblock_istep_preserv_rs_bnd in hbnd1; eauto.
    simpl in *; lia.
  - intros (? & ? & ?);
    eexists; split; eauto.
    eapply (xistep_plus_step_simu tct); simpl; eauto.
    destruct hxp_spec; eauto.
Qed.


Lemma plus_simulation s1 t s1':
  step AnnotNone ge s1 t s1' ->
  forall s2 (MS: match_states s1 s2),
  exists s2',
     plus (step AnnotNone) tge s2 t s2'
  /\ match_states s1' s2'.
Proof.
  destruct 1; intros; inv MS.
  - inv STEP.
    destruct H as (m' & fin & IBIS & FS).
    feapply iblock_step_simulation.
  (* exec_function_internal *)
  - inversion TRANSF as [f0 f0' MATCHF|]. subst. eexists. split.
    + eapply plus_one. apply exec_function_internal.
      * erewrite <- preserv_fnsig by eassumption. assumption.
      * erewrite <- preserv_fnstacksize; eauto.
    + erewrite preserv_entrypoint; eauto.
      eapply match_states_intro; eauto.
      erewrite preserv_fnparams; eauto.
      constructor; auto.
  (* exec_function_external *)
  - inversion TRANSF as [|]; subst. eexists. split.
    + eapply plus_one. econstructor.
      eapply external_call_symbols_preserved; eauto. apply senv_preserved.
    + constructor. assumption.
  (* exec_return *)
  - inversion STACKS as [|a1 al b1 bl H1 HL]; subst.
    destruct b1 as [res' f' sp' pc' rs'].
    eexists. split.
    + eapply plus_one. constructor.
    + inv H1. econstructor; eauto.
      constructor; auto.
Qed.


Theorem transf_program_correct:
  forward_simulation (BTL.sem AnnotNone prog) (BTL.sem AnnotNone tprog).
Proof.
  eapply forward_simulation_plus with match_states.
  - eapply senv_preserved.
  - eapply transf_initial_states.
  - eapply transf_final_states.
  - eapply plus_simulation.
Qed.

End SIMULATION_PROOF.

(* TODO when switch for a partial translation...

Program Definition ipass : IPass (BTL.sem AnnotNone) (BTL.sem AnnotNone) :=
  {|
    ipass_spec := mkpass match_prog;
    ipass_impl := transf_program;
  |}.
Next Obligation. apply transf_program_match;   assumption. Qed.
Next Obligation. apply transf_program_correct; assumption. Qed.
*)

End BTL_BasicSimu_Expanser.
