(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Alexandre Bérard   Framatome, UGA, VERIMAG        *)
(*           Sylvain Boulmé     UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Some simulation proof for the expansions built with the BTL_XP_Monad *)

Require Import Coqlib BPSet Maps.
Require Import AST Values Events Globalenvs Smallstep.
Require Import Registers Memory OptionMonad Errors.
Require Import Program IPass Linking RTL BTL BTL_XP_Monad.

Local Open Scope bnd.
Local Open Scope positive.
Local Open Scope xp_monad_scope.
Local Open Scope error_monad_scope.

#[global] Opaque fn_brs.

(** * PRELIMINARY DEMO - reasonings on [BPSet.transfo] and [agree] 
 (equality of register values modulo a frame of registers).

*)

(** a proof of set inclusion, exploiting [bps_simpl], [rewrite] (on setoid) and [bps_tauto]. *)
Lemma iblock_istep_preserv_brs_bnd ge sp ib: forall rs0 m0 rs1 m1 fin,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin)) ->
    final_brs fin E =< iblock_brs ib E.
Proof.
  induction ib; simplify_option; try_simplify_someHyps.
  - (* seq Some *)
    intros. bps_simpl. rewrite IHib1 at 1; eauto.
  - (* seq None *) 
    intros. bps_simpl. rewrite IHib2 at 1; eauto.
    bps_tauto.
  - (* cond true *)
    intros; bps_simpl. rewrite IHib1 at 1; eauto.
    bps_tauto.
  - (* cond false *)
    intros; bps_simpl. rewrite IHib2 at 1; eauto.
    bps_tauto.
Qed.

(** applying this lemma, exploiting [rewrite] (on setoid) and [lia] (and computations on BPSet.transfo) *)
Goal forall ge sp ib rs0 m0 rs1 m1 fin n,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin)) ->
    [iblock_brs ib] <= n ->
    [final_brs fin] <= n.
Proof.
  intros until n. intros IB NXT. 
  rewrite iblock_istep_preserv_brs_bnd in NXT; eauto.
  simpl in NXT; lia.
Qed.

(** a direct proof directly on [nxt] only using [bps_simpl] and [lia]. *)
Goal forall ge sp ib, forall rs0 m0 rs1 m1 fin,
  iblock_istep_run ge sp ib rs0 m0 = Some (out rs1 m1 (Some fin))
   -> [final_brs fin] <= [iblock_brs ib].
Proof.
  induction ib; simplify_option; try_simplify_someHyps.
  - (* seq Some *)
    intros. bps_simpl. (* exploit IHib1. *)  (* NB: exploit not appliable here because of Pos.le definition *)
    generalize (IHib1 _ _ _ _ _ EQ0).
    simpl. lia.
  - (* seq None *) 
    intros. bps_simpl. generalize (IHib2 _ _ _ _ _ H).
    simpl. lia.
  - (* cond true *)
    intros; bps_simpl. generalize (IHib1 _ _ _ _ _ H).
    simpl. lia.
  - (* cond false *)
    intros; bps_simpl. generalize (IHib2 _ _ _ _ _ H).
    simpl. lia.
Qed.

(** Agree relation between source registers [rs] and target register [rs'].

    In our simulation proofs, [fnbrs] is [[fn_brs f]] where [f] is the source function.
    It gives the frame on which registers coincide.
*)
Definition agree (fnbrs: positive) (rs rs': regset) : Prop := 
  forall r, r < fnbrs -> rs#r = rs'#r.

Lemma agree_set_in n r rs rs' v
  (AGREE : agree n rs rs'):
  agree n (rs # r <- v) (rs' # r <- v).
Proof.
  intros r0 H.
  case (Pos.eq_dec r r0).
  - intros ->. rewrite !Regmap.gss. auto.
  - intros; rewrite !Regmap.gso; auto.
Qed.

Lemma agree_set_out n r rs rs' v
  (AGREE : agree n rs rs')
  (OUT: n <= r):
  agree n rs (rs' # r <- v).
Proof.
  intros r0 H.
  case (Pos.eq_dec r r0).
  - intros ->. lia.
  - intros; rewrite !Regmap.gso; auto.
Qed.

(** examples using [bps_simpl] *)

Lemma listreg_agree (args: list reg) n rs rs':
  agree n rs rs' ->
  [list_bps args] <= n ->
  rs##args = rs'##args.
Proof.
  intros AGREE.
  induction args; simpl; auto.
  bps_simpl; simpl.
  intros; rewrite AGREE, IHargs by lia.
  auto.
Qed.

Lemma ba_agree ge sp (arg: builtin_arg reg) n rs rs' m:
  agree n rs rs' ->
  [ba_brs arg] <= n ->
  evalopt_builtin_arg ge (fun r => rs#r) sp m arg = evalopt_builtin_arg ge (fun r => rs'#r) sp m arg.
Proof.
  intros AGREE.
  induction arg; simpl; auto.
  - intros; rewrite AGREE by lia; auto.
  - bps_simpl; simpl. intros; rewrite IHarg1, IHarg2 by lia; auto.
  - bps_simpl; simpl. intros; rewrite IHarg1, IHarg2 by lia; auto.
Qed.

Lemma bargs_agree ge sp (args: list (builtin_arg reg)) n rs rs' m:
  agree n rs rs' ->
  [bargs_brs args] <= n ->
  evalopt_builtin_args ge (fun r => rs#r) sp m args = evalopt_builtin_args ge (fun r => rs'#r) sp m args.
Proof.
  intros AGREE.
  induction args; simpl; auto.
  bps_simpl; simpl.
  intros; erewrite ba_agree, IHargs; eauto. all: lia.
Qed.



(** * LOCAL SIMULATION PROOFS *)

(** ** Big-step semantics for sub-CFG produced by XP.expanse *)

Section XP_Big_Step.

(** context of the big step execution *)
Record xp_ctx := xpc {
  cf: function;             (* currently: not useful - could be used for expansions in final instructions *)
  cstk: list stackframe;    (* currently: not useful - could be used for expansions in final instructions *)
  cge: genv;                (* target env *)
  csp: val;                 (* stack pointer *)
  cpc: node;                (* pc of the block under expansion *)
  cn: node;                 (* first fresh node *)
  cn': node;                (* successor of the last fresh node *)
  cxp: positive -> iblock_info; (* sub-CFG resulting from the expansion *)
}.

Variable ct: xp_ctx.

(* sequence of internal steps in the sub-CFG *)
Inductive xp_istep: iblock -> regset -> mem -> regset -> mem -> final -> Prop :=
 | xp_halt ib rs m rs' m' fin (** reach some expected [fin] *)
    (STEP: iblock_istep_run (cge ct) (csp ct) ib rs m = Some (out rs' m' (Some fin)))
    : xp_istep ib rs m rs' m' fin
 | xp_branch ib0 rs0 m0 ib1 rs1 m1 pc rs2 m2 fin (** Branching in the sub-CFG [cxp] *)
    (STEP1: iblock_istep_run (cge ct) (csp ct) ib0 rs0 m0 = Some (out rs1 m1 (Some (Bgoto pc))))
    (FETCH:     pc = (cpc ct) /\ ib1 = entry (cxp ct 1)
            \/  cn ct <= pc < cn' ct /\ ib1 = entry (cxp ct (pc+2 - (cn ct))))
    (STEP2: xp_istep ib1 rs1 m1 rs2 m2 fin)
    : xp_istep ib0 rs0 m0 rs2 m2 fin
 .
(* NOTE: currently, this def does not support BTL annotations - this could be easily generalized! *)

(** intermediary lemma for the next one, due to induction *)
Lemma xp_branch_fresh' p ib0 rs0 m0 rs1 m1 fin
  (STEP: xp_istep ib0 rs0 m0 rs1 m1 fin):
  forall rs2 m2 fin',
  (fin = Bgoto (p + (cn ct) - 1) ->
   p + (cn ct) <= cn' ct ->
   xp_istep (entry (cxp ct (Pos.succ p))) rs1 m1 rs2 m2 fin' ->
   xp_istep ib0 rs0 m0 rs2 m2 fin').
Proof.
  induction STEP; intros; subst.
  - eapply xp_branch; eauto.
    right. split; try lia.
    do 2 f_equal. lia.
  - eapply xp_branch; eauto.
Qed.

(** a more convenient lemma for branching to the [p]-th fresh node *)
Lemma xp_branch_fresh (p:positive) ib0 rs0 m0 rs1 m1 rs2 m2 fin
   (BND: p + (cn ct) <= cn' ct)
   (STEP1: xp_istep ib0 rs0 m0 rs1 m1 (Bgoto (p + (cn ct) - 1)))
   (STEP2: xp_istep (entry (cxp ct (Pos.succ p))) rs1 m1 rs2 m2 fin)
   : xp_istep ib0 rs0 m0 rs2 m2 fin.
Proof.
  eapply xp_branch_fresh'; eauto.
Qed.

(** only useful for expansions that reroll the source loop body (they rebranch at [cpc ct] at some point) *)
Lemma xp_branch_back ib0 rs0 m0 rs1 m1 rs2 m2 fin
    (STEP1: iblock_istep_run (cge ct) (csp ct) ib0 rs0 m0 = Some (out rs1 m1 (Some (Bgoto (cpc ct)))))
    (STEP2: xp_istep (entry (cxp ct xH)) rs1 m1 rs2 m2 fin)
     : xp_istep ib0 rs0 m0 rs2 m2 fin.
Proof.
   eapply xp_branch; eauto.
Qed.

End XP_Big_Step.


Record basic_simu_ctx := bsc {
   sf: function;            (* source function - not useful here ? *)
   sge: genv;               (* source env *)
   tct:> xp_ctx;            (* context of the target function *)
   cr: reg;                 (* first fresh register *)
   cr_bnd: [fn_brs sf] <= cr; (* enable to prove AGREE for fresh registers (above cr) *)
   sge_equiv: forall s, Genv.find_symbol (cge tct) s = Genv.find_symbol sge s; (* necessary for Op.eval_operation *)
   (* currently, we probably do not need the following hypotheses 
     - [match_function sf (cf tct)]
     - [list_forall2 match_stackframes sstk (cstk tct)]
   *)
}.

Local Hint Resolve agree_set_in: core.

Section SIMU_CTX.

Variable ct: basic_simu_ctx.

Lemma iblock_step_preserv ib: forall rs0 rs0' m0 rs1 m1 ofin
  (IBIS: iblock_istep_run (sge ct) (csp ct) ib rs0 m0 = Some {| _rs := rs1; _m := m1; _fin := ofin |})
  (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
  (BND: [iblock_brs ib] <= [fn_brs (sf ct)])
  , exists rs1', iblock_istep_run (cge ct) (csp ct) ib rs0' m0 = Some {| _rs := rs1'; _m := m1; _fin := ofin |} /\ agree [fn_brs (sf ct)] rs1 rs1'.
Proof.
  induction ib; simpl; intros until ofin; bps_simpl; simpl; intros; inv IBIS.
  1-2: eexists; split; eauto.
  - erewrite Op.eval_operation_preserved by eapply sge_equiv; eauto.
    erewrite <- listreg_agree; eauto. 2: lia.
    revert H0; simplify_option.
  - erewrite !Op.eval_addressing_preserved by eapply sge_equiv; eauto.
    erewrite <- listreg_agree; eauto. 2: lia.
    revert H0; simplify_option.
  - erewrite !Op.eval_addressing_preserved by eapply sge_equiv; eauto.
    erewrite <- listreg_agree; eauto. 2: lia.
    erewrite <- AGREE; eauto. 2:lia.
    revert H0; simplify_option.
  - erewrite <- bargs_agree; eauto.
    erewrite <- evalopt_builtin_args_preserved by eapply sge_equiv; eauto.
    revert H0; simplify_option.
  - intros; destruct (iblock_istep_run (sge ct) (csp ct) ib1 rs0 m0) as [ [ ? ? []] |] eqn: EQ; simpl in *; try_simplify_someHyps.
    + intros. exploit IHib1; eauto. lia.
      intros (rs1' & -> & AG1); simpl; eauto.
    + intros. exploit IHib1; eauto. lia.
      intros (rs1' & -> & AG1); simpl; eauto.
      exploit IHib2; eauto. lia.
  - erewrite <- listreg_agree; eauto. 2: lia.
    revert H0; do 2 autodestruct.
    + intros. exploit IHib1; eauto. lia.
    + intros. exploit IHib2; eauto. lia.
Qed.

(** Proof that trivial expansion satisfies the basic simu property below ! *)
Lemma identity_basic_simu: forall ib rs0 rs0' m0 rs1 m1 fin
  (ID_XP: entry (cxp ct 1) = entry ib) (* trivial expansion *)
  (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
  (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
  (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]),
  exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.
Proof.
  intros; exploit iblock_step_preserv; eauto.
  intros (rs1' & IBIS' & AGREE').
  eexists; split.
  - eapply xp_halt. rewrite ID_XP; eauto.
  - eauto.
Qed.

End SIMU_CTX.

(** ** Basic interface with a local simulation proof 

NB: Only for expansions that only change basic instructions with fresh registers.

In particular, such expansion cannot
- touch to final instructions
- nor change memory
- nor change value of source registers

*)
Module Type BTL_BasicSimu_Expansion.

Include BTL_Expansion.

Parameter basic_simu: forall junk (ct: basic_simu_ctx) ib rs0 rs0' m0 rs1 m1 fin
  (XPrun: expanse (cpc ct) ib (xps (cn ct) (cr ct)) = OK (cxp ct, xps (cn' ct) junk))
  (IBIS: iblock_istep_run (sge ct) (csp ct) (entry ib) rs0 m0 = Some (out rs1 m1 (Some fin)))
  (AGREE : agree [fn_brs (sf ct)] rs0 rs0')
  (BND: [iblock_brs (entry ib)] <= [fn_brs (sf ct)]), (* enable to apply AGREE on registers within [ib] *)
  exists rs1', xp_istep ct (entry (cxp ct 1)) rs0' m0 rs1' m1 fin /\ agree [fn_brs (sf ct)] rs1 rs1'.

End BTL_BasicSimu_Expansion.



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
      (AGREE: agree [fn_brs f] rs rs')
      : match_stackframes (Stackframe res f sp pc rs) (Stackframe res f' sp pc rs').

Inductive match_states: state -> state -> Prop :=
  | match_states_intro 
      st f sp pc rs rs' m bc st' f'
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_function f f')
      (AGREE: agree [fn_brs f] rs rs')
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

(* The proofs below are analogous to the BTLtoRTLproof scripts for partial translation. *)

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
  exists tf cunit,
  transf_fundef f = OK tf /\ Genv.find_funct tge v = Some tf /\ linkorder cunit prog.
Proof.
  intros. exploit (Genv.find_funct_match TRANSL); eauto.
  intros (cu & tf & A & B & C). subst.
  repeat eexists; intuition eauto.
  + unfold List.incl. auto.
  + eapply linkorder_refl.
Qed.

Lemma function_ptr_translated v f:
  Genv.find_funct_ptr ge v = Some f ->
  exists tf,
  Genv.find_funct_ptr tge v = Some tf /\ transf_fundef f = OK tf.
Proof.
  intros.
  exploit (Genv.find_funct_ptr_transf_partial TRANSL); eauto.
Qed.

Lemma function_sig_translated f tf: transf_fundef f = OK tf -> funsig tf = funsig f.
Proof.
  intros H; apply transf_fundef_correct in H; destruct H; simpl; eauto.
  symmetry. erewrite preserv_fnsig; eauto.
Qed.

Lemma transf_initial_states s1:
  initial_state prog s1 ->
  exists s2, initial_state tprog s2 /\ match_states s1 s2.
Proof.
  intros. inv H.
  exploit function_ptr_translated; eauto. intros (tf & FIND & TRANSF).
  eexists. split.
  - econstructor; eauto.
    + eapply (Genv.init_mem_transf_partial TRANSL); eauto.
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
  : exists fd', find_function tge ri rs0 = Some fd' /\ transf_fundef fd = OK fd'.
Proof.
  pose symbols_preserved as SYMPRES.
  destruct ri.
  + simpl in FIND; apply functions_translated in FIND.
    destruct FIND as (tf & cunit & TFUN & GFIND & LO).
    eexists; split. eauto. assumption.
  + simpl in FIND. destruct (Genv.find_symbol _ _) eqn:GFS; try discriminate.
    apply function_ptr_translated in FIND.
    simpl. rewrite symbols_preserved.
    rewrite GFS. assumption.
Qed.

Lemma find_function_agree n ros rs rs':
  agree n rs rs' ->
  [inl_brs ros] <= n ->
  find_function tge ros rs = find_function tge ros rs'.
Proof.
  destruct ros; simpl; intros AG BND.
  - rewrite AG; auto. lia.
  - autodestruct.
Qed.

(* Solving: [ (BND: [a] <= n) |- [b] <= n] when we know that [b =< a] *)
Ltac bps_solve BND := eapply nxt_incl_nxt; [ apply BND | simpl; bps_tauto ].

Local Hint Resolve function_sig_translated transf_fundef_correct: core.

Lemma final_simu sp stk stk' f f' rs1 rs1' m1 bc fin t s
  (STACKS : list_forall2 match_stackframes stk stk')
  (TRANSF : match_function f f')
  (AG1 : agree  [fn_brs f] rs1 rs1')
  (FS : final_step ge stk f sp rs1 m1 bc fin t s)
  (BND: [final_brs fin] <= [fn_brs f])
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
    erewrite find_function_agree; eauto. 2: bps_solve BND.
    erewrite listreg_agree; eauto. 2: bps_solve BND.
    intros (fdd & FIND & TRANSFU); subst.
    eexists; split; repeat (econstructor; eauto).
  - (* tailcall *)
    exploit find_function_preserved; eauto.
    erewrite find_function_agree; eauto. 2: bps_solve BND.
    erewrite listreg_agree; eauto. 2: bps_solve BND.
    intros (fd' & FIND & TRANSFU); subst.
    eexists; split; repeat (econstructor; eauto).
    erewrite <- preserv_fnstacksize; eauto.
  - (* builtins *)
    exploit eval_builtin_args_preserved. intros; eapply symbols_preserved. eauto.
    clear H.
    erewrite <- evalopt_builtin_args_spec, bargs_agree; eauto. 2: bps_solve BND. 
    erewrite evalopt_builtin_args_spec; intros.
    eexists; split; repeat (econstructor; eauto).
    + eapply external_call_symbols_preserved; eauto. eapply senv_preserved.
    + revert BND; simpl. destruct res; simpl; auto.
  - (* jumptable *)
    simpl in BND. rewrite AG1 in *. 2: lia.
    eexists; split; repeat (econstructor; eauto).
Qed.

Lemma iblock_step_simulation sp stk stk' f f' ib rs0 rs0' m0 rs1 m1 bc pc fin t s
  (STACKS: list_forall2 match_stackframes stk stk')
  (TRANSF: match_function f f')
  (PC : (fn_code f) ! pc = Some ib)
  (IBIS: iblock_istep AnnotNone ge sp bc rs0 m0 (entry ib) rs1 m1 (Some fin))
  (AGREE : agree  [fn_brs f] rs0 rs0')
  (FS : final_step ge stk f sp rs1 m1 bc fin t s)
  : exists s' : state, plus (step AnnotNone) tge (State stk' f' sp pc rs0' m0 bc) t s' /\ match_states s s'.
Proof.
  exploit expanse_correct; eauto.
  destruct 1.
  set (tct := xpc f' stk' tge sp pc (xpn hsi) (xpn hsf) hxp).
  destruct hbnd as (hbnd1 & hbnd2).
  set (ct := bsc f ge tct (xpr hsi) hbnd2 symbols_preserved).
  rewrite iblock_istep_run_equiv in IBIS.
  exploit (XP.basic_simu (xpr hsf) ct); simpl; eauto.
  { destruct hsi, hsf; simpl in *; eauto. }
  intros (rs1' & XISTEP & AG1).
  exploit final_simu; eauto.
  - erewrite iblock_istep_preserv_brs_bnd in hbnd1; eauto.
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

Program Definition ipass : IPass (BTL.sem AnnotNone) (BTL.sem AnnotNone) :=
  {|
    ipass_spec := mkpass match_prog;
    ipass_impl := transf_program;
  |}.
Next Obligation. apply transf_program_match;   assumption. Qed.
Next Obligation. apply transf_program_correct; assumption. Qed.

End BTL_BasicSimu_Expanser.
