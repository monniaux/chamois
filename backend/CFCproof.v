(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Copyright VERIMAG. All rights reserved.                   *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib List Maps Integers.
Import ListNotations.
Require Import AST Linking Smallstep.
Require Import Globalenvs Values.
Require Import Op Registers Memory RTL.
Require Import CounterMeasures CFC.

Definition match_prog (prog tprog: program) :=
  match_program (fun cunit f tf => tf = transf_fundef f) eq prog tprog.

Lemma transf_program_match:
  forall prog tprog, transf_program prog = tprog -> match_prog prog tprog.
Proof.
  intros. subst. eapply match_transform_program; eauto.
Qed.

Global Hint Unfold transf_cond set_xor_gsr add_test : rtlcm.

Section CFC.

Variable prog: program.
Variable tprog: program.
Hypothesis TRANSL: match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

(** Static properties *)

Lemma sig_preserved:
  forall f, funsig (transf_fundef f) = funsig f.
Proof.
  intros []; try reflexivity; simpl.
Qed.

Lemma symbols_preserved:
  forall id,
  Genv.find_symbol tge id = Genv.find_symbol ge id.
Proof.
  apply (Genv.find_symbol_transf TRANSL).
Qed.

Lemma senv_preserved:
  Senv.equiv ge tge.
Proof.
  apply (Genv.senv_transf TRANSL).
Qed.

Lemma functions_translated:
  forall v f,
  Genv.find_funct ge v = Some f ->
  Genv.find_funct tge v = Some (transf_fundef f).
Proof.
  apply (Genv.find_funct_transf TRANSL).
Qed.

Lemma function_ptr_translated:
  forall v f,
  Genv.find_funct_ptr ge v = Some f ->
  Genv.find_funct_ptr tge v = Some (transf_fundef f).
Proof.
  apply (Genv.find_funct_ptr_transf TRANSL).
Qed.

Lemma find_function_translated:
  forall ros rs fd,
  find_function ge ros rs = Some fd ->
  find_function tge ros rs = Some (transf_fundef fd).
Proof.
  unfold find_function; intros. destruct ros as [r|id].
  eapply functions_translated; eauto.
  rewrite symbols_preserved. destruct (Genv.find_symbol ge id); try congruence.
  eapply function_ptr_translated; eauto.
Qed.

Lemma functions_translated_inv:
  forall v tf,
  Genv.find_funct tge v = Some tf ->
  exists f, Genv.find_funct ge v = Some f /\ tf = transf_fundef f.
Proof.
  apply (Genv.find_funct_transf_inv TRANSL).
Qed.

Lemma function_ptr_translated_inv:
  forall v tf,
  Genv.find_funct_ptr tge v = Some tf ->
  exists f, Genv.find_funct_ptr ge v = Some f /\ tf = transf_fundef f.
Proof.
  apply (Genv.find_funct_ptr_transf_inv TRANSL).
Qed.

Lemma find_function_translated_inv:
  forall ros rs tfd,
  find_function tge ros rs = Some tfd ->
  exists fd, find_function ge ros rs = Some fd /\ tfd = (transf_fundef fd).
Proof.
  unfold find_function; intros. destruct ros as [r|id].
  eapply functions_translated_inv; eauto.
  rewrite <-symbols_preserved. destruct (Genv.find_symbol tge id); try congruence.
  eapply function_ptr_translated_inv; eauto.
Qed.

Lemma transf_code_non_cond:
  forall f pc i,
    f.(fn_code)!pc = Some i ->
    (forall c rs d1 d2 pred, i <> Icond c rs d1 d2 pred) ->
    (transf_function f).(fn_code)!pc = Some i.
Proof.
  intros * FIND NOTCOND; simpl.
  destruct (in_dec _ _); auto.
  destruct (CounterMeasures.transf_function) eqn:TR; simpl.
  eapply transf_function_correct in TR; eauto.
  destruct i; simpl in *; inv_seq; auto.
  congruence.
Qed.

Ltac TRANSF := apply transf_code_non_cond; [eauto|congruence].

Definition gsr f := Pos.succ (max_reg_function f).
Definition rts f := Pos.succ (Pos.succ (max_reg_function f)).

Lemma transf_function_entry :
  forall f,
    In (Harden CFC) (fn_attr f) ->
    let f' := transf_function f in
    exists i, (fn_code f')!(fn_entrypoint f') = Some (Iop (Ointconst i) [] (gsr f) (fn_entrypoint f)).
Proof.
  intros * FIND NOTCOND; simpl.
  destruct (in_dec _ _); auto; [|congruence].
  destruct (CounterMeasures.transf_function) eqn:TR; simpl.
  eapply transf_function_entry in TR; eauto; inv_seq; eauto.
Qed.

Lemma transf_code_cond:
  forall f pc c rs d1 d2 pred,
    In (Harden CFC) (fn_attr f) ->
    f.(fn_code)!pc = Some (Icond c rs d1 d2 pred) ->
    exists abort, spec_seq abort (fn_code (transf_function f)) pc (transf_cond (gsr f) (rts f) c rs d1 d2 pred) (CTwoExits d1 d2).
Proof.
  intros * FIND NOTCOND; simpl.
  destruct (in_dec _ _); auto; [|congruence].
  destruct (CounterMeasures.transf_function) eqn:TR; simpl.
  eapply transf_function_correct in TR; eauto; simpl in TR; destruct_conjs; eauto.
Qed.

(** Simulation invariant *)

Definition match_regs (fn : function) (rs rs' : regset) :=
    (forall r, (r <= RTL.max_reg_function fn)%positive -> rs'#r = rs#r)
  /\ (In (Harden CFC) fn.(fn_attr) -> exists i, rs'#(gsr fn) = Vint i).

Inductive match_stacks: list RTL.stackframe -> list RTL.stackframe -> Prop :=
| match_frames_nil: match_stacks nil nil
| match_frames_cons: forall tail tail'
           res f sp pc rs rs' (REGS : match_regs f rs rs')
           (REG_OK : (res <= max_reg_function f)%positive)
           (TAIL: match_stacks tail tail'),
  match_stacks
    ((Stackframe res f sp pc rs) :: tail)
    ((Stackframe res (transf_function f) sp pc rs') :: tail').

Inductive match_states: RTL.state -> RTL.state -> Prop :=
| match_regular_states: forall stk stk' f sp pc rs rs' m
        (REGS : match_regs f rs rs')
        (STACKS: match_stacks stk stk'),
      match_states (State stk f sp pc rs m)
                   (State stk' (transf_function f) sp pc rs' m)
  | match_callstates: forall stk stk' f args m
      (STACKS: match_stacks stk stk'),
      match_states (Callstate stk f args m)
                   (Callstate stk' (transf_fundef f) args m)
  | match_returnstates: forall stk stk' v m
    (STACKS: match_stacks stk stk'),
      match_states (Returnstate stk v m)
                   (Returnstate stk' v m).

(** Initial state *)

Lemma transf_initial_states:
  forall st1, initial_state prog st1 -> exists st2, initial_state tprog st2 /\ match_states st1 st2.
Proof.
  intros. inv H. econstructor; split.
  - econstructor.
    + eapply (Genv.init_mem_transf TRANSL); eauto.
    + rewrite symbols_preserved. rewrite (match_program_main TRANSL). eauto.
    + eapply function_ptr_translated; eauto.
    + rewrite sig_preserved; auto.
  - econstructor; constructor.
Qed.

(** Final state *)

Lemma transf_final_states:
  forall st1 st2 r
         (MATCH : match_states st1 st2)
         (FINAL : final_state st1 r),
    final_state st2 r.
Proof.
  intros. inv FINAL. inv MATCH. inv STACKS.
  constructor.
Qed.

(** Step simulation *)

Lemma match_regs_assign :
  forall f rs rs' res v
         (RES_OK : (res <= (max_reg_function f))%positive)
         (MATCH_REGS : match_regs f rs rs'),
    match_regs f (rs # res <- v) (rs' # res <- v).
Proof.
  unfold match_regs. intros.
  destruct MATCH_REGS as (REGS1 & REGS3).
  split; intros.
  - destruct (peq r res).
    { subst r. repeat rewrite Regmap.gss. reflexivity. }
    repeat rewrite Regmap.gso by congruence.
    auto.
  - unfold gsr. rewrite Regmap.gso by lia. auto.
Qed.

Lemma params_of_builtin_args_In {A} : forall (r: A) arg args,
    In arg args ->
    In r (params_of_builtin_arg arg) ->
    In r (params_of_builtin_args args).
Proof.
  intros * IN1 IN2.
  induction args; inv IN1; simpl; auto with datatypes.
Qed.

Lemma eval_builtin_arg_match : forall rs rs' sp m a v,
    (forall r, In r (params_of_builtin_arg a) -> rs' # r = rs # r) ->
    Events.eval_builtin_arg ge (fun r => rs # r) sp m a v ->
    Events.eval_builtin_arg ge (fun r => rs' # r) sp m a v.
Proof.
  induction a; intros * INCL EVAL; inv EVAL; try econstructor; eauto.
  1:{ replace (rs # x) with (rs' # x); [econstructor|].
      apply INCL; simpl; auto. }
  all:try eapply IHa1; try eapply IHa2; eauto.
  all:intros; apply INCL; simpl; auto with datatypes.
Qed.

Fact Eapp_E0 : Events.E0 = Events.Eapp Events.E0 Events.E0.
Proof. reflexivity. Qed.

Lemma step_simulation:
  forall s1 t s2 (STEP : step ge s1 t s2)
    s1' (MS: match_states s1 s1'),
  exists s2', plus step tge s1' t s2' /\ match_states s2 s2'.
Proof.
  intros. inv STEP; inv MS.

  - (* Inop *)
    eexists. split; [|constructor]; eauto.
    + apply plus_one, exec_Inop. TRANSF.

  - (* Iop *)
    eexists. split; [|constructor]; eauto.
    + eapply plus_one, exec_Iop. TRANSF.
      erewrite eval_operation_preserved; eauto using symbols_preserved.
      replace (rs' ## args) with (rs ## args); eauto.
      apply map_ext_in. intros * IN.
      destruct REGS as (REGS1&_). rewrite REGS1; auto.
      eapply max_reg_function_use; eauto.
    + apply match_regs_assign; auto.
      eapply max_reg_function_def; eauto.

  - (* Iload *)
    eexists. split; [|constructor]; eauto.
    + eapply plus_one, exec_Iload. TRANSF.
      assert (eval_addressing tge sp addr rs' ## args = eval_addressing ge sp addr rs ## args) as ADDR.
      { erewrite eval_addressing_preserved; eauto using symbols_preserved.
        replace (rs' ## args) with (rs ## args); eauto.
        apply map_ext_in. intros * IN.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto.
      }
      inv H0.
      * eapply has_loaded_normal; eauto.
        congruence.
      * eapply has_loaded_default; eauto.
        now rewrite ADDR.
    + apply match_regs_assign; auto.
      eapply max_reg_function_def; eauto.

  - (* Istore *)
    eexists. split; [|constructor]; eauto.
    + eapply plus_one, exec_Istore. TRANSF.
      * erewrite eval_addressing_preserved; eauto using symbols_preserved.
        replace (rs' ## args) with (rs ## args); eauto.
        apply map_ext_in. intros * IN.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto; simpl; auto.
      * replace (rs' # src) with (rs # src); auto.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto; simpl; auto.

  - (* Icall *)
    eexists. split; [|do 2 econstructor; eauto].
    + replace (rs ## args) with (rs' ## args).
      2:{ apply map_ext_in. intros * IN.
          destruct REGS as (REGS1&_). rewrite REGS1; auto.
          eapply max_reg_function_use; eauto. simpl. destruct ros; simpl; auto. }
      eapply plus_one, exec_Icall. TRANSF.
      * apply find_function_translated; auto.
        destruct ros; simpl in *; auto.
        replace (rs' # r) with (rs # r); auto.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto; simpl; auto.
      * now rewrite sig_preserved.
    + eapply max_reg_function_def; eauto.

  - (* Itailcall *)
    eexists. split; [|econstructor; eauto].
    + replace (rs ## args) with (rs' ## args).
      2:{ apply map_ext_in. intros * IN.
          destruct REGS as (REGS1&_). rewrite REGS1; auto.
          eapply max_reg_function_use; eauto. simpl. destruct ros; simpl; auto. }
      eapply plus_one, exec_Itailcall. TRANSF.
      * apply find_function_translated; auto.
        destruct ros; simpl in *; auto.
        replace (rs' # r) with (rs # r); auto.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto; simpl; auto.
      * now rewrite sig_preserved.
      * auto.

  - (* Ibuiltin *)
    eexists. split; [|econstructor; eauto].
    + eapply plus_one, exec_Ibuiltin; eauto. TRANSF.
      * eapply Events.eval_builtin_args_preserved with (ge1:=ge); eauto using symbols_preserved.
        eapply list_forall2_imply; eauto.
        intros * IN1 IN2 EVAL.
        eapply eval_builtin_arg_match; [|eauto].
        intros * IN.
        destruct REGS as (REGS1&_). rewrite REGS1; auto.
        eapply max_reg_function_use; eauto; simpl; eauto using params_of_builtin_args_In.
      * eapply Events.external_call_symbols_preserved; eauto using senv_preserved.
    + destruct res; simpl; auto.
      apply match_regs_assign; auto.
      eapply max_reg_function_def; eauto.

  - (* Icond *)
    assert (forall r, In r args -> r <> rts f) as NORTS.
    { intros.
      eapply max_reg_function_use in H; eauto. unfold Ple in *.
      unfold rts. lia. }
    assert (rs' ## args = rs ## args) as EQARGS.
    { apply map_ext_in. intros * IN.
      destruct REGS as (REGS1&_). rewrite REGS1; auto.
      eapply max_reg_function_use; eauto. }

    destruct (in_dec eq_function_attr (Harden CFC) (fn_attr f)).
    (* boring case, the cond is unchanged *)
    2:{ eexists. split; [|econstructor; eauto].
        eapply plus_one, exec_Icond; eauto.
        - simpl. destruct (in_dec _ _ _); try contradiction; eauto.
        - now rewrite EQARGS.
    }
    (* the transformation happens here *)
    assert (FIND:=H).
    eapply transf_code_cond in H; eauto. inv_seq.
    destruct REGS as (REGS1 & (?&REGS3)); auto.
    eexists. split; [|econstructor; [|eauto]].
    + plus_step 6; try apply plus_one.
      * (* Duplicated condition *)
        eapply exec_Icond; eauto.
        rewrite EQARGS; eauto.
      * (* Set rts *)
        instantiate (1:=if b then _ else _).
        destruct b; eapply exec_Iop; eauto; simpl.
        1,2:setoid_rewrite REGS3; simpl; eauto.
      * (* Actual condition *)
        instantiate (1:=if b then _ else _).
        destruct b; eapply exec_Icond; eauto.
        1,2:replace (rs' # _ <- _ ## args) with (rs ## args); eauto.
        1,2:rewrite <- EQARGS.
        1,2:apply map_ext_in; intros * IN; rewrite Regmap.gso; auto.
      * (* Set gsr *)
        instantiate (1:=if b then _ else _).
        destruct b; eapply exec_Iop; eauto; simpl.
        1,2:rewrite Regmap.gss, Regmap.gso; [setoid_rewrite REGS3; simpl; eauto|].
        1,2:unfold gsr, rts; lia.
      * (* Test *)
        instantiate (1:=if b then _ else _).
        destruct b; eapply exec_Icond; eauto; simpl.
        1,2:rewrite Regmap.gss, <-Int.xor_assoc, Int.xor_idem, Int.xor_zero_l; simpl.
        1,2:rewrite Int.eq_true; reflexivity.
      * instantiate (1:=if b then _ else _).
        destruct b; simpl; eapply exec_Inop; eauto.
      * instantiate (1:=if b then _ else _).
        destruct b; simpl; eapply exec_Inop; eauto.
    + split; auto.
      * intros * Lt.
        destruct b; rewrite ? Regmap.gso; eauto.
        all:unfold rts, gsr; lia.
      * intros.
        destruct b; rewrite Regmap.gss; eauto.

  - (* Ijumptable *)
    eexists. split; [|econstructor; eauto].
    + eapply plus_one, exec_Ijumptable; eauto. TRANSF.
      replace (rs' # arg) with (rs # arg); eauto.
      destruct REGS as (REGS1&_). rewrite REGS1; auto.
      eapply max_reg_function_use; eauto; simpl; auto.

  - (* Ireturn *)
    eexists. split; [|econstructor; eauto].
    + replace (regmap_optget or Vundef rs) with (regmap_optget or Vundef rs').
      2:{ destruct or; simpl; auto.
          destruct REGS as (REGS1&_). rewrite REGS1; auto.
          eapply max_reg_function_use; eauto; simpl; auto. }
      eapply plus_one, exec_Ireturn; auto. TRANSF.

  - (* Callstate (internal) *)
    assert (forall r, (max_reg_function f < r)%positive -> (init_regs args (fn_params f)) # r = Vundef) as UNDEF.
    { intros * Lt.
      assert (~In r (fn_params f)) as NIN.
      { intros IN. apply max_reg_function_params in IN. unfold Ple in *. lia. }
      clear - NIN. revert args.
      induction (fn_params f); intros; simpl; auto using Regmap.gi.
      destruct args; auto using Regmap.gi.
      apply not_in_cons in NIN as (NEQ&NIN).
      rewrite Regmap.gso; auto.
    }

    destruct (in_dec eq_function_attr (Harden CFC) (fn_attr f)).
    (* change of entrypoint *)
    + eapply transf_function_entry in i as (?&ENTRY).
      eexists. split; [eapply plus_two|econstructor]; eauto using Eapp_E0.
      * apply exec_function_internal; eauto.
      * eapply exec_Iop; eauto.
        simpl; eauto.
      * split; auto.
        -- intros * Le. rewrite Regmap.gso; eauto.
           unfold gsr. lia.
        -- rewrite Regmap.gss; eauto.

    (* no change *)
    + eexists. split; [|econstructor; eauto].
      * apply plus_one.
        replace (fn_entrypoint f) with (fn_entrypoint (transf_function f))
          by (simpl; destruct (in_dec _ _); try congruence; auto).
        apply exec_function_internal; auto.
      * split; auto.
        intros; contradiction.

  - (* Callstate (external) *)
    eexists. split; [|econstructor; eauto].
    + apply plus_one, exec_function_external.
      eapply Events.external_call_symbols_preserved; eauto using senv_preserved.

  - (* Returnstate *)
    inv STACKS.
    eexists. split; [|econstructor; eauto].
    + apply plus_one. constructor.
    + apply match_regs_assign; auto.
Qed.

(** Correctness theorem *)

Theorem transf_program_correct:
  forward_simulation (semantics prog) (semantics tprog).
Proof.
  eapply forward_simulation_plus.
  - apply senv_preserved.
  - apply transf_initial_states.
  - apply transf_final_states.
  - apply step_simulation.
Qed.

(** Extra: backward simulation *)

Theorem transf_program_backward:
  backward_simulation (semantics prog) (semantics tprog).
Proof.
  apply forward_to_backward_simulation.
  - apply transf_program_correct.
  - apply semantics_receptive.
  - apply semantics_determinate.
Qed.

End CFC.
