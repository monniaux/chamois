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

(** Proof of security of the CFC counter-measure *)

Require Import Coqlib List Maps Integers.
Import ListNotations.
Require Import AST Linking Smallstep Events.
Require Import Globalenvs Values Kildall.
Require Import Op Registers Memory RTL.
Require Import CounterMeasures CFC CFCproof.
Require Import RTLtyping RTLpast RTLfault.

(** Static specification *)

Global Hint Unfold transf_cond set_xor_gsr add_test : rtlcm.

Ltac extlia := unfold rts, gsr in *; Coqlib.extlia.

Lemma transf_code_load_inv : forall f env pc trap chunk addr args res pc',
    wt_function f env ->
    (fn_code (transf_function f)) ! pc = Some (Iload trap chunk addr args res pc') ->
    exists pc, (fn_code f) ! pc = Some (Iload trap chunk addr args res pc').
Proof.
  intros * WT. unfold transf_function; simpl.
  destruct (in_dec _ _); eauto. intros FIND.
  destruct CounterMeasures.transf_function eqn:TR. eapply transf_function_inv in TR; eauto.
  2-12:intros; repeat constructor.
  inv_transf_function.
Qed.

Lemma transf_code_builtin_inv : forall f env pc ef args res pc',
    wt_function f env ->
    (fn_code (transf_function f)) ! pc = Some (Ibuiltin ef args (BR res) pc') ->
    exists pc, (fn_code f) ! pc = Some (Ibuiltin ef args (BR res) pc').
Proof.
  intros * WT. unfold transf_function; simpl.
  destruct (in_dec _ _); eauto. intros FIND.
  destruct CounterMeasures.transf_function eqn:TR. eapply transf_function_inv in TR; eauto.
  2-12:intros; repeat constructor.
  inv_transf_function.
Qed.

Lemma transf_code_call_inv : forall f env pc sig fid args res pc',
    wt_function f env ->
    (fn_code (transf_function f)) ! pc = Some (Icall sig fid args res pc') ->
    exists pc, (fn_code f) ! pc = Some (Icall sig fid args res pc').
Proof.
  intros * WT. unfold transf_function; simpl.
  destruct (in_dec _ _); eauto. intros FIND.
  destruct CounterMeasures.transf_function eqn:TR. eapply transf_function_inv in TR; eauto.
  2-12:intros; repeat constructor.
  inv_transf_function.
Qed.

Ltac destruct_disjs :=
  repeat match goal with H: _ \/ _ |- _ => destruct H end.

Lemma transf_code_set_gsr_inv f env : forall pc op rs d,
    wt_function f env ->
    In (Harden CFC) (fn_attr f) ->
    let code := fn_code (transf_function f) in
    code!pc = Some (Iop op rs (gsr f) d) ->
    (op = (Ointconst (Int.repr 42)) /\ rs = [])
    \/ (exists abort c rs' pcf pc1 pc2 pred,
          spec_seq_inv (fun pc => pc <> fn_entrypoint (transf_function f)) abort code
            pc (Iop op rs (gsr f) d)
            pcf (transf_cond (gsr f) (rts f) c rs' pc1 pc2 pred) (CTwoExits pc1 pc2)).
Proof.
  intros * WT HARDEN ? FIND; subst code. unfold transf_function in *; simpl in *.
  destruct (in_dec _ _); try contradiction.
  destruct CounterMeasures.transf_function eqn:TR. eapply transf_function_inv in TR; eauto.
  2-12:intros; repeat constructor.
  destruct TR as (?&?&?). simpl in *. destruct_disjs; destruct_conjs; eauto 12.
  all:inv_transf_function.
  - eapply max_reg_function_def in H0; simpl; eauto. extlia.
Qed.

Lemma transf_code_cond_inv f env : forall pc c rs pc1 pc2 pred,
    wt_function f env ->
    In (Harden CFC) (fn_attr f) ->
    let code := fn_code (transf_function f) in
    code!pc = Some (Icond c rs pc1 pc2 pred) ->
    (exists abort pcf c' rs' pc1' pc2' pred',
        (fn_code f)!pcf = Some (Icond c' rs' pc1' pc2' pred')
        /\ spec_seq_inv (fun pc => pc <> fn_entrypoint (transf_function f)) abort code
            pc (Icond c rs pc1 pc2 pred)
            pcf (transf_cond (gsr f) (rts f) c' rs' pc1' pc2' pred') (CTwoExits pc1' pc2')
        /\ code!abort = Some (Ibuiltin EF_cm_catch [] BR_none abort)).
Proof.
  intros * WT HARDEN ? FIND; subst code. unfold transf_function in *; simpl in *.
  destruct (in_dec _ _); try contradiction.
  destruct CounterMeasures.transf_function eqn:TR. eapply transf_function_inv in TR; eauto.
  2-12:intros; repeat constructor.
  destruct TR as (?&?&?). simpl in *. destruct_disjs; destruct_conjs; eauto 12.
  all:inv_transf_function.
Qed.

Lemma transf_function_Harden : forall fn,
    In (Harden CFC) (fn_attr (transf_function fn)) <-> In (Harden CFC) (fn_attr fn).
Proof. reflexivity. Qed.

Section CFC.

Variable prog: program.
Variable tprog: program.
Hypothesis TRANSL: match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

Hypothesis WT: wt_program prog.

Ltac external_call_nofault :=
  exfalso;
  repeat
    match goal with
    | H:external_call _ _ _ _ [_] _ _ |- _ =>
        eapply external_call_nofault in H; inv H
    | H:forall f, _ <> _ |- False => eapply H; eauto
    end.

Ltac simplify_xors :=
  match goal with
  | EQ: ?x = Vint _ |- context [?x] => rewrite EQ; simpl
  | EQ: ?x = Vint _, H: context [?x] |- _ => rewrite EQ in H; simpl in H
  | |- context [Int.xor ?x (Int.xor ?x _)] =>
      rewrite <- Int.xor_assoc, Int.xor_idem, Int.xor_zero_l; simpl
  | H:context [Int.xor ?x (Int.xor ?x _)] |- _ =>
      rewrite <- Int.xor_assoc, Int.xor_idem, Int.xor_zero_l in H; simpl in H
  end.

Ltac simplify_tests :=
  match goal with
  | |- context [Int.eq ?x ?x] => rewrite Int.eq_true; simpl
  | |- context [Int.eq _ _] => rewrite Int.eq_false by (intros ?; eauto); simpl
  end.

Ltac imply_condition :=
  match goal with
  | H: eval_condition _ ?rs _ = Some _ |- eval_condition _ ?rs' _ = Some _ =>
      replace rs' with rs; eauto;
      apply map_ext_in; intros * IN; rewrite Regmap.gso; auto
  | H1: eval_condition _ ?rs _ = Some _, H2: eval_condition _ ?rs' _ = Some _ |- _ =>
      replace rs' with rs in H2;
      [rewrite H1 in H2; inv H2|apply map_ext_in; intros * IN; rewrite Regmap.gso; auto]
  end.

Ltac do_step :=
  simpl;
  match goal with
  (* step *)
  | |- step _ (RTL.State _ _ _ (if ?b then _ else _) _ _) _ _ =>
      try (instantiate (1:=if b then _ else _)); destruct b
  | |- step _ (if ?b then _ else _) _ _ =>
      try (instantiate (1:=if b then _ else _)); destruct b
  | H: _ ! ?pc = Some (Inop _) |- step _ (RTL.State _ _ _ ?pc _ _) _ _ =>
      eapply RTL.exec_Inop; eauto; simpl; eauto
  | H: _ ! ?pc = Some (Iop _ _ _ _) |- step _ (RTL.State _ _ _ ?pc _ _) _ _ =>
      eapply RTL.exec_Iop; eauto; simpl; eauto
  | H: _ ! ?pc = Some (Icond _ _ _ _ _) |- step _ (RTL.State _ _ _ ?pc _ _) _ _ =>
      eapply RTL.exec_Icond; eauto; try imply_condition; simpl
  (* fstep *)
  | |- fstep _ (Valid (State _ _ _ (if ?b then _ else _) _ _)) _ _ =>
      try (instantiate (1:=if b then _ else _)); destruct b eqn:Hb
  | |- fstep _ (if ?b then _ else _) _ _ =>
      try (instantiate (1:=if b then _ else _)); destruct b eqn:Hb
  | |- fstep _ _ _ (Valid _) =>
      instantiate (1:=RTL.State _ _ _ _ _ _); simpl
  | H: _ ! ?pc = Some (Inop _) |- fstep _ (Valid (State _ _ _ ?pc _ _)) _ _ =>
      constructor;
      eapply exec_Inop; eauto; simpl; eauto
  | H: _ ! ?pc = Some (Iop _ _ _ _) |- fstep _ (Valid (State _ _ _ ?pc _ _)) _ _ =>
      constructor;
      eapply exec_Iop; eauto; simpl; eauto
  | H: _ ! ?pc = Some (Icond _ _ _ _ _) |- fstep _ (Valid (State _ _ _ ?pc _ _)) _ _ =>
      constructor;
      eapply exec_Icond; eauto; try imply_condition; simpl
  | H: _ ! ?pc = Some (Ibuiltin EF_cm_catch _ _ _) |- fstep _ (Valid (State _ _ _ ?pc _ _)) _ _ =>
      eapply exec_IbuiltinCatch; eauto
  end.

Tactic Notation "star_step" int_or_var(n) :=
  do n (try (eapply star_left; eauto using Eapp_E0)); try apply star_refl.

Ltac simplify_regs :=
  match goal with
  | |- context [(_ # ?x <- _) # ?x] => rewrite Regmap.gss
  | |- context [(_ # _ <- _) # _] => rewrite Regmap.gso by auto
  | H: context [(_ # ?x <- _) # ?x] |- _ => rewrite Regmap.gss in H
  | H: context [(_ # _ <- _) # _] |- _ => rewrite Regmap.gso in H by auto
  end.

Ltac simplify_ctx :=
  simpl in *;
  match goal with
  | H:Some _ = Some _ |- _ => inv H
  | H:Vint _ = Vint _ |- _ => inv H
  | _ => (simplify_regs||simplify_xors||simplify_tests)
  end.

Opaque transf_function.

(** Necessary invariant : the value in GSR is always an integer *)

Section gsr_state.

(* Variable gsr : function -> reg. *)
Definition pgsr fn :=
  match (fn_code fn) ! (fn_entrypoint fn) with
  | Some (Iop _ _ gsr _) => gsr
  | _ => xH
  end.

Definition gsr_reg fn (rs : regset) :=
  In (Harden CFC) (fn_attr fn) -> exists i, rs#(pgsr fn) = Vint i.

Inductive gsr_stack: list RTL.stackframe -> Prop :=
| gsr_frames_nil: gsr_stack nil
| gsr_frames_cons: forall tail res f sp pc rs
           (REGS: gsr_reg f rs)
           (TAIL: gsr_stack tail),
  gsr_stack
    ((Stackframe res f sp pc rs) :: tail).

Inductive gsr_state: RTL.state -> Prop :=
| gsr_regular_states: forall stk f sp pc rs m
        (REG : pc = fn_entrypoint f \/ gsr_reg f rs)
        (STACK: gsr_stack stk),
      gsr_state (RTL.State stk f sp pc rs m)
  | gsr_callstates: forall stk f args m
      (STACK: gsr_stack stk),
      gsr_state (RTL.Callstate stk f args m)
  | gsr_returnstates: forall stk v m
    (STACK: gsr_stack stk),
      gsr_state (RTL.Returnstate stk v m).

Lemma pgsr_is_gsr :
  forall b ros fn,
    In (Harden CFC) (fn_attr fn) ->
    find_function ge b ros = Some (Internal fn) ->
    pgsr (transf_function fn) = gsr fn.
Proof.
  intros. unfold pgsr.
  edestruct transf_function_entry as (?&EQ2); [eauto|now rewrite EQ2].
Qed.

Lemma steps_gsr_state : forall st0 t st,
    RTL.initial_state tprog st0 ->
    star step tge st0 t st ->
    gsr_state st.
Proof.
  intros * INIT STAR.
  rewrite star_star' in STAR.
  induction STAR; subst.
  - inv INIT. repeat constructor.
  - specialize (IHSTAR INIT).
    inv H; inv IHSTAR.
    1-10:econstructor; eauto. 5:econstructor; eauto.
    1-8:destruct (in_dec eq_function_attr (Harden CFC) (fn_attr f)); [|try right; intros; congruence].
    all:rewrite <-star_star' in STAR.
    all:try (eapply steps_has_function in STAR as STEPS; eauto; [|now (simpl; eauto 7)];
             destruct STEPS as (?&?&FIND);
             eapply find_function_translated_inv in FIND as (fd'&FIND&EQ); eauto;
             destruct fd'; inv EQ).
    all:repeat
          match goal with
          | H: ?pc = _ \/ _ |- _ => destruct H; subst
          | H: In (Harden CFC) (fn_attr (transf_function _)) |- _ =>
              rewrite transf_function_Harden in H
          | EQ: (fn_code _) ! (fn_entrypoint _) = _ |- _ =>
              edestruct transf_function_entry as (?&EQ2); [eauto|]; rewrite EQ2 in EQ; inv EQ
          | _ => now (constructor; eauto)
          end.
    2-6:assert (exists env, wt_function f0 env) as (env&WTF) by
        (eapply find_function_inversion in FIND as (?&IN); eapply WT in IN; inv IN; eauto).
    + (* entrypoint *)
      simpl in *. inv H1.
      right. intros _. erewrite pgsr_is_gsr, Regmap.gss; eauto.
    + (* Iop *)
      right. intros HARD'. specialize (H HARD') as (?&GSR).
      rewrite Regmap.gsspec. destruct (peq _ _); subst; eauto.
      erewrite pgsr_is_gsr in *; eauto.
      eapply transf_code_set_gsr_inv in H0 as [(?&?)|(?&?)]; eauto; subst.
      * (* entrypoint *)
        simpl in *. inv H1; eauto.
      * (* set gsr later *)
        assert (gsr f0 <> rts f0) as NEQ by (unfold gsr, rts; lia).
        inv_transf_function; try extlia.
        1,2:simpl in *; inv H1; rewrite GSR.
        1,2:do 3 step_back; repeat simplify_ctx; eauto.
    + (* Iload *)
      right. intros ?. rewrite Regmap.gso; auto.
      erewrite pgsr_is_gsr; eauto. intros ?; subst.
      eapply transf_code_load_inv in H0 as (?&FIND'); eauto. eapply max_reg_function_def in FIND'; simpl; eauto.
      unfold gsr, Ple in *. lia.
    + (* Callstate *)
      auto.
    + (* Ibuiltin *)
      right.
      destruct res; simpl; auto.
      unfold gsr_reg. rewrite Regmap.gso; eauto.
      erewrite pgsr_is_gsr; eauto. intros ?; subst.
      eapply transf_code_builtin_inv in H0 as (?&FIND'); eauto. eapply max_reg_function_def in FIND'; simpl; eauto.
      unfold gsr, Ple in *. lia.
    + (* Returnstate *)
      inv STACK.
      econstructor; eauto. right.
      intros ?. rewrite Regmap.gso; eauto.
      erewrite pgsr_is_gsr; eauto. intros ?; subst.
      eapply star_star', return_has_predecessor_call in STAR as (?&?&?&?&CALL); eauto.
      eapply transf_code_call_inv in CALL as (?&FIND'); eauto. eapply max_reg_function_def in FIND'; simpl; eauto.
      unfold gsr, Ple in *. lia.
Qed.

End gsr_state.

(** Actual security proof. First, handle the fault step *)

Lemma mk_signatures_neq : forall d1 d2,
    fst (mk_signatures d1 d2) <> snd (mk_signatures d1 d2).
Proof.
  unfold mk_signatures. intros.
  destruct (Int.eq _ _) eqn:?EQ; simpl.
  destruct (Int.eq _ Int.zero) eqn:?EQ; simpl.
  all:repeat
        match goal with
        | H: Int.eq _ _ = true |- _ => apply Int.same_if_eq in H; subst
        end.
  - rewrite <- EQ, EQ0. apply Int.one_not_zero.
  - intros * EQ1; rewrite EQ, EQ1, Int.eq_true in EQ0; inv EQ0.
  - intros * EQ0; rewrite EQ0, Int.eq_true in EQ; inv EQ.
Qed.

Opaque mk_signatures.

Lemma fault_step: forall st0 t0 st1 (attacked: function) st2,
    In (Harden CFC) (fn_attr attacked) ->
    RTL.initial_state tprog st0 ->
    star step tge st0 t0 st1 ->
    fstep tge (Valid st1) [Event_fault (Fault_invertcond attacked)] st2 ->
    gets_caught tprog st2
    \/ (exists (st' : RTL.state) (t' : trace),
          star fstep tge st2 t' (Valid st') /\ nofault t' /\ star step tge st1 t' st').
Proof.
  intros * HARDEN INIT STEPS FSTEP.
  inv FSTEP.
  1:{ apply step_nofault in H0. inv H0.
      specialize (H2 _ eq_refl). inv H2. }
  apply Eqdep.EqdepTheory.inj_pair2 in H0; subst.
  assert (exists b ros, find_function tge b ros = Some (Internal attacked)) as (?&?&FIND).
  { subst tge.
    eapply steps_has_function in STEPS; eauto. simpl; auto. }
  eapply find_function_translated_inv in FIND as (fd&FIND&EQ); eauto.
  destruct fd; inv EQ.
  rewrite transf_function_Harden in HARDEN.
  assert (exists env, wt_function f env) as (env&WTF).
  { eapply find_function_inversion in FIND as (?&IN).
    eapply WT in IN. inv IN. eauto. }
  eapply transf_code_cond_inv in H1 as COND; eauto.
  edestruct transf_function_entry as (?&ENTRY); [eauto|].
  assert (gsr f <> rts f) by (unfold gsr, rts; lia).
  assert (exists i, rs # (gsr f) = Vint i) as (vgsr&GSR).
  { eapply steps_gsr_state in STEPS; eauto.
    inv STEPS. destruct REG as [?|REG]; subst.
    - congruence.
    - unfold gsr_reg in REG. erewrite pgsr_is_gsr in REG; eauto.
  }

  destruct_conjs.
  assert (forall r, In r x5 -> r <> rts f) as NORTS.
  { intros.
    eapply max_reg_function_use in H0; eauto.
    unfold rts. extlia. }

  Ltac inv_equalities :=
    match goal with
    | H1: ?x = Some _, H2: ?x = Some _ |- _ => rewrite H2 in H1; inv H1
    end.

  inv_transf_function; inv_equalities.
  - left.
    star_step 6; repeat do_step; simpl.
    1,2:repeat simplify_ctx; reflexivity.
    1,2:rewrite Int.eq_false; eauto using mk_signatures_neq; simpl.
    all:repeat do_step.
    Unshelve. auto using Caught.
  - (* the condition was inverted *)
    assert (rs # (rts f) = Vint (Int.xor vgsr (if b then fst (mk_signatures x6 x7) else snd (mk_signatures x6 x7)))) as RTS.
    { do 2 step_back.
      1,2:repeat simplify_ctx.
      1,2:assert (b0 = b) by (now imply_condition); subst.
      1,2:destruct b; simpl in *; auto; try congruence.
    }
    left.
    star_step 4; repeat do_step; simpl.
    1,2:repeat simplify_ctx; reflexivity.
    1,2:rewrite Int.eq_false; eauto using mk_signatures_neq; simpl.
    all:repeat do_step.
    Unshelve. auto using Caught with bool.
  - (* the check in the first branch was inverted *)
    assert (fst (mk_signatures x6 x7) <> snd (mk_signatures x6 x7)) as NEQ by (eauto using mk_signatures_neq).
    assert (vgsr = fst (mk_signatures x6 x7)); subst.
    { do 4 step_back.
      all:destruct b0, b1; try congruence.
      all:repeat simplify_ctx.
      all:destruct (rs # (gsr f)); simpl in *; try congruence.
      all:repeat simplify_ctx; try reflexivity.
      imply_condition.
    }
    assert (b = false); subst.
    { now repeat simplify_ctx. }
    left.
    star_step 2; repeat do_step.
  - (* the check in the second branch was inverted *)
    assert (fst (mk_signatures x6 x7) <> snd (mk_signatures x6 x7)) as NEQ by (eauto using mk_signatures_neq).
    assert (vgsr = snd (mk_signatures x6 x7)); subst.
    { do 4 step_back.
      all:destruct b0, b1; try congruence.
      all:repeat simplify_ctx.
      all:destruct (rs # (gsr f)); simpl in *; try congruence.
      all:repeat simplify_ctx; try reflexivity.
      imply_condition.
    }
    assert (b = false); subst.
    { now repeat simplify_ctx. }
    left.
    star_step 2; repeat do_step.
Qed.

Lemma multi_step: forall st0 st1 st2 t1 (attacked: function) t2,
    In (Harden CFC) (fn_attr attacked) ->
    RTL.initial_state tprog st0 ->
    star step tge st0 t1 st1 ->
    star fstep tge (Valid st1) t2 st2 ->
    last_event_is_fault (Fault_invertcond attacked) t2 ->
    gets_caught tprog st2
    \/ (exists st' t',
          star fstep tge st2 t' (Valid st')
          /\ nofault t'
          /\ star step tge st1 (ignore_faults t2 ** t') st').
Proof.
  intros * HARDEN.
  remember (Valid st1) as st1'.
  intros INIT PSTEP FSTEP FAULT. revert st1 t1 Heqst1' PSTEP.
  induction FSTEP; subst; intros.
  - (* no step, impossible *)
    inv FAULT.
  - (* one step, fault now or later? *)
    apply last_event_is_fault_app_inv in FAULT as [(F1&NIL2)|(NF1&F2)]; subst.
    + (* now *)
      apply fstep_trace_length in H as LEN.
      repeat
        match goal with
        | H: last_event_is_fault _ _ |- _ => inv H; simpl in *; try lia
        end.
      eapply fault_step in H as [CAUGHT|(st'&?&FSTEP'&NFAULT&STEPS)]; eauto.
      * left. unfold gets_caught in *.
        eapply star_determinacy in FSTEP as [DET|(DET&NIL)]; eauto. 2:constructor.
        apply Caught_stuck in DET as Stuck. destruct Stuck; subst; auto.
      * destruct (Caught_or_not s3); subst; [left; constructor|right].
        destruct s3; try congruence.
        eapply star_determinacy in FSTEP' as [DET|(DET&NIL)]; eauto; subst.
        apply star_fstep_step in DET.
        exists s, E0.
        split; [|split]; auto. 1,3:constructor.
        eapply star_trans; eauto.
    + (* later *)
      destruct s2.
      2:{ apply Caught_stuck in FSTEP as (?&_); subst.
          inv F2. }
      apply fstep_step in H as STEP1; auto.
      assert (star step tge st0 (t0 ** t1) s) as SSTEP by eauto using star_right.
      specialize (IHFSTEP F2 _ _ eq_refl SSTEP).
      destruct IHFSTEP as [CAUGHT|(st'&?&FSTEP'&NFAULT&STEPS)]; auto.
      right.
      do 2 esplit. split; [|split]; eauto.
      rewrite ignore_faults_app, Eapp_assoc.
      eapply star_left; eauto.
      rewrite nofault_ignore_faults; auto.
Qed.

Theorem transf_program_secure: forall (attacked: function),
    In (Harden CFC) (fn_attr attacked) ->
    secure_against tprog (Fault_invertcond attacked).
Proof.
  intros ??? INIT FSTEP FAULT.
  eapply multi_step with (t1:=E0); eauto.
  constructor.
Qed.

End CFC.
