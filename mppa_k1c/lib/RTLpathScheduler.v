(** RTLpath Scheduling from an external oracle. 

This module is inspired from [Duplicate] and [Duplicateproof]

*)

Require Import AST Linking Values Maps Globalenvs Smallstep Registers.
Require Import Coqlib Maps Events Errors Op.
Require Import RTL RTLpath RTLpathSE_theory.


Local Open Scope error_monad_scope.
Local Open Scope positive_scope.



(** External oracle returning the new RTLpath function and a mapping of new path_entries to old path_entries 

NB: the new RTLpath function is generated from the fn_code, the fn_entrypoint and the fn_path
It requires to check that the path structure is wf !

*)
Axiom untrusted_scheduler: RTLpath.function -> code * node * path_map * (PTree.t node).

(*
Extract Constant untrusted_scheduler => "TODO".
*)

Record match_function (dupmap: PTree.t node) (f1 f2: RTLpath.function): Prop := {
  preserv_fnsig: fn_sig f1 = fn_sig f2;
  preserv_fnparams: fn_params f1 = fn_params f2;
  preserv_fnstacksize: fn_stacksize f1 = fn_stacksize f2;
  preserv_entrypoint: dupmap!(f2.(fn_entrypoint)) = Some f1.(fn_entrypoint);
  dupmap_correct: 
   forall pc1 pc2, dupmap!pc2 = Some pc1 -> path_entry (*fn_code f1*) (fn_path f1) pc1 -> path_entry (*fn_code f2*) (fn_path f2) pc2 /\ symb_step_simu dupmap f1 f2 pc1 pc2
}.

(* TODO: remove these two stub parameters *)
Parameter transf_function: RTLpath.function -> res RTLpath.function.

Parameter transf_function_correct: 
 forall f f', transf_function f = OK f' -> exists dupmap, match_function dupmap f f'.

Theorem transf_function_preserves:
  forall f f',
  transf_function f = OK f' ->
     fn_sig f = fn_sig f' /\ fn_params f = fn_params f' /\ fn_stacksize f = fn_stacksize f'.
Proof.
  intros. exploit transf_function_correct; eauto.
  destruct 1 as (dupmap & [SIG PARAM SIZE ENTRY CORRECT]).
  intuition.
Qed.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef transf_function f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.


(** * Preservation proof *)

Inductive match_fundef: RTLpath.fundef -> RTLpath.fundef -> Prop :=
  | match_Internal dupmap f f': match_function dupmap f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Inductive match_stackframes: stackframe -> stackframe -> Prop :=
  | match_stackframe_intro dupmap res f sp pc rs1 rs2 f' pc'
      (TRANSF: match_function dupmap f f')
      (DUPLIC: dupmap!pc' = Some pc)
      (EQUIV: forall r : positive, rs1 !! r = rs2 !! r):
      match_stackframes (Stackframe res f sp pc rs1) (Stackframe res f' sp pc' rs2).

Inductive match_states: state -> state -> Prop :=
  | match_states_intro dupmap st f sp pc rs1 rs2 m st' f' pc'
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_function dupmap f f')
      (DUPLIC: dupmap!pc' = Some pc)
      (EQUIV: forall r : positive, rs1 !! r = rs2 !! r):
      match_states (State st f sp pc rs1 m) (State st' f' sp pc' rs2 m)
  | match_states_call:
    forall st st' f f' args m
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_fundef f f'),
      match_states (Callstate st f args m) (Callstate st' f' args m)
  | match_states_return:
    forall st st' v m
      (STACKS: list_forall2 match_stackframes st st'),
      match_states (Returnstate st v m) (Returnstate st' v m).

Lemma match_stackframes_equiv stf1 stf2 stf3:
  match_stackframes stf1 stf2 -> equiv_stackframe stf2 stf3 -> match_stackframes stf1 stf3.
Proof.
  destruct 1; intros EQ; inv EQ; try econstructor; eauto.
  intros; eapply eq_trans; eauto.
Qed.

Lemma match_stack_equiv stk1 stk2:
  list_forall2 match_stackframes stk1 stk2 -> 
  forall stk3, list_forall2 equiv_stackframe stk2 stk3 -> 
  list_forall2 match_stackframes stk1 stk3.
Proof.
  Local Hint Resolve match_stackframes_equiv.
  induction 1; intros stk3 EQ; inv EQ; econstructor; eauto.
Qed.

Lemma match_states_equiv s1 s2 s3: match_states s1 s2 -> equiv_state s2 s3 -> match_states s1 s3.
Proof.
  Local Hint Resolve match_stack_equiv.
  destruct 1; intros EQ; inv EQ; econstructor; eauto.
  intros; eapply eq_trans; eauto.
Qed.

Lemma transf_fundef_correct f f':
  transf_fundef f = OK f' -> match_fundef f f'.
Proof.
  intros TRANSF; destruct f; simpl; monadInv TRANSF.
  + exploit transf_function_correct; eauto.
    intros (dupmap & MATCH_F).
    eapply match_Internal; eauto.
  + eapply match_External.
Qed.

Definition match_prog (p tp: program) :=
  match_program (fun _ f tf => transf_fundef f = OK tf) eq p tp.

Lemma transf_program_match:
  forall prog tprog, transf_program prog = OK tprog -> match_prog prog tprog.
Proof.
  intros. eapply match_transform_partial_program_contextual; eauto.
Qed.

Section PRESERVATION.

Variable prog: program.
Variable tprog: program.

Hypothesis TRANSL: match_prog prog tprog.

Let pge := Genv.globalenv prog.
Let tpge := Genv.globalenv tprog.


Lemma symbols_preserved s: Genv.find_symbol tpge s = Genv.find_symbol pge s.
Proof.
  rewrite <- (Genv.find_symbol_match TRANSL). reflexivity.
Qed.

Lemma senv_preserved:
  Senv.equiv pge tpge.
Proof.
  eapply (Genv.senv_match TRANSL).
Qed.

Lemma functions_translated:
  forall (v: val) (f: fundef),
  Genv.find_funct pge v = Some f ->
  exists tf cunit, transf_fundef f = OK tf /\ Genv.find_funct tpge v = Some tf /\ linkorder cunit prog.
Proof.
  intros. exploit (Genv.find_funct_match TRANSL); eauto.
  intros (cu & tf & A & B & C).
  repeat eexists; intuition eauto.
  + unfold incl; auto.
  + eapply linkorder_refl.
Qed.

Lemma function_ptr_translated:
  forall v f,
  Genv.find_funct_ptr pge v = Some f ->
  exists tf,
  Genv.find_funct_ptr tpge v = Some tf /\ transf_fundef f = OK tf.
Proof.
  intros.
  exploit (Genv.find_funct_ptr_transf_partial TRANSL); eauto.
Qed.

Lemma function_sig_translated:
  forall f tf, transf_fundef f = OK tf -> funsig tf = funsig f.
Proof.
  intros. destruct f.
  - simpl in H. monadInv H. simpl. symmetry.
    eapply transf_function_preserves.
    assumption.
  - simpl in H. monadInv H. reflexivity.
Qed.

Theorem transf_initial_states:
  forall s1, initial_state prog s1 ->
  exists s2, initial_state tprog s2 /\ match_states s1 s2.
Proof.
  intros. inv H.
  exploit function_ptr_translated; eauto. intros (tf & FIND &  TRANSF).
  exists (Callstate nil tf nil m0).
  split.
  - econstructor; eauto.
    + intros; apply (Genv.init_mem_match TRANSL); assumption.
    + replace (prog_main tprog) with (prog_main prog). rewrite symbols_preserved. eauto.
      symmetry. eapply match_program_main. eauto.
    + destruct f.
      * monadInv TRANSF. rewrite <- H3. symmetry; eapply transf_function_preserves. assumption.
      * monadInv TRANSF. assumption.
  - constructor; eauto.
    + constructor.
    + apply transf_fundef_correct; auto.
Qed.

Theorem transf_final_states s1 s2 r:
  final_state s1 r -> match_states s1 s2 -> final_state s2 r.
Proof.
  unfold final_state. 
  intros H; inv H.
  intros H; inv H; simpl in * |- *; try congruence.
  inv H1.
  destruct st; simpl in * |- *; try congruence.
  inv STACKS. constructor.
Qed.


Let ge := Genv.globalenv (program_RTL prog).
Let tge := Genv.globalenv (program_RTL tprog).

Lemma senv_sym x y: Senv.equiv x y -> Senv.equiv y x.
Proof.
  unfold Senv.equiv. intuition congruence.
Qed.

Lemma senv_transitivity x y z: Senv.equiv x y -> Senv.equiv y z -> Senv.equiv x z.
Proof.
  unfold Senv.equiv. intuition congruence.
Qed.

Lemma senv_preserved_RTL:
  Senv.equiv ge tge.
Proof.
  eapply senv_transitivity. { eapply senv_sym; eapply RTLpath.senv_preserved. }
  eapply senv_transitivity. { eapply senv_preserved. }
  eapply RTLpath.senv_preserved.
Qed.

Lemma symbols_preserved_RTL s: Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof.
  unfold tge, ge. erewrite RTLpath.symbols_preserved; eauto.
  rewrite symbols_preserved.
  erewrite RTLpath.symbols_preserved; eauto.
Qed.

Lemma sval_eval_translated sp sv rs0 m0: 
  sval_eval (Build_sgenv pge ge) sp sv rs0 m0 = sval_eval (Build_sgenv tpge tge) sp sv rs0 m0.
Proof.
  Local Hint Resolve symbols_preserved_RTL.
  induction sv using sval_mut with (P0 := fun lsv => list_sval_eval (Build_sgenv pge ge) sp lsv rs0 m0 = list_sval_eval (Build_sgenv tpge tge) sp lsv rs0 m0)
                                   (P1 := fun sm => smem_eval (Build_sgenv pge ge) sp sm rs0 m0 = smem_eval (Build_sgenv tpge tge) sp sm rs0 m0); simpl; auto.
  + rewrite IHsv; clear IHsv. destruct (list_sval_eval _ _ _ _); auto.
    rewrite IHsv0; clear IHsv0. destruct (smem_eval _ _ _ _); auto.
    erewrite eval_operation_preserved; eauto.
  + rewrite IHsv0; clear IHsv0. destruct (list_sval_eval _ _ _ _); auto.
    erewrite <- eval_addressing_preserved; eauto.
    destruct (eval_addressing tge sp _ _); auto.
    rewrite IHsv; auto.
  + rewrite IHsv; clear IHsv. destruct (sval_eval _ _ _ _); auto.
    rewrite IHsv0; auto.
  + rewrite IHsv0; clear IHsv0. destruct (list_sval_eval _ _ _ _); auto.
    erewrite <- eval_addressing_preserved; eauto.
    destruct (eval_addressing tge sp _ _); auto.
    rewrite IHsv; clear IHsv. destruct (smem_eval _ _ _ _); auto.
    rewrite IHsv1; auto.
Qed.

Lemma list_sval_eval_translated sp lsv rs0 m0: 
  list_sval_eval (Build_sgenv pge ge) sp lsv rs0 m0 = list_sval_eval (Build_sgenv tpge tge) sp lsv rs0 m0.
Proof.
  induction lsv; simpl; auto.
  rewrite sval_eval_translated. destruct (sval_eval _ _ _ _); auto.
  rewrite IHlsv; auto.
Qed.

Lemma s_find_function_translated sp svos rs0 m0 fd:
  s_find_function (Build_sgenv pge ge) sp svos rs0 m0 = Some fd ->
  exists fd', s_find_function (Build_sgenv tpge tge) sp svos rs0 m0 = Some fd' 
              /\ transf_fundef fd = OK fd'.
Proof.
  unfold s_find_function. destruct svos; simpl.
  + rewrite sval_eval_translated. destruct (sval_eval _ _ _ _); try congruence.
    intros; exploit functions_translated; eauto.
    intros (fd' & cunit & X). eexists. intuition eauto.
  + rewrite symbols_preserved. destruct (Genv.find_symbol _ _); try congruence.
    intros; apply function_ptr_translated; auto.
Qed.

Definition istate_simu (srce: PTree.t node) ist1 ist2 :=
  ist1.(continue) = ist2.(continue) /\
  srce!(ist2.(RTLpath.the_pc)) = Some ist1.(RTLpath.the_pc) /\
  (forall r, (ist1.(the_rs)#r) = ist2.(the_rs)#r) /\ 
  ist1.(the_mem) = ist2.(the_mem).

Lemma sem_istate_simu dupmap sp f f' st st' rs m is:
  match_function dupmap f f' ->
  sem_istate (Build_sgenv pge ge) sp st rs m is ->
  s_istate_simu dupmap st st' ->
  exists is',
    sem_istate (Build_sgenv tpge tge) sp st' rs m is' /\
    istate_simu dupmap is is'.
Admitted.

Lemma sem_sfval_simu dupmap f f' stk stk' sp st st' rs0 m0 sv sv' rs m t s:
  match_function dupmap f f' ->
  list_forall2 match_stackframes stk stk' ->
  s_istate_simu dupmap st st' ->
  sfval_simu dupmap st.(the_pc) st'.(the_pc) sv sv' ->
  sfval_sem (Build_sgenv pge ge) sp st stk f rs0 m0 sv rs m t s ->
  exists s', sfval_sem (Build_sgenv tpge tge) sp st' stk' f' rs0 m0 sv' rs m t s' /\ match_states s s'.
Proof.
  Local Hint Resolve transf_fundef_correct.
  intros FUN STK SIS SFV. destruct SFV.
  - (* Snone *) intros SEM; inv SEM; simpl.
    eexists; split; econstructor; eauto.
  - (* Scall *) intros SEM; inv SEM; simpl.
    exploit s_find_function_translated; eauto.
    intros (fd' & FIND & TRANSF).
    erewrite <- function_sig_translated; eauto.
    eexists; split; econstructor; eauto.
    + erewrite <- list_sval_eval_translated; auto.
    + simpl. repeat (econstructor; eauto).
  - (* Sreturn *) intros SEM; inv SEM; simpl.
    eexists; split; econstructor; eauto.
    + erewrite <- preserv_fnstacksize; eauto.
    + destruct os; auto.
      erewrite <- sval_eval_translated; eauto.
Qed.

(* The main theorem on simulation of symbolic states ! *)
Theorem sem_symb_state_simu dupmap f f' stk stk' sp st st' rs m t s:
  match_function dupmap f f' ->
  list_forall2 match_stackframes stk stk' ->
  sem_state (Build_sgenv pge ge) sp st stk f rs m t s ->
  s_state_simu dupmap st st' ->
  exists s', sem_state (Build_sgenv tpge tge) sp st' stk' f' rs m t s' /\ match_states s s'.
Proof.
  intros FUNC STACKS SEM (SIMU1 & SIMU2). destruct SEM as [is CONT SEM|is t s' CONT SEM1 SEM2]; simpl.
  - (* sem_early *)
    exploit sem_istate_simu; eauto.
    intros (is' & SEM' & (CONT' & PC' & RS' & M')).
    exists (State stk' f' sp (RTLpath.the_pc is') (the_rs is') (the_mem is')).
    split.
    + eapply sem_early; auto. congruence.
    + rewrite M'. econstructor; eauto.
  - (* sem_normal *)
    exploit sem_istate_simu; eauto.
    intros (is' & SEM' & (CONT' & PC' & RS' & M')).
    exploit sem_sfval_simu; eauto.
    clear SEM2; intros (s0 & SEM2 & MATCH0).
    exploit sfval_sem_equiv; eauto.
    clear SEM2; rewrite M'; rewrite CONT' in CONT; intros (s1 & EQ & SEM2).
    exists s1; split.
    + eapply sem_normal; eauto.
    + eapply match_states_equiv; eauto.
Qed.

Lemma exec_path_simulation dupmap path stk stk' f f' sp rs m pc pc' t s:
  (fn_path f)!pc = Some path ->
  path_step ge pge path stk f sp rs m pc t s ->
  list_forall2 match_stackframes stk stk' ->
  dupmap ! pc' = Some pc ->
  match_function dupmap f f' ->
  exists path' s', (fn_path f')!pc' = Some path' /\ path_step tge tpge path' stk' f' sp rs m pc' t s' /\ match_states s s'.
Proof.
  intros PATH STEP STACKS PC FUNCT. 
  exploit dupmap_correct; eauto. { unfold path_entry; try congruence. }
  unfold symb_step_simu; intros (PATH' & SIMU). 
  exploit initialize_path; eauto.
  clear PATH'; intros (path' & PATH').
  exists path'.
  exploit (symb_step_correct f pc pge ge sp path stk rs m t s); eauto.
  intros (st & SYMB & SEM); clear STEP.
  exploit SIMU; eauto.
  intros (st' & SYMB' & SIMU'); clear SIMU SYMB.
  exploit sem_symb_state_simu; eauto.
  intros (s0 & SEM0 & MATCH). 
  exploit symb_step_exact; eauto.
  intros (s' & STEP' & EQ).
  exists s'; intuition.
  eapply match_states_equiv; eauto.
Qed.

Lemma step_simulation:
  forall s1 t s1', step ge pge s1 t s1' ->
  forall s2 (MS: match_states s1 s2),
  exists s2',
     step tge tpge s2 t s2'
  /\ match_states s1' s2'.
Proof.
  Local Hint Resolve transf_fundef_correct.
  induction 1; intros; inv MS.
(* exec_path *)
  - intros.
    exploit exec_path_simulation; eauto.
    intros (path' & s' & STEP'). clear H0. intuition.
    exploit path_step_equiv; eauto.
    intros (s2 & STEP & EQ).
    exists s2; split.
    + eapply exec_path; eauto.
    + eapply match_states_equiv; eauto.
(* exec_function_internal *)
  - inversion TRANSF as [f0 xf MATCHF|]; subst. eexists. split.
    + eapply exec_function_internal. erewrite <- preserv_fnstacksize; eauto.
    + erewrite preserv_fnparams; eauto.
      econstructor; eauto. apply preserv_entrypoint. assumption.
(* exec_function_external *)
  - inversion TRANSF as [|]; subst. eexists. split.
    + econstructor. eapply external_call_symbols_preserved; eauto. apply senv_preserved_RTL.
    + constructor. assumption.
(* exec_return *)
  - inv STACKS. destruct b1 as [res' f' sp' pc' rs']. eexists. split.
    + constructor.
    + inv H1. econstructor; eauto.
      intros r. destruct (Pos.eq_dec res' r).
      * subst. rewrite ! Registers.Regmap.gss; auto.
      * rewrite ! Registers.Regmap.gso; auto.
Qed.

Theorem transf_program_correct:
  forward_simulation (semantics prog) (semantics tprog).
Proof.
  eapply forward_simulation_step with match_states.
  - eapply senv_preserved.
  - eapply transf_initial_states.
  - intros; eapply transf_final_states; eauto.
  - eapply step_simulation.
Qed.

End PRESERVATION.
