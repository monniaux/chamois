(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Cyril Six          Kalray                         *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright Kalray. Copyright VERIMAG. All rights reserved.  *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Correctness proof for code duplication *)
Require Import AST Linking Errors Globalenvs Smallstep.
Require Import Coqlib Maps Events Values.
Require Import Op RTL Duplicate OptionMonad.

Module DuplicateProof (D: DuplicateOracle).
Include Duplicate D.

Local Open Scope positive_scope.

(** * Inductive form of verify_is_copy *)

Inductive is_copy (c tc: code) (dupmap: PTree.t node): node -> node -> Prop :=
  | is_copy_step: forall n n' revn
      (COPY : dupmap ! n' = Some revn)
      (EQ : n = revn),
      is_copy c tc dupmap n n'
  | is_copy_skip: forall n n' i s revn
      (NONE : dupmap ! n' = None)
      (FNC1 : c ! n = Some i)
      (FNC2 : tc ! n' = Some (Inop s))
      (COPY : dupmap ! s = Some revn)
      (EQ : n = revn),
      is_copy c tc dupmap n n'.

(** * Definition of [match_states] (independently of the translation) 
Two cases, as in verify_is_copy:
 * Either we have a direct matching
 * Or a node is skipped (must be an Inop) and we hence have a plus-two simulation
  *)

Inductive match_inst (c tc: code) (dupmap: PTree.t node): node -> instruction -> instruction -> Prop :=
  | match_inst_skip: forall n n' i pn
      (NONE : dupmap!pn = None)
      (COPY : dupmap!n' = Some n)
      (SUCC : c!n = Some i)
      (SN : tc!pn = Some (Inop n')),
      match_inst c tc dupmap pn i (Inop n')
  | match_inst_nop: forall n n' pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Inop n) (Inop n')
  | match_inst_op: forall n n' op lr r pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Iop op lr r n) (Iop op lr r n')
  | match_inst_load: forall n n' tm m a lr r pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Iload tm m a lr r n) (Iload tm m a lr r n')
  | match_inst_store: forall n n' m a lr r pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Istore m a lr r n) (Istore m a lr r n')
  | match_inst_call: forall n n' si ri lr r pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Icall si ri lr r n) (Icall si ri lr r n')
  | match_inst_tailcall: forall si ri lr pn,
      match_inst c tc dupmap pn (Itailcall si ri lr) (Itailcall si ri lr)
  | match_inst_builtin: forall n n' ef la br pn
      (COPY : is_copy c tc dupmap n n'),
      match_inst c tc dupmap pn (Ibuiltin ef la br n) (Ibuiltin ef la br n')
  | match_inst_cond: forall ifso ifso' ifnot ifnot' cond lr i i' pn
      (COPY : is_copy c tc dupmap ifso ifso')
      (COPY : is_copy c tc dupmap ifnot ifnot'),
      match_inst c tc dupmap pn (Icond cond lr ifso ifnot i) (Icond cond lr ifso' ifnot' i')
  | match_inst_revcond: forall ifso ifso' ifnot ifnot' cond lr i i' pn
      (COPY : is_copy c tc dupmap ifso ifso')
      (COPY : is_copy c tc dupmap ifnot ifnot'),
      match_inst c tc dupmap pn (Icond cond lr ifso ifnot i) (Icond (negate_condition cond) lr ifnot' ifso' i')
  | match_inst_jumptable: forall ln ln' r pn,
      list_forall2 (fun n n' => is_copy c tc dupmap n n') ln ln' ->
      match_inst c tc dupmap pn (Ijumptable r ln) (Ijumptable r ln')
  | match_inst_return: forall or pn,
      match_inst c tc dupmap pn (Ireturn or) (Ireturn or).

Record match_function dupmap f f': Prop := {
  dupmap_correct: forall n n', dupmap!n' = Some n ->
    (forall i, (fn_code f)!n = Some i -> exists i', (fn_code f')!n' = Some i' /\ match_inst (fn_code f) (fn_code f') dupmap n' i i');
  dupmap_entrypoint: is_copy (fn_code f) (fn_code f') dupmap (fn_entrypoint f) (fn_entrypoint f');
  preserv_fnsig: fn_sig f = fn_sig f';
  preserv_fnparams: fn_params f = fn_params f';
  preserv_fnstacksize: fn_stacksize f = fn_stacksize f'
}.

Inductive match_fundef: RTL.fundef -> RTL.fundef -> Prop :=
  | match_Internal dupmap f f': match_function dupmap f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Inductive match_stackframes: stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      dupmap res f sp pc rs f' pc'
      (TRANSF: match_function dupmap f f')
      (DUPLIC: is_copy (fn_code f) (fn_code f') dupmap pc pc'):
      match_stackframes (Stackframe res f sp pc rs) (Stackframe res f' sp pc' rs).

Inductive match_states: state -> state -> Prop :=
  | match_states_intro 
      dupmap st f sp pc rs m st' f' pc'
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_function dupmap f f')
      (DUPLIC: is_copy (fn_code f) (fn_code f') dupmap pc pc'):
      match_states (State st f sp pc rs m) (State st' f' sp pc' rs m)
  | match_states_call:
    forall st st' f f' args m
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_fundef f f'),
      match_states (Callstate st f args m) (Callstate st' f' args m)
  | match_states_return:
    forall st st' v m
      (STACKS: list_forall2 match_stackframes st st'),
      match_states (Returnstate st v m) (Returnstate st' v m).

(** * Auxiliary properties *)

Theorem transf_function_preserves:
  forall f f',
  transf_function f = OK f' ->
     fn_sig f = fn_sig f' /\ fn_params f = fn_params f' /\ fn_stacksize f = fn_stacksize f'.
Proof.
  intros. unfold transf_function in H. destruct (duplicate_aux _) as (tcte & mp). destruct tcte as (tc & te). monadInv H.
  repeat (split; try reflexivity).
Qed.

Lemma verify_mapping_mn_rec_step:
  forall dupmap lb b f f',
  In b lb ->
  verify_mapping_mn_rec dupmap f f' lb = OK tt ->
  verify_mapping_mn dupmap f f' b = OK tt.
Proof.
  induction lb; intros.
  - monadInv H0. inversion H.
  - inversion H.
    + subst. monadInv H0. destruct x. assumption.
    + monadInv H0. destruct x. eapply IHlb; assumption.
Qed.

Lemma verify_is_copy_correct:
  forall c tc dupmap n n',
  verify_is_copy c tc dupmap n n' = OK tt ->
  is_copy c tc dupmap n n'.
Proof.
  intros. unfold verify_is_copy in H.
  destruct (dupmap ! n') eqn:DM in H; simpl in H.
  - destruct (n ?= p) eqn:EQP; inv H.
    apply Pos.compare_eq in EQP.
    econstructor; eauto.
  - destruct (c! n) eqn:FNC1; inv H.
    destruct (tc ! n') eqn:FNC2; inv H1.
    destruct i0; inv H0.
    destruct (dupmap ! n0) eqn:DM'; inv H1.
    destruct (n ?= p) eqn:EQP; inv H0.
    apply Pos.compare_eq in EQP.
    eapply is_copy_skip; eauto.
Qed.

Lemma verify_is_copy_list_correct:
  forall c tc dupmap ln ln',
  verify_is_copy_list c tc dupmap ln ln' = OK tt ->
  list_forall2 (fun n n' => is_copy c tc dupmap n n') ln ln'.
Proof.
  induction ln.
  - intros. destruct ln'; monadInv H. constructor.
  - intros. destruct ln'; monadInv H. destruct x. apply verify_is_copy_correct in EQ.
    eapply IHln in EQ0; eauto. constructor; assumption.
Qed.

Local Hint Constructors match_inst is_copy: core.
Local Hint Resolve verify_is_copy_correct verify_is_copy_list_correct: core.

Lemma verify_match_inst_correct:
  forall c tc dupmap n n' i i',
  c ! n = Some i ->
  tc ! n' = Some i' ->
  verify_match_inst c tc dupmap i i' = OK tt ->
  match_inst c tc dupmap n' i i'.
Proof.
  intros c tc dupmap n n' i i' FNC1 FNC2 VER. unfold verify_match_inst in VER.
  destruct i; try (inversion VER; fail).
(* Inop *)
  - destruct i'; try (inversion VER; fail).
    eauto.
(* Iop *)
  - destruct i'; try (inversion VER; fail). monadInv VER. destruct x.
    destruct (eq_operation _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate.
    destruct (Pos.eq_dec _ _); try discriminate. clear EQ0. subst.
    eauto.
(* Iload *)
  - destruct i'; try (inversion VER; fail). monadInv VER. destruct x.
    destruct (trapping_mode_eq _ _); try discriminate.
    destruct (chunk_eq _ _); try discriminate.
    destruct (eq_addressing _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate.
    destruct (Pos.eq_dec _ _); try discriminate. clear EQ0. subst.
    eauto.
(* Istore *)
  - destruct i'; try (inversion VER; fail). monadInv VER. destruct x.
    destruct (chunk_eq _ _); try discriminate.
    destruct (eq_addressing _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate.
    destruct (Pos.eq_dec _ _); try discriminate. clear EQ0. subst.
    eauto.
(* Icall *)
  - destruct i'; try (inversion VER; fail). monadInv VER. destruct x.
    destruct (signature_eq _ _); try discriminate.
    destruct (product_eq _ _ _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate.
    destruct (Pos.eq_dec _ _); try discriminate. subst.
    eauto.
(* Itailcall *)
  - destruct i'; try (inversion VER; fail).
    destruct (signature_eq _ _); try discriminate.
    destruct (product_eq _ _ _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate. subst. clear VER.
    eauto.
(* Ibuiltin *)
  - destruct i'; try (inversion VER; fail). monadInv VER. destruct x.
    destruct (external_function_eq _ _); try discriminate.
    destruct (list_eq_dec _ _ _); try discriminate.
    destruct (builtin_res_eq_pos _ _); try discriminate. subst.
    eauto.
(* Icond *)
  - destruct i'; try (inversion VER; fail).
    destruct (list_eq_dec _ _ _); try discriminate. subst;
    destruct (eq_condition _ _); try discriminate; subst.
    + monadInv VER. destruct x. eauto.
    + destruct (eq_condition _ _); try discriminate; subst.
      monadInv VER. destruct x. eauto.
(* Ijumptable *)
  - destruct i'; try (inversion VER; fail). monadInv VER.
    destruct x. destruct (Pos.eq_dec _ _); try discriminate. subst.
    eauto.
(* Ireturn *)
  - destruct i'; try (inversion VER; fail).
    destruct (option_eq _ _ _); try discriminate. subst. clear VER.
    eauto.
Qed.

Lemma verify_mapping_mn_correct mp n n' i f f' tc:
  is_copy (fn_code f) (fn_code f') mp n n' ->
  (fn_code f) ! n = Some i ->
  (fn_code f') = tc ->
  verify_mapping_mn mp f f' (n', n) = OK tt ->
  exists i',
     tc ! n' = Some i'
  /\ match_inst (fn_code f) tc mp n' i i'.
Proof.
  unfold verify_mapping_mn; intros H H0 H1 H2. rewrite H0 in H2. rewrite H1 in *. clear H1.
  destruct (tc ! n') eqn:TCN; [| inversion H2].
  exists i0. split; auto.
  eapply verify_match_inst_correct; eauto.
Qed.

Lemma verify_mapping_mn_rec_correct:
  forall mp n n' i f f' tc,
  is_copy (fn_code f) (fn_code f') mp n n' ->
  (fn_code f) ! n = Some i ->
  (fn_code f') = tc ->
  verify_mapping_mn_rec mp f f' (PTree.elements mp) = OK tt ->
  exists i',
     tc ! n' = Some i'
  /\ match_inst (fn_code f) tc mp n' i i'.
Proof.
  intros. inv H.
  - exploit PTree.elements_correct. eapply COPY. intros HIN.
    eapply verify_mapping_mn_rec_step in H2; eauto.
    eapply verify_mapping_mn_correct; eauto.
  - rewrite H0 in FNC1. inv FNC1.
    exists (Inop s); split; auto.
    econstructor; eauto.
Qed.

Theorem transf_function_correct f f':
    transf_function f = OK f' -> exists dupmap, match_function dupmap f f'.
Proof.
  unfold transf_function.
  intros TRANSF.
  destruct (duplicate_aux _) as (tcte & mp). destruct tcte as (tc & te).
  monadInv TRANSF.
  unfold verify_mapping in EQ. monadInv EQ.
  exists mp; constructor 1; simpl; auto.
  - (* correct *) 
    intros.
    unfold verify_mapping_match_nodes in EQ1. simpl in EQ1. destruct x.
    eapply verify_mapping_mn_rec_correct; eauto;
    simpl; eauto.
  - (* entrypoint *)
    unfold verify_mapping_entrypoint in EQ0. simpl in EQ0.
    destruct x0; eauto.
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

(** * Preservation proof *)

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

Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

Lemma symbols_preserved s: Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof.
  rewrite <- (Genv.find_symbol_match TRANSL). reflexivity.
Qed.

(* UNUSED LEMMA ?
Lemma senv_transitivity x y z: Senv.equiv x y -> Senv.equiv y z -> Senv.equiv x z.
Proof.
  unfold Senv.equiv. intuition congruence.
Qed.
*)

Lemma senv_preserved:
  Senv.equiv ge tge.
Proof.
  eapply (Genv.senv_match TRANSL).
Qed.

Lemma functions_translated:
  forall (v: val) (f: fundef),
  Genv.find_funct ge v = Some f ->
  exists tf cunit, transf_fundef f = OK tf /\ Genv.find_funct tge v = Some tf /\ linkorder cunit prog.
Proof.
  intros. exploit (Genv.find_funct_match TRANSL); eauto.
  intros (cu & tf & A & B & C).
  repeat eexists; intuition eauto.
  + unfold incl; auto.
  + eapply linkorder_refl.
Qed.

Lemma function_ptr_translated:
  forall v f,
  Genv.find_funct_ptr ge v = Some f ->
  exists tf,
  Genv.find_funct_ptr tge v = Some tf /\ transf_fundef f = OK tf.
Proof.
  intros.
  exploit (Genv.find_funct_ptr_transf_partial TRANSL); eauto.
Qed.

Lemma function_sig_translated:
  forall f tf, transf_fundef f = OK tf -> funsig tf = funsig f.
Proof.
  intros. destruct f.
  - simpl in H. monadInv H. simpl. symmetry. apply transf_function_preserves. assumption.
  - simpl in H. monadInv H. reflexivity.
Qed.

Lemma list_nth_z_dupmap:
  forall c tc dupmap ln ln' (pc pc': node) val,
  list_nth_z ln val = Some pc ->
  list_forall2
     (fun n n' : positive => is_copy c tc dupmap n n') ln ln' ->
  exists pc',
     list_nth_z ln' val = Some pc'
  /\ is_copy c tc dupmap pc pc'.
Proof.
  induction ln; intros until val; intros LNZ LFA.
  - inv LNZ.
  - inv LNZ. destruct (zeq val 0) eqn:ZEQ.
    + inv H0. destruct ln'; inv LFA.
      simpl. exists p. split; auto.
    + inv LFA. simpl. rewrite ZEQ. exploit IHln. 2: eapply H0. all: eauto.
Qed.

Theorem transf_initial_states:
  forall s1, initial_state prog s1 ->
  exists s2, initial_state tprog s2 /\ match_states s1 s2.
Proof.
  intros. inv H.
  exploit function_ptr_translated; eauto. intros (tf & FIND & TRANSF).
  eexists. split.
  - econstructor; eauto.
    + eapply (Genv.init_mem_transf_partial TRANSL); eauto.
    + replace (prog_main tprog) with (prog_main prog). rewrite symbols_preserved. eauto.
      symmetry. eapply match_program_main. eauto.
    + destruct f.
      * monadInv TRANSF. rewrite <- H3. symmetry; eapply transf_function_preserves. assumption.
      * monadInv TRANSF. assumption.
  - constructor; eauto.
    + constructor. 
    + apply transf_fundef_correct; auto.
Qed.

Theorem transf_final_states:
  forall s1 s2 r,
  match_states s1 s2 -> final_state s1 r -> final_state s2 r.
Proof.
  intros. inv H0. inv H. inv STACKS. constructor.
Qed.

Local Hint Constructors match_states: core.

Ltac discriminate_dm := unfold node in *; try congruence.

Theorem plus_simulation:
  forall s1 t s1', step ge s1 t s1' ->
  forall s2 (MS: match_states s1 s2),
  exists s2',
     plus step tge s2 t s2'
  /\ match_states s1' s2'.
Proof.
  Local Hint Resolve transf_fundef_correct: core.
  pose symbols_preserved as SYMPRES.
  induction 1; intros; inv MS.
(* Inop *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Inop; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Inop; eauto.
      eauto.
(* Iop *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Iop; eauto.
      erewrite eval_operation_preserved; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Iop; eauto.
      erewrite eval_operation_preserved; eauto.
      eauto.
(* Iload *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Iload; eauto.
      erewrite eval_addressing_preserved; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Iload; eauto.
      erewrite eval_addressing_preserved; eauto.
      eauto.
(* Iload notrap1 *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Iload_notrap1; eauto.
      erewrite eval_addressing_preserved; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Iload_notrap1; eauto.
      erewrite eval_addressing_preserved; eauto.
      eauto.
(* Iload notrap2 *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Iload_notrap2; eauto.
      erewrite eval_addressing_preserved; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Iload_notrap2; eauto.
      erewrite eval_addressing_preserved; eauto.
      eauto.
(* Istore *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Istore; eauto.
      erewrite eval_addressing_preserved; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Istore; eauto.
      erewrite eval_addressing_preserved; eauto.
      eauto.
(* Icall *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; destruct ros.
    1,3: simpl in H0; apply functions_translated in H0;
         destruct H0 as (tf & cunit & TFUN & GFIND & LO).
    3,4: simpl in H0; destruct (Genv.find_symbol _ _) eqn:GFS; try discriminate;
        apply function_ptr_translated in H0; destruct H0 as (tf & GFF & TF).
    all: eexists; split; eauto.
    2,4,6,8: repeat (econstructor; eauto).
    + apply plus_one. eapply exec_Icall. eassumption. simpl. eassumption.
      apply function_sig_translated. assumption.
    + eapply plus_two. eapply exec_Inop; eauto. eapply exec_Icall. eassumption. simpl. eassumption.
      apply function_sig_translated. assumption. eauto.
    + apply plus_one. eapply exec_Icall. eassumption. simpl. rewrite symbols_preserved. rewrite GFS.
      eassumption. apply function_sig_translated. assumption.
    + eapply plus_two. eapply exec_Inop; eauto. eapply exec_Icall. eassumption. simpl.
      rewrite symbols_preserved. rewrite GFS.
      eassumption. apply function_sig_translated. assumption. eauto.
(* Itailcall *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; destruct ros.
    1,3: simpl in H0; apply functions_translated in H0;
         destruct H0 as (tf & cunit & TFUN & GFIND & LO).
    3,4: simpl in H0; destruct (Genv.find_symbol _ _) eqn:GFS; try discriminate;
        apply function_ptr_translated in H0; destruct H0 as (tf & GFF & TF).
    all: eexists; split; eauto.
    + apply plus_one. eapply exec_Itailcall. eassumption. simpl. eassumption.
      apply function_sig_translated. assumption.
      erewrite <- preserv_fnstacksize; eauto.
    + eapply plus_two. eapply exec_Inop; eauto. eapply exec_Itailcall. eassumption. simpl. eassumption.
      apply function_sig_translated. assumption.
      erewrite <- preserv_fnstacksize; eauto. eauto.
    + apply plus_one. eapply exec_Itailcall. eassumption. simpl. rewrite symbols_preserved. rewrite GFS.
      eassumption. apply function_sig_translated. assumption.
      erewrite <- preserv_fnstacksize; eauto.
    + eapply plus_two. eapply exec_Inop; eauto. eapply exec_Itailcall. eassumption. simpl.
      rewrite symbols_preserved. rewrite GFS.
      eassumption. apply function_sig_translated. assumption.
      erewrite <- preserv_fnstacksize; eauto. eauto.
(* Ibuiltin *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Ibuiltin; eauto.
      eapply eval_builtin_args_preserved; eauto.
      eapply external_call_symbols_preserved; eauto. eapply senv_preserved.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Ibuiltin; eauto.
      eapply eval_builtin_args_preserved; eauto.
      eapply external_call_symbols_preserved; eauto. eapply senv_preserved.
      eauto.
(* Icond *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    1,3: apply plus_one; eapply exec_Icond; eauto;
         try (rewrite eval_negate_condition; rewrite H0; simpl; eauto).
    3,5: eapply plus_two; [ eapply exec_Inop; eauto | eapply exec_Icond; eauto | eauto ];
         try (rewrite eval_negate_condition; rewrite H0; simpl; eauto).
    all: econstructor; eauto; try (destruct b; assumption).
(* Ijumptable *)
  - 
    inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm.
    all: exploit list_nth_z_dupmap; eauto; intros (pc'1 & LNZ & LCPY);
         eexists; split; eauto.
    + apply plus_one. eapply exec_Ijumptable; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Ijumptable; eauto.
      eauto.
(* Ireturn *)
  - inv DUPLIC;
    eapply dupmap_correct in H as IMI; eauto;
    destruct IMI as (i' & FNC & MI); inv MI;
    discriminate_dm; eexists; split; eauto.
    + apply plus_one. eapply exec_Ireturn; eauto.
      erewrite <- preserv_fnstacksize; eauto.
    + eapply plus_two.
      eapply exec_Inop; eauto.
      eapply exec_Ireturn; eauto.
      erewrite <- preserv_fnstacksize; eauto.
      eauto.
(* exec_function_internal *)
  - inversion TRANSF as [dupmap f0 f0' MATCHF|]; subst. eexists. split.
    + apply plus_one. eapply exec_function_internal. erewrite <- preserv_fnstacksize; eauto.
    + erewrite preserv_fnparams; eauto.
      econstructor; eauto. apply dupmap_entrypoint. assumption.
(* exec_function_external *)
  - inversion TRANSF as [|]; subst. eexists. split.
    + apply plus_one. econstructor. eapply external_call_symbols_preserved; eauto. apply senv_preserved.
    + constructor. assumption.
(* exec_return *)
  - inv STACKS. destruct b1 as [res' f' sp' pc' rs']. eexists. split.
    + apply plus_one. constructor.
    + inv H1. econstructor; eauto.
Qed.

Theorem transf_program_correct:
  forward_simulation (semantics prog) (semantics tprog).
Proof.
  eapply forward_simulation_plus with match_states.
  - eapply senv_preserved.
  - eapply transf_initial_states.
  - eapply transf_final_states.
  - eapply plus_simulation.
Qed.

End PRESERVATION.

End DuplicateProof.
