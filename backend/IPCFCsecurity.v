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
Require Import CounterMeasures IPCFC IPCFCproof.
Require Import RTLtyping RTLpast RTLfault.

Lemma harden_name_ok : forall id,
    qualident_eq_prefix id ipcfc_pre = true ->
    exists id', harden_name id' = Errors.OK id.
Proof.
  intros * EQPREF.
  unfold qualident_eq_prefix, ident_eq in *.
  destruct id as ([|? []]&BOUNDED); simpl in *; try congruence.
  destruct (peq _ _); inv EQPREF. apply negb_true_iff in H0.
  assert (QualIdent.bounded_length (i0::l)) as BOUNDED'.
  { unfold QualIdent.bounded_length in *. simpl in *.
    rewrite Nat.leb_le in *. lia. }
  exists (exist _ (i0 :: l) BOUNDED').
  unfold harden_name; simpl.
  destruct (prefix_qualident_ok (exist _ (i0::l) BOUNDED') ipcfc_pre) as (((?&?)&?&?)&EQ); simpl in *; subst.
  - unfold QualIdent.bounded_length, QualIdent.depth in *. simpl in *.
    clear - BOUNDED. rewrite Nat.leb_le in BOUNDED. lia.
  - unfold qualident_eq_prefix'. simpl. now setoid_rewrite H0.
  - rewrite EQ; simpl.
    repeat f_equal. apply QualIdent.bounded_length_proofs_unicity.
Qed.

Section IPCFC.

Variable prog: program.
Variable tprog: program.
Hypothesis TRANSL: IPCFC.match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

(** [id] is either the name of an initialization or protected function *)
Definition protected_id id :=
  (~qualident_prefixed id ipcfc_pre /\ (protected prog)!.id <> None)
  \/ (exists id', harden_name id' = Errors.OK id /\ (protected prog)!.id' <> None).

Ltac simpl_equalities :=
  repeat
    match goal with
    | H1: ?x = Some _, H2: ?x = Some _ |- _ =>
        rewrite H1 in H2; inv H2
    | H1: ?x = Errors.OK _, H2: ?x = Errors.OK _ |- _ =>
        rewrite H1 in H2; inv H2
    end.

(** Static specification *)

Hint Unfold prot_prologue transf_call transf_return : rtlcm.

Lemma transf_code_call_inv id f f' env : forall pc sig qi rs r pc1,
    wt_function f env ->
    (transf_function_init_prot id f = Errors.OK f' \/ transf_function_prot (protected prog) id f = Errors.OK f') ->
    (fn_code f')!pc = Some (Icall sig (inr qi) rs r pc1) ->
    ((protected prog)!.qi = None -> exists qi', harden_name qi' = Errors.OK qi) ->
    (exists pcf abort sig' qi' rs' e s' k,
        spec_seq_inv (fun pc => pc <> fn_entrypoint f') abort (fn_code f')
          pc (Icall sig (inr qi) rs r pc1)
          pcf (@transf_call' (gsr f) (gsrv f) (tmp1 f) e sig' qi' rs' r s') k
        /\ (forall pcf k cs' pc, concretized pcf s' k cs' -> ~in_cseq abort pc (Icall sig (inr qi) rs r pc1) cs')
        /\ (fn_code f')!abort = Some (Ibuiltin EF_cm_catch [] BR_none abort)).
Proof.
  intros * WT [TR|TR] FIND PROTHARD.
  - (* init prot *)
    unfold transf_function_init_prot, transf_init_prot in *.
    destruct (harden_name id); simpl in *; inv TR.
    remember (transf_replace_function _ _) as code'; simpl. symmetry in Heqcode'.
    eapply transf_replace_function_inv in Heqcode' as (?&ABORT&SPEC); eauto.
    2:{ repeat constructor. }
    destruct SPEC as [SPEC|EQ]; [|inv EQ].
    inv_transf_function; subst.
    repeat (esplit; eauto).
    + repeat econstructor.
    + simpl. repeat (econstructor; eauto).
    + simpl. repeat esplit; eauto.
      instantiate (1:=xH). instantiate (1:=fun _ => Ireturn _). simpl; eauto.
    + intros * CONC. inv_transf_function.
  - (* prot *)
    unfold transf_function_prot in TR.
    destruct (harden_name id); simpl in *; [|inv TR].
    destruct transf_partial_function as [(?&?)|] eqn:TR'; inv TR. simpl in *.
    eapply transf_partial_function_inv in TR'; eauto.
    3-12:(intros * EQ; autounfold with rtlcm in *; cases; repeat pMonadInv;
          repeat constructor).
    2:{ repeat constructor. }
    2:{ intros ??? EQ0; inv EQ0. }
    inv_transf_function; try congruence.
    cases_eq.
    + pMonadInv; inv_transf_function.
    + apply Errors.bind_inversion in H1 as (?&MON&OK); inv OK.
      assert (sig = transf_sig x0 /\ x3 = r) as (?&?); subst.
      { inv_transf_function. }
      repeat (esplit; eauto).
      intros * CONC. clear - CONC. inv_transf_function.
    + inv_transf_function. exfalso.
      specialize (PROTHARD EQ0) as (?&HARD').
      eapply harden_name_not_twice; eauto.
Qed.

Lemma find_funct_translated_inv:
  forall v tf,
    (forall id, In (id, Gfun (Internal tf)) (prog_defs tprog) -> protected_id id) ->
    Genv.find_funct tge v = Some (Internal tf) ->
    exists id' v' f,
      Genv.find_funct ge v' = Some (Internal f)
      /\ (transf_function_init_prot id' f = Errors.OK tf
         \/ transf_function_prot (protected prog) id' f = Errors.OK tf).
Proof.
  intros * PROT FUNC'. inversion TRANSL.
  unfold Genv.find_funct, Genv.find_funct_ptr in *.
  cases_eq; subst; inv FUNC'.
  eapply Genv.find_def_inversion in EQ1 as (id&INDEF).
  assert ((prog_defmap tprog)!.id = Some (Gfun (Internal tf))) as DEFMAP.
  { subst ge. eapply prog_defmap_norepet; eauto. }
  destruct (qualident_eq_prefix id ipcfc_pre) eqn:EQPREF.
  - (* is the protected function *)
    edestruct (harden_name_ok id) as (id'&HARD); eauto.
    specialize (match_prog_def id') as DM.
    inv DM; try congruence; simpl_equalities.
    + eapply match_prog_inv in DEFMAP as (?&?); eauto. congruence.
    + exfalso. eapply harden_name_not_twice; eauto.
    + eapply match_prog_inv in DEFMAP as (?&?); eauto. congruence.
    + exfalso. eapply match_prog_inv in DEFMAP as (?&?); eauto.
      eapply PROT in INDEF as [(NPREF&?)|(?&HARD'&?)].
      * eapply NPREF, qualident_eq_prefixed; eauto.
      * eapply harden_name_inj in HARD; eauto; subst. contradiction.
    + apply Genv.find_def_symbol in H1 as (?&SYMB'&FUNC').
      unfold ge. repeat (esplit; eauto).
      instantiate (1:=Vptr x Ptrofs.zero); simpl. rewrite EQ0. now setoid_rewrite FUNC'.
  - (* is the init prot function *)
    assert (~qualident_prefixed id ipcfc_pre) as NPREF.
    { rewrite <-qualident_eq_prefixed. congruence. }
    specialize (match_prog_def id) as DM.
    inv DM; try congruence; simpl_equalities.
    + exfalso. eapply harden_name_qualident_prefix in H0; eauto.
    + exfalso.
      eapply PROT in INDEF as [(?&?)|(?&HARD'&?)].
      * contradiction.
      * eapply harden_name_qualident_prefix in HARD'; eauto.
    + apply Genv.find_def_symbol in H1 as (?&SYMB'&FUNC').
      unfold ge. repeat esplit; eauto.
      instantiate (1:=Vptr x Ptrofs.zero); simpl. rewrite EQ0. now setoid_rewrite FUNC'.
Qed.

Lemma function_ptr_translated_inv:
  forall id b tf,
    protected_id id ->
    Genv.find_symbol tge id = Some b ->
    Genv.find_funct_ptr tge b = Some (Internal tf) ->
    exists id' b' f,
      Genv.find_symbol ge id' = Some b'
      /\ Genv.find_funct_ptr ge b' = Some (Internal f)
      /\ ((id' = id /\ transf_function_init_prot id' f = Errors.OK tf)
         \/ (harden_name id' = Errors.OK id /\ transf_function_prot (protected prog) id' f = Errors.OK tf)).
Proof.
  intros * PROT SYMB FUNC'. inversion TRANSL.
  unfold Genv.find_funct_ptr in *.
  destruct (Genv.find_def _ _) as [[|]|] eqn:FUNC; inv FUNC'.
  assert ((prog_defmap tprog)!.id = Some (Gfun (Internal tf))) as DEFMAP.
  { subst ge. apply Genv.find_def_symbol. eauto. }
  destruct (qualident_eq_prefix id ipcfc_pre) eqn:EQPREF.
  - (* is the protected function *)
    edestruct (harden_name_ok id) as (id'&HARD); eauto.
    specialize (match_prog_def id') as DM.
    inv DM; try congruence; simpl_equalities.
    + eapply match_prog_inv in DEFMAP as (?&?); eauto. congruence.
    + exfalso. eapply harden_name_not_twice; eauto.
    + eapply match_prog_inv in DEFMAP as (?&?); eauto. congruence.
    + exfalso. eapply match_prog_inv in DEFMAP as (?&?); eauto.
      edestruct PROT as [(NPREF&?)|(?&HARD'&?)].
      * eapply NPREF, qualident_eq_prefixed; eauto.
      * eapply harden_name_inj in HARD; eauto; subst. contradiction.
    + apply Genv.find_def_symbol in H1 as (?&SYMB'&FUNC').
      unfold ge. repeat (esplit; eauto). now setoid_rewrite FUNC'.
  - (* is the init prot function *)
    assert (~qualident_prefixed id ipcfc_pre) as NPREF.
    { rewrite <-qualident_eq_prefixed. congruence. }
    specialize (match_prog_def id) as DM.
    inv DM; try congruence; simpl_equalities.
    + exfalso. eapply harden_name_qualident_prefix in H0; eauto.
    + exfalso.
      edestruct PROT as [(?&?)|(?&HARD'&?)].
      * contradiction.
      * eapply harden_name_qualident_prefix in HARD'; eauto.
    + apply Genv.find_def_symbol in H1 as (?&SYMB'&FUNC').
      unfold ge. repeat esplit; eauto. now setoid_rewrite FUNC'.
Qed.

Hypothesis WT: wt_program prog.

Tactic Notation "star_step" int_or_var(n) :=
  do n (try (eapply star_left; eauto using Eapp_E0)); try apply star_refl.

Opaque transf_function.

Ltac extlia := unfold Mem.valid_block, tmp2, tmp1, rts, gsrv, gsr in *; Coqlib.extlia.

Ltac inv_equalities :=
  match goal with
  | H1: ?x = Some _, H2: ?x = Some _ |- _ => rewrite H2 in H1; inv H1
  end.

Ltac inv_gsr :=
  simpl in *;
  repeat
    match goal with
    | H: list_forall2 _ _ _ |- _ => inv H
    | H: eval_assert_arg _ _ _ _ _ _ |- _ => inv H
    | H: Val.cmp_bool Ceq ?v1 ?v2 = Some true |- _ =>
        destruct v1 eqn:V1, v2 eqn:V2; simpl in H; inversion H as [EQ];
        apply Int.same_if_eq in EQ; subst; auto
    | H: eval_addressing _ _ _ _ = _ |- _ => simpl in H; inv H
    | _ => unfold eval_assert_args in *
    end.

Lemma harden_sig_nzero : forall sig,
    harden_sig sig <> Int.zero.
Proof.
  unfold harden_sig. intros * EQ.
  cases_eq; subst.
  - apply Int.one_not_zero, EQ.
  - eapply eq_true_false_abs, EQ0. apply Int.eq_true.
Qed.

Lemma fault_step_skip: forall st0 t0 st1 st2 (f: function) id,
    (forall id, In (id, Gfun (Internal f)) (prog_defs tprog) -> protected_id id) ->
    protected_id id ->
    RTL.initial_state tprog st0 ->
    star step tge st0 t0 st1 ->
    fstep tge (Valid st1) [Event_fault (Fault_skipcall f id)] st2 ->
    gets_caught tprog st2
    \/ (exists (st' : RTL.state) (t' : trace),
          star fstep tge st2 t' (Valid st') /\ nofault t' /\ star step tge st1 t' st').
Proof.
  intros * CALLERPROT CALLEEPROT INIT STEPS FSTEP.
  inv FSTEP.
  1:{ apply step_nofault in H0. inv H0.
      specialize (H2 _ eq_refl). inv H2. }
  apply Eqdep.EqdepTheory.inj_pair2 in H0; subst.
  assert (exists b ros, find_function tge b ros = Some (Internal f)) as (?&?&FIND).
  { subst tge.
    eapply steps_has_function in STEPS; eauto. simpl; auto. }
  assert (exists id' f0 env,
             (transf_function_init_prot id' f0 = Errors.OK f \/ transf_function_prot (protected prog) id' f0 = Errors.OK f)
             /\ wt_function f0 env) as (?&?&env&TR&WTF).
  { destruct x; simpl in *.
    - apply find_funct_translated_inv in FIND as (?&?&?&FIND'&TR); eauto.
      apply Genv.find_funct_inversion in FIND' as (?&DEF).
      apply WT in DEF. inv DEF.
      do 4 esplit; eauto.
    - cases_eq; [|inv FIND].
      eapply function_ptr_translated_inv in EQ as (?&?&?&SYMB'&FIND'&TR); eauto.
      2:{ eapply CALLERPROT, in_prog_defmap, Genv.find_def_symbol. do 2 esplit; eauto.
          unfold Genv.find_funct_ptr in *. cases_eq; inv FIND; eauto. }
      apply Genv.find_funct_ptr_inversion in FIND' as (?&DEF).
      apply WT in DEF. inv DEF.
      do 4 esplit; eauto. intuition eauto.
  }
  eapply transf_code_call_inv in TR; eauto.
  2:{ intros NPROT.
      destruct CALLEEPROT as [(?&?)|(?&?&?)]; try congruence; eauto.
  }
  inv_transf_function.
  2:{ exfalso. eapply H0; eauto. }
  do 2 step_back. inv_equalities. inv_gsr.

  left. star_step 5; simpl.
  - eapply step_fstep, exec_Iload; eauto.
    eapply has_loaded_normal; simpl; eauto.
    rewrite Regmap.gso; try extlia. eauto.
  - eapply step_fstep, exec_Iop; eauto; simpl.
    rewrite Regmap.gss.
    eauto.
  - eapply step_fstep, exec_Icond; eauto; simpl.
    rewrite Regmap.gss, ? Regmap.gso; try extlia.
    rewrite V2. simpl.
    instantiate (1:=true). f_equal.
    apply negb_true_iff, Int.eq_false. intros EQ; subst.
    eapply harden_sig_nzero, Int.xor_zero_inv, EQ.
  - eapply step_fstep, exec_Inop; eauto.
  - econstructor; eauto.
Qed.

Theorem transf_program_secure_skip f id:
  (forall id, In (id, Gfun (Internal f)) (prog_defs tprog) -> protected_id id) ->
  protected_id id ->
  (protected prog)!.id <> None ->
  secure_against tprog (Fault_skipcall f id).
Proof.
  intros PROTCALLER PROTCALLEE ??? INIT FSTEP FAULT.
  eapply protected_multi_step with (t1:=E0); eauto using fault_step_skip.
  constructor.
Qed.

End IPCFC.
