Require Import AST Linking Smallstep Errors OptionMonad.
Require Import Op Values Globalenvs Coqlib Maps Events.
Require Import RTL BTL BTL_SyntheticNodes.

Inductive match_renamed_succs ren_map: iblock -> iblock -> Prop :=
  | match_renamed_nop oiinfo
      :match_renamed_succs ren_map (Bnop oiinfo) (Bnop oiinfo)
  | match_renamed_op op args dst iinfo
      :match_renamed_succs ren_map (Bop op args dst iinfo) (Bop op args dst iinfo)
  | match_renamed_load trap chk addr args dst iinfo
      :match_renamed_succs ren_map
        (Bload trap chk addr args dst iinfo) (Bload trap chk addr args dst iinfo)
  | match_renamed_store chk addr args src iinfo
      :match_renamed_succs ren_map
        (Bstore chk addr args src iinfo) (Bstore chk addr args src iinfo)
  | match_renamed_seq ib1 ib2 ib1' ib2'
      (MR1: match_renamed_succs ren_map ib1 ib1')
      (MR2: match_renamed_succs ren_map ib2 ib2')
      :match_renamed_succs ren_map (Bseq ib1 ib2) (Bseq ib1' ib2')
  | match_renamed_cond cond args ib1 ib2 ib1' ib2' iinfo
      (MR1: match_renamed_succs ren_map ib1 ib1')
      (MR2: match_renamed_succs ren_map ib2 ib2')
      :match_renamed_succs ren_map
        (Bcond cond args ib1 ib2 iinfo) (Bcond cond args ib1' ib2' iinfo)
  | match_renamed_final fin fin' iinfo iinfo'
      (CSUCC: change_final_successors ren_map fin = OK fin')
      :match_renamed_succs ren_map (BF fin iinfo) (BF fin' iinfo')
  .

Inductive match_iblock ren_map (cfg': code) ib1 ib2: option node -> Prop :=
  | mib_step
      (MR: match_renamed_succs ren_map ib1 ib2)
      :match_iblock ren_map cfg' ib1 ib2 None
  | mib_synth_node n' iinfo
      (MR: exists ibf3, cfg' ! n' = Some ibf3
             /\ match_renamed_succs ren_map ib1 (entry ibf3))
      (SYNTH: ib2 = Bseq (Bnop None) (BF (Bgoto n') iinfo))
      :match_iblock ren_map cfg' ib1 ib2 (Some n')
  .

Definition match_cfg ren_map f f' :=
  forall pc n on ibf1, ren_map ! pc = Some (n, on) ->
  (fn_code f) ! pc = Some ibf1 ->
  exists ibf2,
    (fn_code f') ! n = Some ibf2
    /\ match_iblock ren_map (fn_code f') (entry ibf1) (entry ibf2) on.

Record match_function ren_map f f': Prop := {
  ren_map_correct: match_cfg ren_map f f';
  ren_map_entrypoint: ren_map!(fn_entrypoint f) = Some (fn_entrypoint f', None);
  preserv_fnsig: fn_sig f = fn_sig f';
  preserv_fnparams: fn_params f = fn_params f';
  preserv_fnstacksize: fn_stacksize f = fn_stacksize f'
}.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_Internal ren_map f f':
      match_function ren_map f f' ->
      match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Inductive match_stackframes: stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      ren_map res f sp pc rs f' pc'
      (TRANSF: match_function ren_map f f')
      (PC: extract_successor ren_map pc = OK pc')
      : match_stackframes (Stackframe res f sp pc rs) (Stackframe res f' sp pc' rs).

Inductive match_states: state -> state -> Prop :=
  | match_states_intro
      ren_map st f sp pc rs m st' f' pc'
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_function ren_map f f')
      (PC: extract_successor ren_map pc = OK pc')
      : match_states (State st f sp pc rs m) (State st' f' sp pc' rs m)
  | match_states_call
      st st' f f' args m
      (STACKS: list_forall2 match_stackframes st st')
      (TRANSF: match_fundef f f')
      : match_states (Callstate st f args m) (Callstate st' f' args m)
  | match_states_return
      st st' v m
      (STACKS: list_forall2 match_stackframes st st')
      : match_states (Returnstate st v m) (Returnstate st' v m)
   .

Lemma transf_function_correct f f':
  transf_function f = OK f' ->
  exists ren_map, match_function ren_map f f'.
Proof.
  unfold transf_function; unfold bind. repeat autodestruct.
  intros H _ X; inversion X; subst; clear X.
Admitted.

Lemma transf_fundef_correct f f':
  transf_fundef f = OK f' -> match_fundef f f'.
Proof.
  intros TRANSF; destruct f; simpl; monadInv TRANSF.
  + exploit transf_function_correct; eauto.
    intros (ren_map & MATCH_F).
    eapply match_Internal; eauto.
  + eapply match_External.
Qed.

Definition match_prog (p: program) (tp: program) :=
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
  intros f tf H; apply transf_fundef_correct in H; destruct H; simpl; eauto.
  erewrite <- preserv_fnsig; eauto.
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
  : exists fd', find_function tge ri rs0 = Some fd'
                /\ transf_fundef fd = OK fd'.
Proof.
  pose symbols_preserved as SYMPRES.
  destruct ri.
  + simpl in FIND; apply functions_translated in FIND.
    destruct FIND as (tf & cunit & TFUN & GFIND & LO).
    eexists; split. eauto. assumption.
  + simpl in FIND. destruct (Genv.find_symbol _ _) eqn:GFS; try discriminate.
    apply function_ptr_translated in FIND. destruct FIND as (tf & GFF & TF).
    eexists; split. simpl. rewrite symbols_preserved.
    rewrite GFS. eassumption. assumption.
Qed.

Definition update_function_code f tc :=
  mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f)
    (fn_gm f) (fn_info f).

(*
Lemma build_synth_nodes_block_correct_step def_iinfo def_binfo acc_c ibf pc n tc ren_map
  (BUILD_BLK: build_synth_nodes_block def_iinfo def_binfo ren_map acc_c ibf n None = OK tc)
  :exists ib, change_ib_successor (entry ibf) pc n = ib
    /\ tc ! n = Some (mk_ibinfo ib (input_regs ibf) (binfo ibf)).
Proof.
  revert BUILD_BLK.
  unfold build_synth_nodes_block; autodestruct; intros.
  monadInv BUILD_BLK. rewrite PTree.gss; simpl; eauto.
Qed.

Lemma build_synth_nodes_block_safe iinfo binfo ren_map acc_c ib ib' pc pc' tc n on: forall
  (PC: acc_c ! pc = Some ib)
  (BUILD_BLK: build_synth_nodes_block iinfo binfo ren_map acc_c ib' pc' n on = OK tc),
  tc!pc = Some ib.
Proof.
  unfold build_synth_nodes_block; repeat autodestruct; subst; intros; inv BUILD_BLK.
  - assert (pc <> n) by (intros CONTRA; subst; rewrite EQ1 in PC; discriminate).
    assert (pc <> p) by (intros CONTRA; subst; rewrite EQ in PC; discriminate).
    rewrite !PTree.gso; auto.
  - assert (pc <> n) by (intros CONTRA; subst; rewrite EQ0 in PC; discriminate).
    rewrite PTree.gso; auto.
Qed.

Lemma build_synth_nodes_code_rec_safe lren:
  forall def_iinfo def_binfo c acc_c tc pc pc' ibf ib ren_map
  (PC: acc_c ! pc' = Some (mk_ibinfo ib (input_regs ibf) (binfo ibf)))
  (CSUCC: change_ib_successor (entry ibf) pc pc' = ib)
  (BUILD: build_synth_nodes_code_rec lren def_iinfo def_binfo ren_map c acc_c = OK tc),
  tc ! pc' = Some (mk_ibinfo ib (input_regs ibf) (binfo ibf)).
Proof.
  induction lren; simpl; intros.
  - inv BUILD; assumption.
  - destruct a. destruct p. destruct (c ! n); monadInv BUILD.
    eapply build_synth_nodes_block_safe in EQ; eauto.
Qed.
 *)
Lemma iblock_istep_genv_preserved ib: forall sp rs m rs' m' fin
  (IBIS: iblock_istep ge sp rs m (entry ib) rs' m' (Some fin)),
  iblock_istep tge sp rs m (entry ib) rs' m' (Some fin).
Proof.
  induction 1; try (econstructor; eauto; fail).
  - (* Bop *)
    constructor; erewrite eval_operation_preserved; eauto.
    apply senv_preserved.
  - (* Bload *)
    inv LOAD; constructor.
    + econstructor; eauto.
      erewrite eval_addressing_preserved; eauto.
      apply senv_preserved.
    + destruct (eval_addressing) eqn:EVAL in LOAD0.
      * specialize (LOAD0 v).
        eapply has_loaded_default; eauto.
        rewrite eval_addressing_preserved with (ge1:=ge).
        intros a EVAL'; rewrite EVAL in EVAL'; inv EVAL'. apply LOAD0; auto.
        apply senv_preserved.
      * eapply has_loaded_default; eauto.
        rewrite eval_addressing_preserved with (ge1:=ge).
        intros a EVAL'; rewrite EVAL in EVAL'; inv EVAL'.
        apply senv_preserved.
  - (* Bstore *)
    econstructor; eauto.
    erewrite eval_addressing_preserved; eauto.
    apply senv_preserved.
Qed.
Lemma iblock_istep_change_successors ofin sp rs m rs' m' ib1
  (IBIS: iblock_istep ge sp rs m ib1 rs' m' ofin):
  forall ib2 ren_map
  (MR: match_renamed_succs ren_map ib1 ib2),
  match ofin with
  | Some fin =>
      exists fin',
        iblock_istep tge sp rs m ib2 rs' m' (Some fin')
        /\ change_final_successors ren_map fin = OK fin'
  | None => iblock_istep tge sp rs m ib2 rs' m' None
  end.
Proof.
  induction IBIS; intros; inv MR; try (repeat econstructor; eauto; fail).
  - econstructor.
    erewrite eval_operation_preserved; eauto.
    apply senv_preserved.
  - admit.
  - admit.
  - exploit IHIBIS; eauto. intros (fin' & IBIS' & CSUCC).
    exists fin'; split; auto. constructor; assumption.
  - autodestruct.
    + exploit IHIBIS1; eauto.
      exploit IHIBIS2; eauto.
      intros (fin' & IBIS2' & CSUCC) IBIS1' HOFIN.
      exists fin'; split; auto. eapply exec_seq_continue; eauto.
    + intros HOFIN; eapply exec_seq_continue; eauto.
  - autodestruct; destruct b; exploit IHIBIS; eauto.
    1,2: intros (fin' & IBIS' & CSUCC) HOFIN; exists fin'.
    all: repeat econstructor; eauto.
Admitted.


Lemma extract_successor_step ren_map succ n
  (RENM: ren_map ! succ = Some (n, None))
  :extract_successor ren_map succ = OK n.
Proof.
  unfold extract_successor; rewrite RENM; reflexivity.
Qed.

Lemma extract_successor_synth_node ren_map succ n n'
  (RENM: ren_map ! succ = Some (n, Some n'))
  :extract_successor ren_map succ = OK n'.
Proof.
  unfold extract_successor; rewrite RENM; reflexivity.
Qed.

Lemma extract_successor_list_correct tbl: forall z pc tbl' ren_map
  (NTH: list_nth_z tbl z = Some pc)
  (EXT: extract_successor_list ren_map tbl = OK tbl'),
  exists n on, ren_map!pc = Some (n, on)
    /\ let succ := match on with Some n' => n' | None => n end in
       list_nth_z tbl' z = Some succ.
Proof.
  induction tbl; simpl; try congruence.
  intros until ren_map; autodestruct; intros.
  - inv NTH; monadInv EXT; simpl.
    revert EQ0; unfold extract_successor; repeat autodestruct;
    intros; monadInv EQ4; subst; repeat econstructor.
  - monadInv EXT; simpl. rewrite EQ; eauto.
Qed.

Hint Resolve function_sig_translated transf_fundef_correct
  extract_successor_step extract_successor_synth_node: core.
Lemma final_step_change_successors (fin fin': final) stk stk' f f' t s1 ren_map sp rs m
  (FINAL: final_step ge stk f sp rs m fin t s1)
  (CFIN: change_final_successors ren_map fin = OK fin')
  (STACKS: list_forall2 match_stackframes stk stk')
  (TRANSF: match_function ren_map f f')
  :exists s2, final_step tge stk' f' sp rs m fin' t s2
    /\ match_states s1 s2.
Proof.
  inv TRANSF; destruct fin; simpl; inv FINAL.
  - monadInv CFIN; revert EQ; unfold extract_successor;
    repeat autodestruct; intros; monadInv EQ2;
    repeat (econstructor; eauto).
  - monadInv CFIN; repeat (econstructor; eauto).
    rewrite <- preserv_fnstacksize0; eauto.
  - eapply find_function_preserved in H6; eauto.
    destruct H6 as (fd' & FIND & TRANSFU).
    monadInv CFIN; revert EQ; unfold extract_successor;
    repeat autodestruct; intros; monadInv EQ2;
    repeat (econstructor; eauto).
  - eapply find_function_preserved in H2; eauto.
    destruct H2 as (fd' & FIND & TRANSFU).
    monadInv CFIN; repeat (econstructor; eauto).
    rewrite <- preserv_fnstacksize0; eauto.
  - monadInv CFIN; revert EQ; unfold extract_successor;
    repeat autodestruct; intros; monadInv EQ2;
    repeat (econstructor; eauto).
    1,3: apply eval_builtin_args_preserved with (ge1:=ge); eauto.
    3,4: apply external_call_symbols_preserved with (ge1:=ge); eauto.
    all: apply senv_preserved.
  - monadInv CFIN.
    generalize dependent x.
    generalize dependent n.
    generalize dependent pc'.
    induction tbl; simpl; intros; try congruence.
    monadInv EQ.
    destruct (zeq _ _) eqn:EQZ.
    + inv H4; revert EQ0; unfold extract_successor;
      repeat autodestruct; intros; monadInv EQ3;
      repeat (econstructor; eauto);
      rewrite e; simpl; eauto.
    + exploit extract_successor_list_correct; eauto.
      intros (n1 & on & RENM & NTH).
      destruct on; simpl in NTH;
      repeat (econstructor; eauto);
      simpl; rewrite EQZ; eauto.
Qed.
(*
(*
Lemma iblock_istep_simulation_some ib1:
  forall sp rs m rs' m' ib2 fin pc pc'
  (IBIS: iblock_istep ge sp rs m ib1 rs' m' (Some fin))
  (FINAL: final_step ge stk f sp rs' m' fin t s1)
  (CSUCC: change_successor ib1 pc pc' = ib2),
  exists fin',
  iblock_istep tge sp rs m ib2 rs' m' (Some fin')
  /\ final_step tge stk' (update_function_code f tc) sp rs' m' fin' t s1.
Proof.
  induction ib1; simpl; intros; try (inv CSUCC; inv IBIS; fail).
  - inv IBIS; autodestruct; intros; try econstructor.
    (*+ eapply exec_final.*)
    all: admit.
  (*- inv CSUCC; inv IBIS.*)
    (*+ constructor; eauto.*)
    (*+ eapply exec_seq_continue; eauto.*)
      (*admit. [> TODO <]*)
  - inv CSUCC; inv IBIS.
    (*destruct b; econstructor; eauto.*)
Admitted.
 *)
 *)
(*
(*
Lemma final_step_simulation :
  forall stk stk' f t s1 sp rs m fin tc
  (FINAL: final_step ge stk f sp rs m fin t s1)
  (STACKS: list_forall2 match_stackframes stk stk'),
  exists s2,
    final_step tge stk' (update_function_code f tc) sp rs m fin t s2
    /\ match_states s1 s2.
Proof.
  intros; inv FINAL.
  - eexists; split.
    + apply exec_Bgoto.
    + econstructor; eauto.
  - eexists; eapply exec_Breturn; eauto.
  - exploit find_function_preserved; eauto.
    intros (fd' & FIND & TRANSF). eexists; apply exec_Bcall; eauto.
  - exploit find_function_preserved; eauto.
    intros (fd' & FIND & TRANSF). eexists; eapply exec_Btailcall; eauto.
  - eexists; eapply exec_Bbuiltin.
    + apply eval_builtin_args_preserved with (ge1:=ge); eauto.
      apply senv_preserved.
    + apply external_call_symbols_preserved with (ge1:=ge); eauto.
      apply senv_preserved.
  - eexists; eapply exec_Bjumptable; eauto.
Qed.
 *)
(*
Lemma iblock_step_simulation ibf: forall stk stk' iinfo binfo ren_map
  f t s1 sp rs m rs' m' fin tc pc pc' acc_c
  (IBIS: iblock_istep ge sp rs m (entry ibf) rs' m' (Some fin))
  (BUILD: build_synth_nodes_block iinfo binfo ren_map acc_c ibf pc' None = OK tc)
  (STACKS: list_forall2 match_stackframes stk stk')
  (TRANSF: match_function iinfo binfo ren_map f (update_function_code f tc)),
  ren_map ! pc = Some (pc, None)
Proof.
  induction 1; simpl; intros.
  - inv FINAL.
    + eexists; split.
      * eapply plus_one.
        repeat econstructor; eauto.
        eapply exec_final.
    + econstructor; eauto.

    eexists; apply exec_Bgoto.
  - eexists; eapply exec_Breturn; eauto.
  - 
    
    eexists.
    apply exec_Bcall; eauto.
    unfold find_function in *.

   )*)
Lemma build_synth_nodes_block_correct_succesors ibf:
  forall ge stk iinfo binfo ren_map acc_c tc f sp rs m rs' m' pc pc' fin t
IRUN : iblock_istep_run ge sp (entry ib) rs m =
       Some {| _rs := rs'; _m := m'; _fin := Some (Bgoto pc0) |}
  (BUILD: build_synth_nodes_block iinfo binfo ren_map acc_c ibf pc' None = OK tc),
  ren_map ! pc = Some (pc, None).
Proof.
   induction (entry ibf).
 *)
Lemma build_synth_nodes_f_simu_step sp rs m ibf1 rs' m' fin
  f f' stk stk' pc pc' s1 t ren_map ibf2
  (PC1: (fn_code f) ! pc = Some ibf1)
  (PC2: (fn_code f') ! pc' = Some ibf2)
  (IBIS: iblock_istep ge sp rs m (entry ibf1) rs' m' (Some fin))
  (FINAL: final_step ge stk f sp rs' m' fin t s1)
  (MR: match_renamed_succs ren_map (entry ibf1) (entry ibf2))
  (STACKS: list_forall2 match_stackframes stk stk')
  (TRANSF: match_function ren_map f f')
  :exists s2,
    plus step tge (State stk' f' sp pc' rs m) t s2
    /\ match_states s1 s2.
Proof.
  eapply iblock_istep_change_successors in IBIS as IBIS'; eauto.
  destruct IBIS' as (fin' & IBIS' & CSUCC).
  eapply final_step_change_successors in FINAL; eauto.
  destruct FINAL as (s2 & FINAL & MS).
  inv IBIS; rewrite <- H2 in MR; inv MR;
  eexists; split; eauto; apply plus_one; repeat (econstructor; eauto).
Qed.

Theorem plus_simulation s1 t s1':
  step ge s1 t s1' ->
  forall s2 (MS: match_states s1 s2),
  exists s2',
     plus step tge s2 t s2'
  /\ match_states s1' s2'.
Proof.
  destruct 1; intros; inv MS.
  - inversion TRANSF as [MCFG _ _ _ _].
    destruct STEP as (rs' & m' & fin & IBIS & FINAL).
    revert PC0; unfold extract_successor.
    repeat autodestruct; intros; subst; monadInv PC0;
    exploit MCFG; eauto;
    intros (ibf2 & PC1 & MIB); inv MIB.
    { destruct MR as (ibf3 & PC2 & MR).
      eapply build_synth_nodes_f_simu_step with (ibf1:=ib); eauto. }
    { eapply build_synth_nodes_f_simu_step with (ibf1:=ib); eauto. }
  (* exec_function_internal *)
  - inversion TRANSF as [ren_map f0 f0' MATCHF|]; subst. eexists. split.
    + eapply plus_one. apply exec_function_internal.
      erewrite <- preserv_fnstacksize; eauto.
    + erewrite preserv_fnparams; eauto.
      eapply match_states_intro; eauto.
      apply extract_successor_step.
      apply ren_map_entrypoint; auto.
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
    + inv H1; econstructor; eauto.
Qed.

Theorem transf_program_correct:
  forward_simulation (sem prog) (sem tprog).
Proof.
  eapply forward_simulation_plus with match_states; simpl; eauto.
  - eapply senv_preserved.
  - eapply transf_initial_states.
  - eapply transf_final_states.
  - intros; eapply plus_simulation; eauto.
Qed.

End PRESERVATION.
