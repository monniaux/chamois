Require Import AST Linking Values Maps Globalenvs Smallstep Registers.
Require Import Coqlib Maps Events Errors Op OptionMonad.
Require Import RTL BTL BTL_SEtheory.
Require Import BTLmatchRTL BTL_BlockSimulation.
Require Import Lia.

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

Lemma functions_preserved:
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

Lemma transf_function_correct f f':
  transf_function f = OK f' -> exists gm, match_function gm f f'.
Proof.
  unfold transf_function. intros H.
  assert (OH: transf_function f = OK f') by auto. destruct (oracletosplit f); monadInv H.
  econstructor; eauto.
Admitted. (*
  eapply check_symbolic_simu_input_equiv; eauto.
  eapply check_symbolic_simu_correct; eauto.
Qed.
*)

Lemma transf_fundef_correct f f':
  transf_fundef f = OK f' -> match_fundef f f'.
Proof.
  intros TRANSF; destruct f; simpl; inv TRANSF.
  + monadInv H0. exploit transf_function_correct; eauto.
    intros (gm & MATCH). econstructor; eauto.
  + eapply match_External.
Qed.

Lemma function_ptr_preserved:
  forall v f,
  Genv.find_funct_ptr pge v = Some f ->
  exists tf,
  Genv.find_funct_ptr tpge v = Some tf /\ transf_fundef f = OK tf.
Proof.
  intros.
  exploit (Genv.find_funct_ptr_transf_partial TRANSL); eauto.
Qed.

Lemma function_sig_translated f tf: transf_fundef f = OK tf -> funsig tf = funsig f.
Proof.
  intros H; apply transf_fundef_correct in H; destruct H; simpl; eauto.
  symmetry; erewrite preserv_fnsig; eauto.
Qed.

Theorem transf_initial_states:
  forall s1, initial_state prog s1 ->
  exists s2, initial_state tprog s2 /\ exists gstk, match_states pge MF_total match_gi gstk s1 s2.
Proof.
  intros. inv H.
  exploit function_ptr_preserved; eauto. intros (tf & FIND &  TRANSF).
  eexists. split.
  - econstructor; eauto.
    + intros; apply (Genv.init_mem_match TRANSL); eauto.
    + replace (prog_main tprog) with (prog_main prog). rewrite symbols_preserved. eauto.
      symmetry. eapply match_program_main. eauto.
    + erewrite function_sig_translated; eauto.
  - apply transf_fundef_correct in TRANSF. inv TRANSF;
    repeat (econstructor; eauto).
Qed.

Lemma transf_final_states gstk s1 s2 r:
  match_states pge MF_total match_gi gstk s1 s2 -> final_state s1 r -> final_state s2 r.
Proof.
  intros. inv H0. inv H. inv STACKS. constructor.
Qed.

Section SYMBOLIC_CTX.

Variables f1 f2: function.
Variable sp0: val.
Variable rs0: regset.
Variable m0: Memory.Mem.mem.
Variable gm: gluemap.
Variable gstk: list (gluemap * function).

Lemma symbols_preserved_rev s: Genv.find_symbol pge s = Genv.find_symbol tpge s.
Proof.
  symmetry; apply symbols_preserved.
Qed.

Let ctx := Sctx gm pge tpge symbols_preserved_rev sp0 rs0 m0.

Lemma sfind_function_preserved ros1 ros2 fd:
  svident_simu ctx ros1 ros2 ->
  sfind_function (bcctx1 ctx) ros1 = Some fd ->
  exists fd',
    sfind_function (bcctx2 ctx) ros2 = Some fd'
    /\ transf_fundef fd = OK fd'.
Proof.
  unfold sfind_function. intros [sv1 sv2 SIMU|]; simpl in *.
  + rewrite SIMU; clear SIMU. autodestruct; simpl.
    intros; exploit functions_preserved; eauto;
    intros (fd' & cunit & (X1 & X2 & X3)).
    eexists; eauto.
  + subst. rewrite symbols_preserved. destruct (Genv.find_symbol _ _); try congruence.
    intros; exploit function_ptr_preserved; eauto.
Qed.

Theorem match_sexec_live_correct stk1 stk2 st st' s t
  (SEL: match_sexec_live ctx st st')
  (SST1: sem_sstate (Bfctx f2 (bcctx1 ctx)) stk1 t s st)
  (STACKS: match_stacks pge MF_eqright glue_eqlive gstk stk1 stk2)
  (MF: match_function gm f1 f2)
  :exists s',
    sem_sstate (Bfctx f2 (bcctx2 ctx)) stk2 t s' st'
    /\ exists gstk', match_states pge MF_eqright glue_eqlive gstk' s s'.
Proof.
  inversion MF. exploit sem_sstate_run; eauto.
  simpl; intros (sis1 & sfv1 & rs1 & m & SOUT1 & SIS1 & SISFRAME & SF).
  (* HERE: SISFRAME need to speaks about on f2, because sfv_frame f1 is not known. *)
  exploit sem_si_ok; eauto. intros SOK.
  exploit SEL; simpl; eauto.
  intros (sis2 & sfv2 & SOUT2 & LIVEOK & SSIMU & SFVSIM).
  remember SIS1 as EQSFV. clear HeqEQSFV.
  eapply SFVSIM in EQSFV.
  exploit SSIMU; eauto. intros (rs2 & SIS2 & EQLIVE).
  destruct SIS1 as (PRE1 & SMEM1 & SREGS1).
  try_simplify_someHyps; intros.
  inversion EQSFV; subst; inversion SF; subst; simpl in *.
  - (* goto *)
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto; simpl; eauto.
    + econstructor.
    + simpl. intros SST2. eexists; split; eauto.
      eexists. eapply match_states_intro; eauto.
      * unfold MF_eqright; eauto.
      * unfold glue_eqlive; eauto. simpl. erewrite <- frame_tree_ok; eauto.
        eapply eqlive_reg_monotonic; eauto.
  - (* call *)
    exploit sfind_function_preserved; eauto. intros (fd' & SFIND & FUND).
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto.
    + econstructor; eauto.
      * apply function_sig_translated; auto.
      * simpl; erewrite <- ARGS; eauto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      * repeat (econstructor; eauto).
        admit.
  - (* tailcall *)
    exploit sfind_function_preserved; eauto. intros (fd' & SFIND & FUND).
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto.
    + econstructor; eauto.
      * apply function_sig_translated; auto.
      * simpl; erewrite <- ARGS; eauto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      admit.
  - (* builtin *)
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto.
    + econstructor.
      * eapply eval_builtin_sargs_preserved.
        eapply senv_preserved.
        eapply eval_list_builtin_sval_correct; eauto.
        inv BARGS.
        erewrite <- eval_list_builtin_sval_preserved in H0; auto.
      * simpl in *; eapply external_call_symbols_preserved; eauto.
        eapply senv_preserved.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      admit.
  - (* jumptable *)
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto.
    + econstructor; eauto.
      simpl; rewrite <- VAL; auto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      admit.
  - admit. (* return 
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2); eauto.
    + econstructor; eauto.
      * simpl; erewrite <- preserv_fnstacksize; eauto.
      * inv OPT; eauto.
        simpl; rewrite <- SIMU0; auto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
 *)
Admitted.


(** Simulation diagram: 

(1) = réécriture stackframes: ?
(2) = exec symbolique source (mais sur la frame du target): sexec_correct
(3) = application de l'invariant sur le source: match_sstate_correct
(4) = comparaison avec l'exécution symbolique du target: match_sexec_live_correct.
(5) = retour dans le concret: sexec_exact.


        f             f'            f'                       f'            f'
        s0 ---------> s0' -------->   --------------------> stI  --------> sI
        |             |             |                        |             |
        |             |             |                        |             |
        |             |             |                        |             |
        |    (1)      |    (2)      |                        |             |
        |             |             |                        |      (5)    |
        |             |             |                        |             |
        |             |             |                        |             |
        |             |             |                        |             |
        \/            \/           \/                        \/           \/
       sE  --------> sE'---------> stE --------> stEI ====> stIE -------> sIE
                       \                 (3)      |    (4)   |
                        \                         |          |
                         -----------------------> sEI ====>  s
Old Simulation Diagram:


  [sS, stS, rs0, m0] ---------------------------------> [sI, stI, rsI, m0]
        |                                                          |
        |                                                          | 
        |                                                          |
        |                                                          |
        |                                                          |
        |                                                          |
        |                                                          |
        |                                                          |
        \/                                                         \/ 
  [sE, stE, rsE] -----------------> [sEI, stEI, rsEI]  =>  [sIE, stIE, rsIE]

  Legend:
    - *S -> Start
    - *E -> Exec
    - *I -> Invariant
    - *EI -> Exec then Invariant
    - *IE -> Invariant then Exec
    - "--->" is the match_states (modulo invariant)
    - "=>" means "simu on live variables of the targets"

  Remark:
   - sS = <sp,rs0,m0>
*)


Lemma match_sstates_correct stk1 stk2 t stE stEI sE
  (MSS: match_sstates gm stE stEI)
  (SST: sem_sstate (Bfctx f2 (bcctx1 ctx)) stk1 t sE stE)
  (STACKS : match_stacks pge MF_eqright match_gi gstk stk1 stk2)
  (MF: match_function gm f1 f2)
  :exists sEI,
    sem_sstate (Bfctx f2 (bcctx1 ctx)) stk1 t sEI stEI
    /\ match_states pge MF_eqright match_gi gstk sE sEI.
Proof.
  inv MSS.
  - inv GISFV; inv SST;
    destruct SIS as [PRE [SMEM SREG]].
    + eexists; split.
      * econstructor.
        econstructor.
        simpl. econstructor.
        eauto. eauto.
(*
        intros r; simpl in SREG; congruence.
        
      intuition eauto. *)
Admitted.

Lemma rewrite_stackframes stk1 stk2 t sE stE
  (SST_sE : sem_sstate (Bfctx f1 (bcctx1 ctx)) stk1 t sE stE)
  (STACKS : match_stacks pge MF_total match_gi gstk stk1 stk2)
  (MF : match_function gm f1 f2)
  :sem_sstate (Bfctx f2 (bcctx1 ctx)) stk1 t sE stE
   /\ match_stacks pge MF_eqright match_gi gstk stk1 stk2.
Proof.
Admitted.


Theorem match_sexec_gi_correct stk1 stk2 ibf1 ibf2 stEI gi rsI sE t
  (MSS: match_sstates gm (sexec ibf1 sis_init) stEI)
  (SEL: match_sexec_live ctx stEI (sexec ibf2 (tr_sis_init gi)))
  (MATCHGI: match_gi (bcctx1 ctx) gi rsI)
  (ISTEP: iblock_step (sge1 ctx) stk1 f2 (ssp ctx) (srs0 ctx) (sm0 ctx) ibf1 t sE)
  (STACKS: match_stacks pge MF_eqright match_gi gstk stk1 stk2)
  (MF: match_function gm f1 f2)
  :exists sIE,
    iblock_step (sge2 ctx) stk2 f2 (ssp ctx) rsI (sm0 ctx) ibf2 t sIE
    /\ match_states pge MF_eqright match_gi (update_gstk gm f1 gstk sE) sE sIE.
Proof.
  unfold match_sexec_live in SEL.
  exploit (sexec_correct (Bfctx f2 (bcctx1 ctx))); simpl; eauto.
  generalize MSS; clear MSS.
  generalize (sexec ibf1 sis_init).
  intros stE MSS SST_sE.
  exploit match_sstates_correct; eauto.
  intros (sEI & SST_sEI & MS_E_EI).
  exploit match_sexec_live_correct; eauto.
Admitted. (*
  intros (sIE & SST_sIE & MS_EI_IE).
  exploit match_states_compose; eauto.
  intros MS_E_IE; simpl in *.
  exploit (sexec_exact (Bfctx f2 (bcctx2 ctx))); simpl; eauto.
  { eapply tr_sis_init_correct; eauto.
    eapply match_gi_preserved; eauto.
  }
  simpl. intros (sIE' & ISTEP2 & EQLIVE).
  exists sIE'; split; eauto.
  eapply match_states_eqlive; eauto.
Qed.
*)

End SYMBOLIC_CTX.

Lemma iblock_step_simulation gstk stk1 stk2 f1 f2 sp rs1 rs2 m ibf1 t s1 pc gm
  (ISTEP: iblock_step pge stk1 f1 sp rs1 m ibf1.(entry) t s1)
  (PC: (fn_code f1) ! pc = Some ibf1)
  (MF: match_function gm f1 f2)
  (MATCHGI: match_gi (Bcctx pge sp rs1 m) (gm pc) rs2)
  (STACKS: match_stacks pge MF_total match_gi gstk stk1 stk2)
  :exists ibf2 s2,
    (fn_code f2) ! pc = Some ibf2
    /\ iblock_step tpge stk2 f2 sp rs2 m ibf2.(entry) t s2
    /\ match_states pge MF_total match_gi (update_gstk gm f1 gstk s1) s1 s2.
Proof.
  exploit match_stacks_left_right_dec; eauto.
  intros (stk1' & STKLEFT' & STKRIGHT'). clear STACKS.
  exploit iblock_step_restack; eauto. clear ISTEP.
  intros (s1' & ISTEP & STLEFT). clear STKLEFT'.
  exploit match_sexec_ok; eauto. 
  unfold match_sexec_gi.
  intros (ibf2 & PC' & SYMBS).
  exploit SYMBS; eauto.
  intros (st1 & TR_SFV_SIS & SSTATE_SIMU).
  exploit match_sexec_gi_correct; repeat (eauto; simpl).
  intros (s2 & STEP2 & MS).
  repeat (econstructor; eauto).
  eapply match_states_left_right; try eassumption.
  erewrite update_gstk_eq; eauto.
Qed.

Local Hint Constructors step: core.

Theorem step_simulation gstk s1 s1' t s2
  (STEP: step pge s1 t s1')
  (MS: match_states pge MF_total match_gi gstk s1 s2)
  :exists s2',
    step tpge s2 t s2'
  /\ exists gstk', match_states pge MF_total match_gi gstk' s1' s2'.
Proof.
  destruct STEP as [stack ibf f sp n rs m t s PC STEP | | | ]; inv MS.
  - (* iblock *)
    simplify_someHyps. intros PC.
    inv TRANSF; exploit iblock_step_simulation; eauto.
    intros (ibf' & s2 & PC2 & STEP2 & MS2). 
    eexists; split; eauto.
  - (* function internal *)
    inv TRANSF. inversion H0.
    eexists; split.
    + econstructor. erewrite <- preserv_fnstacksize; eauto.
    + generalize (trivial_glueinv_entrypoint); eauto.
      erewrite preserv_fnparams; eauto.
      erewrite preserv_entrypoint; eauto.
      intros ONLY. repeat (econstructor; eauto).
      eapply only_liveness_match_gi; eauto.
  - (* function external *)
    eexists; split; repeat (econstructor; eauto).
    eapply external_call_symbols_preserved; eauto. apply senv_preserved.
  - (* return *)
    inv STACKS. destruct stf' as [res' f' sp' pc' rs'].
    eexists; split.
    + econstructor.
    + inv H2. repeat (econstructor; eauto).
Qed.

Theorem transf_program_correct:
  forward_simulation (sem prog) (sem tprog).
Proof.
  eapply forward_simulation_step with (fun s1 s2 => exists gstk, match_states pge MF_total match_gi gstk s1 s2); simpl; eauto. (* lock-step with respect to match_states *)
  - eapply senv_preserved.
  - intros; exploit transf_initial_states; eauto.
  - intros s1 s2 r (gstk & MS); eapply transf_final_states; eauto.
  - intros s1 t s1' STEP s2 (gstk & MS); eapply step_simulation; eauto.
Qed.

End PRESERVATION.
