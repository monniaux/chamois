(** Proof of BTL Block Simulation modulo Gluing (Symbolic) Invariants.

 Simulation diagram (for the "main" lemma [iblock_step_simulation])

TODO: translate in French.

(0) = test de simulation symbolique
(1) = exec symbolique source (mais sur la frame du target): sexec_correct
(2) = application de l'invariant sur le source: match_sstates_correct
      c'est ici qu'il y a changement de contexte de la stack stk1 vers la stack stk2
(3) = comparaison avec l'exécution symbolique du target: match_sexec_live_correct.
(4) = retour dans le concret: sexec_exact.

       stk1           stk1           stk2                   stk2
        f1            f1                       f2            f2
        sS ++++++++++   --------------------> stI ++++++++++ sI
        |             |                        |             |
        |             |                        |             |
        |             |                        |             |
        |    (1)      |          (0)           |             |
        |             |                        |      (4)    |
        |             |                        |             |
        |             |                        |             |
        |             |                        |             |
        \/           \/                        \/           \/
        sE +++++++++ stE --------> stEI ===> stIE ++++++++ sIE'
        \                 (2)      +    (3)   +    (4)     //
         \                         +          +           //
          -----------------------> sEI ===>  sIE ========//

  Legend:
    - *S -> Start
    - *E -> Exec
    - *I -> Invariant
    - *EI -> Exec then Invariant
    - *IE -> Invariant then Exec
    - "--->" is the match_states (modulo invariant)
    - "++++" is sem_sstates
    - "==>" means "simu on live variables of the targets"

  Remark:
   - sS = <sp,rs0,m0>
*)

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
  transf_function f = OK f' -> match_function f f'.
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
    intros. econstructor; eauto.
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
  exists s2, initial_state tprog s2 /\ match_states pge s1 s2.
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

Lemma transf_final_states s1 s2 r:
  match_states pge s1 s2 -> final_state s1 r -> final_state s2 r.
Proof.
  intros. inv H0. inv H. inv STACKS. constructor.
Qed.

Section SYMBOLIC_CTX.

Variables f1 f2: function.
Variable sp0: val.
Variable rs0: regset.
Variable m0: Memory.Mem.mem.

Lemma symbols_preserved_rev s: Genv.find_symbol pge s = Genv.find_symbol tpge s.
Proof.
  symmetry; apply symbols_preserved.
Qed.

Let ctx := Sctx pge tpge symbols_preserved_rev sp0 rs0 m0.

Lemma sfind_function_preserved ros1 ros2:
  svident_simu (bcctx2 ctx) ros1 ros2 ->
  sfind_function (bcctx2 ctx) ros1 = sfind_function (bcctx2 ctx) ros2.
Proof.
  unfold sfind_function. intros [sv1 sv2 SIMU|]; simpl in *; subst; auto.
  rewrite SIMU; auto.
Qed.

Lemma sfind_function_ctx_preserved ros fd:
  sfind_function (bcctx1 ctx) ros = Some fd ->
  exists tf,
    sfind_function (bcctx2 ctx) ros = Some tf
    /\ transf_fundef fd = OK tf.
Proof.
  unfold sfind_function. destruct ros; simpl.
  - rewrite eval_sval_preserved.
    repeat autodestruct. intros.
    exploit functions_preserved; eauto.
    intros (tf & _ & TF & TPGE & _). intuition eauto.
  - rewrite symbols_preserved. repeat autodestruct. intros.
    exploit function_ptr_preserved; eauto.
Qed.
Local Hint Constructors sem_sfval: core.
Local Hint Resolve eqlive_reg_update eqlive_reg_monotonic list_nth_z_in: core.

Theorem match_sexec_live_correct stk2 stEI stIE sEI t
  (SEL: match_sexec_live (Bfctx f2 (bcctx2 ctx)) stEI stIE)
  (SST1: sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stk2 t sEI stEI)
  (MF: match_function f1 f2)
  :exists sIE,
    sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stk2 t sIE stIE
    /\ eqlive_states sEI sIE.
Proof.
  inversion MF. exploit sem_sstate_run; eauto.
  simpl; intros (sis1 & sfv1 & rs1 & m & SOUT1 & SIS1 & SISFRAME & SF).
  exploit sem_sis_ok; eauto. intros SOK.
  exploit SEL; simpl; eauto.
  intros (sis2 & sfv2 & SOUT2 & LIVEOK & SSIMU & SFVSIM).
  remember SIS1 as EQSFV. clear HeqEQSFV.
  eapply SFVSIM in EQSFV.
  exploit SSIMU; eauto. intros (rs2 & SIS2 & EQLIVE).
  destruct SIS1 as (PRE1 & SMEM1 & SREGS1).
  try_simplify_someHyps; intros.
  inversion EQSFV; subst; inversion SF; subst; simpl in *.
  - (* goto *)
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); simpl; eauto.
    intros SST2. eexists; split; eauto.
    eapply eqlive_states_intro; eauto.
  - (* call *)
    erewrite sfind_function_preserved in *; eauto.
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); eauto.
    + econstructor; eauto.
      simpl; erewrite <- ARGS; eauto.
    + intros SST2. repeat (simpl; econstructor; eauto).
  - (* tailcall *)
    erewrite sfind_function_preserved in *; eauto.
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); eauto.
    + econstructor; eauto.
      simpl; erewrite <- ARGS; eauto.
    + intros SST2. repeat (simpl; econstructor; eauto).
  - (* builtin *)
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); eauto.
    + econstructor; eauto.
      inv BARGS.
      eapply eval_list_builtin_sval_correct; eauto.
    + intros SST2. repeat (simpl; econstructor; eauto).
      unfold regmap_setres; autodestruct; 
      intros; try (apply eqlive_reg_update; intros); eapply eqlive_reg_monotonic; intuition eauto.
      all: apply SISFRAME; intuition subst; (inv H || inv H0); try contradiction.
 - (* jumptable *)
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); eauto.
    + econstructor; eauto.
      simpl; rewrite <- VAL; auto.
    + intros SST2. repeat (simpl; econstructor; eauto).
      eapply eqlive_reg_monotonic; intuition eauto.
  - (* return *)
    exploit (run_sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stIE); eauto.
    + econstructor; eauto.
      inv OPT; eauto.
      simpl; rewrite <- SIMU; auto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
Qed.

Theorem tr_sstate_correct stk1 t sE stE 
  (SST: sem_sstate triv_frame (Bfctx f1 (bcctx1 ctx)) stk1 t sE stE):
  forall stk2 stEI
  (TRSS: tr_sstate f2.(fn_gm) stE = stEI)
  (TRSS_OK: trss_final_si_ok stEI)
  (STACKS : list_forall2 (match_stackframes pge) stk1 stk2)
  (MF: match_function f1 f2)
  , exists sEI,
    sem_sstate sfv_frame (Bfctx f2 (bcctx2 ctx)) stk2 t sEI stEI
    /\ match_states pge sE sEI.
Proof.
  unfold triv_frame in *.
  induction SST; simpl in *; intros.
  - (* Sfinal *)
    inv TRSS; inv TRSS_OK; autodestruct; unfold si_ok in H0; inv SFV;
    intros SISFV; inv SISFV; rename H0 into TRSS_OK; rename H into NOFAIL; simpl in *.
    + (* goto *)
      exploit (tr_sis_correct sis (fn_gm f2 pc) (bcctx1 ctx)); eauto.
      * destruct SIS as (PRE&_&REG).
        intro r0; intros. eapply TRSS_OK; intuition try_simplify_someHyps.
        destruct (sis r) eqn:SIS; simpl in *; try_simplify_someHyps.
        ++ intros; rewrite (REG r) in *; congruence.
        ++ destruct (LIVEOK r); eauto.
      * intros (SEM & MATCH).
        eexists; split.
        ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis (fn_gm f2 pc))); simpl; eauto.
           { eapply sem_sistate_preserved; eauto. }
           unfold build_frame; intros r; simpl; autodestruct.
        ++ simpl; econstructor; eauto.
    + (* return *)
      exploit (tr_sis_correct sis si_empty (bcctx1 ctx)); eauto.
      * destruct SIS as (PRE&_&REG).
        intro r0; intros. eapply TRSS_OK; intuition try_simplify_someHyps.
        2: { simpl; intros. unfold si_empty, si_apply in H0.
          rewrite PTree.gempty in H0. congruence.
          (* TODO make a lemma about this *) }
        destruct (sis r) eqn:SIS; simpl in *; try_simplify_someHyps.
        ++ intros; rewrite (REG r) in *; congruence.
        ++ destruct (LIVEOK r); eauto.
      * intros (SEM & MATCH).
        eexists; split.
        ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis si_empty)); simpl; eauto.
           -- eapply sem_sistate_preserved; eauto.
           -- unfold build_frame; intros r; simpl; autodestruct.
           -- econstructor; eauto.
              { simpl; erewrite <- preserv_fnstacksize; eauto. }
              { destruct osv; eauto. simpl; rewrite <- eval_sval_preserved; eauto. }
        ++ simpl; repeat (econstructor; eauto).
Admitted.
(*
    + (* call *)
      exploit (tr_sis_correct sis (csi_remove r (fn_gm f2 pc)) (bcctx1 ctx)); eauto.
       * destruct SIS as (PRE&_&REG).
         intro r0; intros. eapply TRSS_OK; intuition try_simplify_someHyps.
         destruct (sis r1) eqn:SIS; simpl in *; try_simplify_someHyps.
         ++ intros; rewrite (REG r1) in *; auto; congruence.
         ++ destruct (LIVEOK r1); eauto.
       * intros (SEM & MATCH).
         exploit sfind_function_ctx_preserved; eauto.
         intros (tf & SF & TF). eexists; split.
         ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis (csi_remove r (fn_gm f2 pc)))); simpl; eauto.
            -- eapply sem_sistate_preserved; eauto.
            -- unfold build_frame; intros r0; simpl; autodestruct.
               intros GIR (NEQ & GISOME) _.
               rewrite csi_gro in GIR;
               intuition auto.
            -- econstructor; eauto.
               apply function_sig_translated; auto.
               simpl; rewrite <- list_sval_eval_preserved; eauto.
         ++ apply transf_fundef_correct in TF.
            simpl; repeat (econstructor; eauto).
            eapply clobbered_compat_matchsi_preserv; eauto.
    + (* builtin *)
      destruct (reg_builtin_res br) eqn:EQBR.
      { exploit (tr_sis_correct sis (csi_remove r (fn_gm f2 pc)) (bcctx1 ctx)); eauto;
        [ intros r0; intros | intros (SEM & MATCH) ].
        all: specialize RESSOME with r;
             destruct RESSOME as (CLB&GIR); auto; subst;
             destruct SIS as (PRE&_&REG).
        * eapply TRSS_OK; intuition try_simplify_someHyps.
          destruct (sis r1) eqn:SIS; simpl in *; try_simplify_someHyps.
          ++ intros; rewrite (REG r1) in *; auto; congruence.
          ++ destruct (LIVEOK r1); eauto.
        * eexists; split.
          ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis (csi_remove r (fn_gm f2 pc)))); simpl; eauto.
             -- eapply sem_sistate_preserved; eauto.
             -- unfold build_frame; intros r0; simpl; autodestruct.
                intros GIR (NEQ & GISOME) _.
                specialize NEQ with r.
                rewrite csi_gro in GIR;
                intuition auto.
             -- econstructor; eauto.
                { apply eval_builtin_sargs_preserved; eauto.
                  exact senv_preserved. }
                { simpl. eapply external_call_symbols_preserved; eauto.
                  exact senv_preserved. }
          ++ simpl; repeat (econstructor; eauto).
             assert (br = BR r).
             { destruct br eqn:HBR in EQBR; inv EQBR; auto. }
             subst; simpl.
             eapply clobbered_compat_matchsi_preserv; eauto. }
      { exploit (tr_sis_correct sis (fn_gm f2 pc) (bcctx1 ctx)); eauto;
        [ intros r0; intros | intros (SEM & MATCH) ].
        all: destruct RESNONE as (GIFREE&GIR); auto; subst;
             destruct SIS as (PRE&_&REG).
        * eapply GIOK; intuition try_simplify_someHyps.
          destruct (sis r) eqn:SIS; simpl in *; try_simplify_someHyps.
          ++ intros; rewrite (REG r) in *; congruence.
          ++ destruct (LIVEOK r); eauto.
        * eexists; split.
          ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis (fn_gm f2 pc))); simpl; eauto.
             -- eapply sem_sistate_preserved; eauto.
             -- unfold build_frame; intros r; simpl; autodestruct.
                intuition auto.
             -- econstructor; eauto.
                { apply eval_builtin_sargs_preserved; eauto.
                  exact senv_preserved. }
                { simpl. eapply external_call_symbols_preserved; eauto.
                  exact senv_preserved. }
          ++ simpl; repeat (econstructor; eauto).
             destruct br; simpl in EQBR; inv EQBR; simpl in *;
             eapply matchsi_update_m; eauto. }
    + (* tailcall *)
      exploit (tr_sis_correct sis si_empty (bcctx1 ctx)); eauto.
      * destruct SIS as (PRE&_&REG).
        intro r0; intros. eapply GIOK; intuition try_simplify_someHyps.
        destruct (sis r) eqn:SIS; simpl in *; try_simplify_someHyps.
        ++ intros; rewrite (REG r) in *; congruence.
        ++ destruct (LIVEOK r); eauto.
      * intros (SEM & MATCH).
        exploit sfind_function_ctx_preserved; eauto.
        intros (tf & SF & TF). eexists; split.
        ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis si_empty)); simpl; eauto.
           -- eapply sem_sistate_preserved; eauto.
           -- unfold build_frame; intros r; simpl; autodestruct.
           -- econstructor; eauto.
              { apply function_sig_translated; auto. }
              { simpl; erewrite <- preserv_fnstacksize; eauto. }
              { simpl; rewrite <- list_sval_eval_preserved; eauto. }
        ++ apply transf_fundef_correct in TF.
           simpl; repeat (econstructor; eauto).
    + (* sjumptable *)
      exploit (tr_sis_correct sis si (bcctx1 ctx)); eauto.
      * destruct SIS as (PRE&_&REG).
        intro r0; intros. eapply GIOK; intuition try_simplify_someHyps.
        destruct (sis r) eqn:SIS; simpl in *; try_simplify_someHyps.
        ++ intros; erewrite (REG r s) in *; congruence.
        ++ destruct (LIVEOK r); eauto.
      * intros (SEM & MATCH).
        eexists; split.
        ++ eapply sem_Sfinal with (rs:=(eval_subst_si (bcctx1 ctx) sis si)); simpl; eauto.
           -- eapply sem_sistate_preserved; eauto.
           -- intros r (pc0 & LIST_IN & FRAME).
              unfold build_frame. erewrite INCLUDES_UNION; eauto.
              autodestruct.
           -- econstructor; eauto. simpl. erewrite <- eval_sval_preserved; eauto.
        ++ simpl in *; repeat (econstructor; eauto).
           intros r sv0 Hsv0. generalize (MATCH r sv0); clear MATCH.
           erewrite INCLUDES_UNION; eauto.
           unfold build_frame. try_simplify_someHyps.
  - (* Scond *)
    inv TRSS. destruct b eqn:EQB; exploit IHSST; eauto;
      intros (sEI & SST_SO & MS_SO); eexists; split; eauto.
      all: eapply sem_Scond with (b:=b); rewrite EQB; simpl; eauto;
           rewrite <- eval_scondition_preserved; simpl; eauto.
Qed.
   *)
Theorem match_sexec_si_correct stk1 stk2 ib1 ib2 stEI (si: glueinv) rsI sE t
  (TRSS: tr_sstate (f2.(fn_gm)) (sexec ib1 (sis_init si)) = stEI)
  (SEL: match_sexec_live (Bfctx f2 (bcctx2 ctx)) stEI (sexec ib2 (tr_sis_init si)))
  (MATCHSI: match_si (bcctx1 ctx) si rsI)
  (TRSS_OK: trss_final_si_ok stEI)
  (ISTEP: iblock_step (sge1 ctx) stk1 f1 (ssp ctx) (srs0 ctx) (sm0 ctx) ib1 t sE)
  (STACKS: list_forall2 (match_stackframes pge) stk1 stk2)
  (MF: match_function f1 f2)
  :exists sIE',
    iblock_step (sge2 ctx) stk2 f2 (ssp ctx) rsI (sm0 ctx) ib2 t sIE'
    /\ match_states pge sE sIE'.
Proof.
  unfold match_sexec_live in SEL.
  exploit (sexec_correct (Bfctx f1 (bcctx1 ctx)) (sis_init si)); simpl; congruence || eauto.
  { intros; eapply sis_init_correct. eapply match_si_ok; eauto. }
  generalize TRSS; clear TRSS.
  generalize (sexec ib1 (sis_init si)).
  intros sS TRSS SEMSS.
  intros; exploit tr_sstate_correct; eauto.
  intros (sEI & SST_sEI & MS_E_EI).
  exploit match_sexec_live_correct; eauto.
  intros (sIE & SST_sIE & EQLIVE1).
  exploit (sexec_exact (Bfctx f2 (bcctx2 ctx))); simpl; eauto.
  { eapply tr_sis_init_correct; eauto.
    eapply match_si_preserved; eauto.
  }
  simpl. intros (s3 & STEP2 & EQLIVE2).
  exists s3; split; eauto.
  eapply match_states_eqlive; eauto.
  eapply eqlive_states_trans; eauto.
Qed.

End SYMBOLIC_CTX.

Theorem iblock_step_simulation stk1 stk2 f1 f2 sp rsS rsI m ibf1 t sE pc
  (ISTEP: iblock_step pge stk1 f1 sp rsS m ibf1.(entry) t sE)
  (PC: (fn_code f1) ! pc = Some ibf1)
  (MF: match_function f1 f2)
  (MATCHGI: match_si (Bcctx pge sp rsS m) (f2.(fn_gm) pc) rsI)
  (STACKS: list_forall2 (match_stackframes pge) stk1 stk2)
  :exists ibf2 sIE',
    (fn_code f2) ! pc = Some ibf2
    /\ iblock_step tpge stk2 f2 sp rsI m ibf2.(entry) t sIE'
    /\ match_states pge sE sIE'.
Proof.
  exploit match_sexec_ok; eauto. 
  unfold match_sexec_si.
  intros (ibf2 & PC' & SYMBS).
  exploit SYMBS. intros (TRSS_OK & SEL).
  exploit (match_sexec_si_correct f1 f2 sp rsS m); repeat (eauto; simpl).
  intros (sIE' & ISTEP2 & MS).
  repeat (econstructor; eauto).
Qed.

Local Hint Constructors step: core.

Theorem step_simulation s1 s1' t s2
  (STEP: step pge s1 t s1')
  (MS: match_states pge s1 s2)
  :exists s2',
    step tpge s2 t s2'
  /\ match_states pge s1' s2'.
Proof.
  destruct STEP as [stack ibf f sp n rs m t s PC STEP | | | ]; inv MS.
  - (* iblock *)
    simplify_someHyps. intros PC.
    exploit iblock_step_simulation; eauto.
    intros (ibf' & s2 & PC2 & STEP2 & MS2). 
    eexists; split; eauto.
  - (* function internal *)
    inversion TRANSF as [xf tf MF |]; subst.
    eexists; split.
    + econstructor. erewrite <- preserv_fnstacksize; eauto.
    + generalize (trivial_glueinv_entrypoint _ _ MF); eauto.
      erewrite preserv_fnparams; eauto.
      erewrite preserv_entrypoint; eauto.
      intros ONLY.
      econstructor; eauto.
      eapply only_liveness_match_si; eauto.
  - (* function external *)
    inv TRANSF. eexists; split; econstructor; eauto.
    eapply external_call_symbols_preserved; eauto. apply senv_preserved.
  - (* return *)
    inv STACKS. destruct b1 as [res' f' sp' pc' rs'].
    eexists; split.
    + econstructor.
    + inv H1. econstructor; eauto.
Qed.

Theorem transf_program_correct:
  forward_simulation (sem prog) (sem tprog).
Proof.
  eapply forward_simulation_step with (match_states pge); simpl; eauto. (* lock-step with respect to match_states *)
  - eapply senv_preserved.
  - eapply transf_initial_states.
  - eapply transf_final_states.
  - intros; eapply step_simulation; eauto.
Qed.

End PRESERVATION.
