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
  - constructor; eauto.
    + constructor.
    + apply transf_fundef_correct; auto.
    + apply Memory.Mem.extends_refl.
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
Variable gm: gluemap.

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
  + destruct SIMU; try congruence. destruct H; simpl.
    intros; exploit functions_preserved; eauto;
    intros (fd' & cunit & (X1 & X2 & X3)).
    - eexists; eauto.
    - congruence.
  + subst. rewrite symbols_preserved. destruct (Genv.find_symbol _ _); try congruence.
    intros; exploit function_ptr_preserved; eauto.
Qed.

Hint Constructors match_states: core.

Lemma match_sstates_correct stk1 stk2 gi rsI t stE stEI sE m1
  (MSS: match_sstates gm gi stE stEI)
  (SST: sem_sstate (Bfctx f1 (bcctx1 ctx)) stk1 t sE stE)
  (MATCHGI: match_gi (bcctx1 ctx) gi rsI)
  (STACKS: list_forall2 (match_stackframes pge) stk1 stk2)
  (MF: match_function gm f1 f2)
  (MEMS: Memory.Mem.extends (sm0 ctx) m1):
  exists sEI,
  sem_sstate (Bfctx f1 (bcctx1 ctx)) stk1 t sEI stEI
  /\ match_states pge sE sEI.
Proof.
  inv MSS.
  - inv GISFV; inv SST;
    destruct SIS as [PRE [SMEM SREG]].
    + eexists; split.
      * econstructor.
        econstructor.
        simpl. econstructor.
        eauto. eauto.
        intros r; simpl in SREG; congruence.
        
      intuition eauto.
Admitted.     

  
Lemma match_states_lessdef sE sEI sIE:
  match_states pge sE sEI ->
  BTL.lessdef_state sEI sIE ->
  match_states pge sE sIE.
Admitted.

Theorem lessdef_sstates_ssem stk1 stk2 st st' s t:
  lessdef_sstates ctx st st' ->
  sem_sstate (Bfctx f1 (bcctx1 ctx)) stk1 t s st ->
  list_forall2 (match_stackframes pge) stk1 stk2 ->
  match_function gm f1 f2 ->
  exists s',
    sem_sstate (Bfctx f2 (bcctx2 ctx)) stk2 t s' st'
    /\ BTL.lessdef_state s s'.
Proof.
  intros SIMU SST1 STACKS MF. inversion MF.
  exploit sem_sstate_run; eauto.
  intros (sis1 & sfv1 & rs1 & m & SOUT1 & SIS1 & SF).
  exploit sem_si_ok; eauto. intros SOK.
  exploit SIMU; simpl; eauto.
  intros (sis2 & sfv2 & SOUT2 & SSIMU & SFVSIM).
  remember SIS1 as EQSFV. clear HeqEQSFV.
  eapply SFVSIM in EQSFV.
  exploit SSIMU; eauto. intros (rs2 & SIS2 & LD).
  destruct SIS1 as (PRE1 & SMEM1 & SREGS1).
  try_simplify_someHyps; intros.
  set (EQSFV2:=sfv2).
  inversion EQSFV; subst; inversion SF; subst.
  - (* goto *)
    exploit (run_sem_sstate (Bfctx f2 (bcctx2 ctx)) st' sis2 EQSFV2); eauto.
    + econstructor.
    + intros SST2. eexists; split; eauto.
 
   Admitted. (*
  - (* call *)
    exploit sfind_function_preserved; eauto. intros (fd' & SFIND & FUND).
    exploit (run_sem_sstate (bcctx2 ctx) st' sis2 EQSFV2); eauto.
    + econstructor; eauto.
      * apply function_sig_translated; auto.
      * erewrite <- ARGS; eauto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      * repeat (econstructor; eauto).
      * apply transf_fundef_correct; auto.
  - (* tailcall *)
    exploit sfind_function_preserved; eauto. intros (fd' & SFIND & FUND).
    exploit (run_sem_sstate (bcctx2 ctx) st' sis2 EQSFV2); eauto.
    + econstructor; eauto.
      * apply function_sig_translated; auto.
      * simpl; erewrite <- preserv_fnstacksize; eauto.
      * erewrite <- ARGS; eauto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
      apply transf_fundef_correct; auto.
  - (* builtin *)
    exploit (run_sem_sstate (bcctx2 ctx) st' sis2 EQSFV2); eauto.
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
  - (* jumptable *)
    exploit (run_sem_sstate (bcctx2 ctx) st' sis2 EQSFV2); eauto.
    + econstructor; eauto.
      rewrite <- VAL; auto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
  - (* return *)
    exploit (run_sem_sstate (bcctx2 ctx) st' sis2 EQSFV2); eauto.
    + econstructor; eauto.
      * simpl; erewrite <- preserv_fnstacksize; eauto.
      * inv OPT; eauto.
        rewrite <- SIMU0; auto.
    + intros SST2. eexists; split; eauto.
      econstructor; simpl; eauto.
  Unshelve. all: auto.
Qed.
   *)

(** Simulation diagram:

  [sS, stS, rs0, m0] ---------------------------------> [sI, stI, rsI, m0] <= [rsI, m1]
        |                                                                         |
        |                                                                         | 
        |                                                                         |
        |                                                                         |
        |                                                                         |
        |                                                                         |
        |                                                                         |
        |                                                                         |
        \/                                                                        \/ 
  [sE, stE, rsE] -----------------> [sEI, stEI, rsEI]  <=  [sIE, stIE, rsIE] <= [sIE']

  Legend:
    - *S -> Start
    - *E -> Exec
    - *I -> Invariant
    - *EI -> Exec then Invariant
    - *IE -> Invariant then Exec
    - "<=" means opt_lessdef  (e.g. None <= Some Vundef <= Some _)

  Remark:
   - sS = <sp,rs0,m0>
*)
Theorem match_sexec_correct stk1 stk2 ibf1 ibf2 stEI gi rsI m1 sE t
  (MSS: match_sstates gm gi (sexec (entry ibf1) sis_init) stEI)
  (LDSS: lessdef_sstates ctx stEI (sexec (entry ibf2) (tr_sis sis_init gi)))
  (MATCHGI: match_gi (bcctx1 ctx) gi rsI)
  (STEP: iblock_step (sge1 ctx) stk1 f1 (ssp ctx) (srs0 ctx) (sm0 ctx) ibf1.(entry) t sE)
  (STACKS: list_forall2 (match_stackframes pge) stk1 stk2)
  (MF: match_function gm f1 f2)
  (MEMS: Memory.Mem.extends (sm0 ctx) m1):
  exists sIE,
    iblock_step (sge2 ctx) stk2 f2 (ssp ctx) rsI m1 ibf2.(entry) t sIE
    /\ match_states pge sE sIE.
Proof.
  unfold lessdef_sstates in LDSS.
  exploit (sexec_correct (Bfctx f1 (bcctx1 ctx))); simpl; eauto.
  { instantiate (1:=sis_init); repeat econstructor. }
  generalize MSS; clear MSS.
  generalize (sexec (entry ibf1) sis_init).
  intros stE MSS SST_sE.
  exploit match_sstates_correct; eauto.
  intros (sEI & SST_sEI & MS).
  exploit lessdef_sstates_ssem; eauto.
  intros (sIE & SST_sIE & LDS).
  (*
  exploit (sexec_exact (Bfctx f2 (bcctx2 ctx))); eauto.
  { simpl. admit. }
  simpl. intros (s3 & STEP2 & EQUIV).
  unfold match_gi in MATCHGI.
  exists s3; split.
  - simpl. inv SST2.
    + destruct SIS as [PRE [SMEM SREG]].
      econstructor; simpl; eauto.
      econstructor; simpl; eauto.
     econstructor; simpl; eauto.*)
Admitted.

End SYMBOLIC_CTX.

Lemma iblock_step_simulation stk1 stk2 f1 f2 sp rs1 rs2 m1 m2 ibf1 t s1 pc gm gi
  (STEP: iblock_step pge stk1 f1 sp rs1 m1 ibf1.(entry) t s1)
  (PC: (fn_code f1) ! pc = Some ibf1)
  (GLUEINV: gm!pc = Some gi)
  (MATCHGI: match_gi (Bcctx pge sp rs1 m1) gi rs2)
  (STACKS: list_forall2 (match_stackframes pge) stk1 stk2)
  (MF: match_function gm f1 f2)
  (MEMS: Memory.Mem.extends m1 m2)
  :exists ibf2 s2,
    (fn_code f2) ! pc = Some ibf2
    /\ iblock_step tpge stk2 f2 sp rs2 m2 ibf2.(entry) t s2
    /\ match_states pge s1 s2.
Proof.
  exploit match_sexec_ok; eauto. 
  unfold match_sexec. 
  intros (ibf2 & PC' & SYMBS).
  exploit SYMBS; eauto.
  intros (st1 & TR_SFV_SIS & SSTATE_SIMU).
  exploit match_sexec_correct; repeat (eauto; simpl).
  intros (s2 & STEP2 & MS).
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
    simplify_someHyps. intros PC GLUEINV.
    exploit iblock_step_simulation; eauto.
    intros (ibf' & s2 & PC2 & STEP2 & MS2). 
    eexists; split; eauto.
  - (* function internal *)
    exploit (Memory.Mem.alloc_extends m m2 0 (fn_stacksize f) stk m' 0 (fn_stacksize f));
    eauto; try lia. intros (m2' & ALLOC' & MEMS'); eauto.
    inversion TRANSF as [xf tf MF |]; subst.
    eexists; split.
    + econstructor. erewrite <- preserv_fnstacksize; eauto.
    + exploit trivial_glueinv_entrypoint; eauto.
      erewrite preserv_fnparams; eauto.
      erewrite preserv_entrypoint; eauto.
      intros (gi & GLUEINV & MATCHGI).
      econstructor; eauto.
      eapply only_liveness_match_gi; eauto.
  - (* function external *)
    eapply external_call_mem_extends in EXTCALL; eauto.
    2: instantiate (1:=args); apply lessdef_list_refl.
    destruct EXTCALL as (vres' & m2' & EXTCALL' & LD & MEMS' & MEMU).
    inv TRANSF. eexists; split; econstructor; eauto.
    eapply external_call_symbols_preserved; eauto. apply senv_preserved.
    admit. (* TODO? *)
  - (* return *)
    inv STACKS. destruct b1 as [res' f' sp' pc' rs'].
    eexists; split.
    + econstructor.
    + inv H1. econstructor; eauto.
Admitted.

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
