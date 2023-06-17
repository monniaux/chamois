
Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
Require Import AST Linking.
Require Import Memory Registers Op RTL Maps.

Require Import Globalenvs Values.
Require Import Linking Values Memory Globalenvs Events Smallstep.
Require Import Registers Op RTL.
Require Import Canary.


Definition match_prog (p tp: RTL.program) :=
  match_program (fun ctx f tf => tf = transf_fundef f) eq p tp.

Lemma transf_program_match:
  forall p, match_prog p (transf_program p).
Proof.
  intros. eapply match_transform_program; eauto.
Qed.

Section PRESERVATION.

Variables prog tprog: program.
Hypothesis TRANSL: match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

Lemma functions_translated:
  forall v f,
  Genv.find_funct ge v = Some f ->
  Genv.find_funct tge v = Some (transf_fundef f).
Proof (Genv.find_funct_transf TRANSL).

Lemma function_ptr_translated:
  forall v f,
  Genv.find_funct_ptr ge v = Some f ->
  Genv.find_funct_ptr tge v = Some (transf_fundef f).
Proof (Genv.find_funct_ptr_transf TRANSL).

Lemma symbols_preserved:
  forall id,
  Genv.find_symbol tge id = Genv.find_symbol ge id.
Proof (Genv.find_symbol_transf TRANSL).

Lemma senv_preserved:
  Senv.equiv ge tge.
Proof (Genv.senv_transf TRANSL).

Lemma sig_preserved:
  forall f, funsig (transf_fundef f) = funsig f.
Proof.
  destruct f; reflexivity.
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

Lemma transf_code:
  forall f pc i,
  f.(fn_code)!pc = Some i ->
  (transf_function f).(fn_code)!pc = Some i.
Proof.
  intros. unfold transf_function. assumption.
Qed.

Definition match_regs (fn : function) (rs rs' : regset) :=
  forall r, (r <= RTL.max_reg_function fn)%positive -> Val.lessdef (rs#r) (rs'#r).

Lemma match_regs_params:
  forall params f args args'
         (LESSDEF : Val.lessdef_list args args')
         (ALL : List.Forall (fun x => (x <= max_reg_function f)%positive) params),
         match_regs f (init_regs args params)
                    (init_regs args' params).
Proof.
  induction params; intros. { constructor. }
  cbn. inv LESSDEF; unfold match_regs in *; intros.
  { constructor. }
  inv ALL.
  destruct (peq a r).
  { subst a. repeat rewrite Regmap.gss. assumption. }
  repeat rewrite Regmap.gso by congruence.
  apply IHparams with (f:=f); trivial.
Qed.

Inductive match_frames: RTL.stackframe -> RTL.stackframe -> Prop :=
| match_frames_intro:
  forall res f sp pc rs rs' (REGS : match_regs f rs rs')
         (REG_OK : (res <= max_reg_function f)%positive),
      match_frames (Stackframe res f (Vptr sp Ptrofs.zero) pc rs)
                   (Stackframe res (transf_function f) (Vptr sp Ptrofs.zero) pc rs').

Inductive match_states: RTL.state -> RTL.state -> Prop :=
| match_regular_states: forall stk stk' f sp pc rs rs' m m'
        (REGS : match_regs f rs rs')
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk'),
      match_states (State stk f (Vptr sp Ptrofs.zero) pc rs m)
                   (State stk' (transf_function f) (Vptr sp Ptrofs.zero) pc rs' m')
  | match_callstates: forall stk stk' f args args' m m'
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk')
        (ARGS : Val.lessdef_list args args'),
      match_states (Callstate stk f args m)
                   (Callstate stk' (transf_fundef f) args' m')
  | match_returnstates: forall stk stk' v v' m m'
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk')
        (RES: Val.lessdef v v'),
      match_states (Returnstate stk v m)
                   (Returnstate stk' v' m').

Lemma match_regs_args : forall args f rs rs'
    (MATCH_REGS : match_regs f rs rs')
    (ARGS_OK : forall r, In r args -> (r <= (max_reg_function f))%positive),
    Val.lessdef_list (rs ## args) (rs' ## args).
Proof.
  unfold match_regs. induction args; intros; cbn; constructor.
  - apply MATCH_REGS. apply ARGS_OK. left. reflexivity.
  - apply IHargs with (f:=f). apply MATCH_REGS.
    intros. apply ARGS_OK. right. assumption.
Qed.
      
Lemma match_regs_assign :
  forall f rs rs' res v v' 
         (RES_OK : (res <= (max_reg_function f))%positive)
         (MATCH_REGS : match_regs f rs rs')
         (INJECT : Val.lessdef v v'),                        
    match_regs f (rs # res <- v) (rs' # res <- v').
Proof.
  unfold match_regs. intros.
  destruct (peq r res).
  { subst r. repeat rewrite Regmap.gss. assumption. }
  repeat rewrite Regmap.gso by congruence.
  auto.
Qed.

Lemma canary_size_nonneg: forall f, 0 <= canary_size f.
Proof.
  unfold canary_size. intros.
  destruct canary_needed. 2: lia.
  destruct canary64; lia.
Qed.

Lemma step_simulation:
  forall s1 t s2 (STEP : step ge s1 t s2)
  s1' (MS: match_states s1 s1'),
  exists s2', plus step tge s1' t s2' /\ match_states s2 s2'.
Proof.
  intros. inv STEP; inv MS.

  (* Inop *)
  - eexists. split.
    + apply plus_one. apply exec_Inop.
      apply transf_code; eassumption.
    + constructor; auto.
  
  (* Iop *)
  - assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption. exact IN. }
    destruct (eval_operation_lessdef _ _ _ ARGS_LESSDEF MEM H0) as
      (v' & EVAL' & RES_LESSDEF).
    eexists. split.
    + apply plus_one.
      apply exec_Iop with (op := op) (args := args).
      apply transf_code; eassumption.
      rewrite eval_operation_preserved with (ge1 := ge) by apply symbols_preserved.
      exact EVAL'.
    + constructor; trivial.
      apply match_regs_assign; trivial.
      eapply max_reg_function_def. eassumption. reflexivity.

  (* Iload *)
  - rename stk' into s'.
    assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption. exact IN. }
    inv H0.
    + destruct (eval_addressing_lessdef _ _ _ ARGS_LESSDEF EVAL) as
        (a' & EVAL' & ADDR_LESSDEF).
      destruct (Mem.loadv_extends _ _ _ _ _ _ MEM LOAD ADDR_LESSDEF)
             as (v' & LOAD' & LOAD_LESSDEF).
      eexists. split.
      * apply plus_one.
        apply exec_Iload with (trap:=trap) (chunk:=chunk) (addr:=addr) (args:=args).
        apply transf_code; eassumption.
        eapply has_loaded_normal.
        -- rewrite eval_addressing_preserved with (ge1 := ge) by apply symbols_preserved.
           eassumption.
        -- eassumption.
      * constructor; trivial.
        apply match_regs_assign; trivial.
        eapply max_reg_function_def. eassumption. reflexivity.
        
    + destruct (eval_addressing tge (Vptr sp0 Ptrofs.zero) addr rs' ## args) as [a' | ] eqn:ADDR'.
      * destruct (Mem.loadv chunk m' a') as [v' | ] eqn:LOAD'.
        -- eexists. split.
           ++ apply plus_one.
              apply exec_Iload with (trap:=NOTRAP) (chunk:=chunk) (addr:=addr) (args:=args).
              apply transf_code; eassumption.
              apply has_loaded_normal with (a:=a'). assumption.
              eassumption.
           ++ constructor; trivial.
              apply match_regs_assign; trivial.
              eapply max_reg_function_def. eassumption. reflexivity.
        -- eexists. split.
           ++ apply plus_one.
              apply exec_Iload with (trap:=NOTRAP) (chunk:=chunk) (addr:=addr) (args:=args).
              apply transf_code; eassumption.
              apply has_loaded_default.
              ** intros a'2 ADDR'2. congruence.
              ** reflexivity.
           ++ constructor; trivial.
              apply match_regs_assign; trivial.
              eapply max_reg_function_def. eassumption. reflexivity.
              
      * eexists. split.
        -- apply plus_one.
           apply exec_Iload with (trap:=NOTRAP) (chunk:=chunk) (addr:=addr) (args:=args).
           apply transf_code; eassumption.
           apply has_loaded_default.
           { intros a' ADDR'2. congruence. }
           reflexivity.
        -- constructor; trivial.
           apply match_regs_assign; trivial.
           eapply max_reg_function_def. eassumption. reflexivity.
           
  (* Istore *)
  - rename H0 into ADDR.
    rename H1 into STORE.
    rename m' into m2.
    rename m'0 into m'.
    assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption.
      cbn. right. assumption. }
    destruct (eval_addressing_lessdef _ _ _ ARGS_LESSDEF ADDR) as
      (a' & ADDR' & ADDR_LESSDEF).
    assert (SRC_LESSDEF : Val.lessdef rs # src rs' # src).
    { apply REGS.
      eapply max_reg_function_use. eassumption.
      left. reflexivity. }
    destruct (Mem.storev_extends _ _ _ _ _ _ _ _ MEM STORE ADDR_LESSDEF SRC_LESSDEF) as (m2' & STORE' & EXTENDS').
    eexists. split.
    + apply plus_one.
      apply exec_Istore with (chunk:=chunk) (addr:=addr) (args:=args) (src:=src) (a:=a').
      apply transf_code; eassumption.
      rewrite eval_addressing_preserved with (ge1 := ge) by apply symbols_preserved.
      assumption. eassumption.
    + constructor; trivial.
      
  (* Icall *)
  - assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption.
      cbn. destruct ros ; [right ; assumption | assumption]. }
    eexists. split.
    + apply plus_one.
      apply exec_Icall with (sig:=(funsig fd)) (ros:=ros).
      3: apply sig_preserved.
      apply transf_code; eassumption.
      destruct ros; cbn in *.
      * apply functions_translated.
        assert (REG_OK : (r <= max_reg_function f)%positive).
        { eapply max_reg_function_use. eassumption. cbn.
          left. reflexivity. }
        destruct (Genv.find_funct_inv _ _ H0) as (b & PTR).
        pose proof (REGS r REG_OK) as LESSDEF.
        rewrite PTR in LESSDEF. rewrite PTR in H0.
        inv LESSDEF. assumption.
      * rewrite symbols_preserved.
        destruct (Genv.find_symbol ge i). 2: discriminate.
        apply function_ptr_translated. exact H0.
    + apply match_callstates; trivial.
      constructor. 2: assumption.
      constructor; trivial.
      eapply max_reg_function_def. eassumption. reflexivity.

  (* Itailcall *)
  - admit.

  (* Ibuiltin *)
  - admit.

  (* Icond *)
  - rename H0 into COND.
    assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption.
      cbn. assumption. }
    exists (State stk' (transf_function f) (Vptr sp0 Ptrofs.zero) (if b then ifso else ifnot) rs' m'). split.
    + apply plus_one.
      apply exec_Icond with (cond:=cond) (args:=args) (ifso:=ifso) (ifnot:=ifnot) (predb:=predb) (b:=b).
      apply transf_code; eassumption.
      apply (eval_condition_lessdef _ ARGS_LESSDEF MEM COND).
      reflexivity.
    + constructor; trivial.
      
  (* Ijumptable *) 
  - eexists. split.
    + apply plus_one.
      apply exec_Ijumptable with (arg:=arg) (tbl:=tbl) (n:=n).
      apply transf_code; eassumption.
      assert (arg <= max_reg_function f)%positive as REG_OK.
      { eapply max_reg_function_use. eassumption. constructor. reflexivity. }
      pose proof (REGS arg REG_OK) as LESSDEF.
      rewrite H0 in LESSDEF.
      inv LESSDEF. reflexivity.
      eassumption.
    + constructor; trivial.

  (* Ireturn *)
  - rename m' into m2. rename m'0 into m'. rename stk' into s'.
    rename H0 into FREE.
    admit.
    
  (* internal call *)
  - rename m' into m2. rename m'0 into m'. rename stk' into s'.
    rename H into ALLOC.
    assert (LO : 0 <= 0) by lia.
    assert (HI: fn_stacksize f <= fn_stacksize (transf_function f)).
    { cbn. pose proof (canary_size_nonneg f). lia. }
    destruct (Mem.alloc_extends _ _ _ _ _ _ _ _ MEM ALLOC LO HI) as (m2' & ALLOC' & EXTENDS').
    eexists. split.
    + apply plus_one. apply exec_function_internal.
      eassumption.
    + cbn. apply match_regular_states; trivial.
      apply match_regs_params. assumption.
      apply Forall_forall. intros.
      apply max_reg_function_params. assumption.

  (* external call *)
  - rename m' into m2. rename m'0 into m'.
    destruct (external_call_mem_extends _ _ _ _ _ H MEM ARGS) as (v' & m2' & CALL' & LESSDEF2 & EXTENDS2 & UNCHANGED).
    eexists. split.
    + apply plus_one. apply exec_function_external.
      apply external_call_symbols_preserved with (ge1:=ge).
      apply senv_preserved.
      exact CALL'.
    + constructor; trivial.
      
  (* return *)
  - inv STACKS. inv H1. eexists. split.
    + apply plus_one. constructor.
    + constructor; trivial.
      apply match_regs_assign; trivial.
Admitted.

End PRESERVATION.
