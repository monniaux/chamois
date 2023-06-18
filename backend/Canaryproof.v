
Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.
Require Import AST Linking.
Require Import Memory Registers Op RTL Maps.

Require Import Globalenvs Values.
Require Import Linking Values Memory Globalenvs Events Smallstep.
Require Import Registers Op RTL.
Require Import Canary.
Require Tailrecproof.

Lemma canary_size_0_if_incorrect_size: forall f,
    f.(fn_stacksize) < 0 -> canary_size f = 0.
Proof.
  unfold canary_size, canary_needed. intros.
  destruct (zle 0 f.(fn_stacksize)); cbn; lia.
Qed.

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
  (forall r, (r <= RTL.max_reg_function fn)%positive -> Val.lessdef (rs#r) (rs'#r) ) /\(
  forall r, (RTL.max_reg_function fn < r)%positive -> rs#r = Vundef).

Lemma match_regs_params:
  forall f params args args'
         (LESSDEF : Val.lessdef_list args args')
         (ALL : List.Forall (fun x => (x <= max_reg_function f)%positive) params),
         match_regs f (init_regs args params)
                    (init_regs args' params).
Proof.
  induction params; intros.
  { split. constructor. intros. constructor. }
  cbn. inv LESSDEF; unfold match_regs in *; intros.
  { split. constructor. intros. apply Regmap.gi. }
  inv ALL.
  destruct (IHparams _ _ H0 H4) as (IHparams1 & IHparams2).
  split; intros.
  - destruct (peq a r).
    { subst a. repeat rewrite Regmap.gss. assumption.
    }
    repeat rewrite Regmap.gso by congruence.
    apply IHparams1; trivial.
  - rewrite Regmap.gso by lia.
    apply IHparams2; trivial.
Qed.

Definition canary_perm m f sp :=
  Mem.range_perm m sp (f.(fn_stacksize)) (f.(fn_stacksize) + (canary_size f))
                 Cur Freeable.

Definition f_out_of_bounds m f sp :=
  forall ofs (BEYOND : f.(fn_stacksize) <= ofs),
    loc_out_of_bounds m sp ofs.

Inductive frame_canary_perm: block -> mem -> mem -> RTL.stackframe -> Prop :=
  | frame_canary_perm_intro:
    forall bound m m' res f sp pc rs
           (VALID_SP: Plt sp bound)
           (OOB : f_out_of_bounds m f sp)
           (CANARY_PERM : canary_perm m' f sp),
    frame_canary_perm bound m m' (Stackframe res f (Vptr sp Ptrofs.zero) pc rs).

Inductive match_frames: RTL.stackframe -> RTL.stackframe -> Prop :=
| match_frames_intro:
  forall res f sp pc rs rs' (REGS : match_regs f rs rs')
         (REG_OK : (res <= max_reg_function f)%positive),
      match_frames (Stackframe res f (Vptr sp Ptrofs.zero) pc rs)
                   (Stackframe res (transf_function f) (Vptr sp Ptrofs.zero) pc rs').

Inductive match_states: RTL.state -> RTL.state -> Prop :=
| match_regular_states: forall stk stk' f sp pc rs rs' m m'
        (VALID_SP: Mem.valid_block m sp)
        (UBOUND_STACK: Tailrecproof.ubound_stack sp stk)                       
        (CANARY_PERM : canary_perm m' f sp)
        (OUT_OF_BOUNDS : f_out_of_bounds m f sp)                       
        (REGS : match_regs f rs rs')
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk')
        (STACK_CANARY_PERM: Forall (frame_canary_perm sp m m') stk),
      match_states (State stk f (Vptr sp Ptrofs.zero) pc rs m)
                   (State stk' (transf_function f) (Vptr sp Ptrofs.zero) pc rs' m')
  | match_callstates: forall stk stk' f args args' m m'
        (UBOUND_STACK: Tailrecproof.ubound_stack (Mem.nextblock m) stk)                       
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk')
        (STACK_CANARY_PERM: Forall (frame_canary_perm (Mem.nextblock m) m m') stk)
        (ARGS : Val.lessdef_list args args'),
      match_states (Callstate stk f args m)
                   (Callstate stk' (transf_fundef f) args' m')
  | match_returnstates: forall stk stk' v v' m m'
        (UBOUND_STACK: Tailrecproof.ubound_stack (Mem.nextblock m) stk)                       
        (MEM: Mem.extends m m')                       
        (STACKS: list_forall2 match_frames stk stk')
        (STACK_CANARY_PERM: Forall (frame_canary_perm (Mem.nextblock m) m m') stk)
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
  destruct MATCH_REGS as (REGS1 & REGS2).
  split; intros.
  - destruct (peq r res).
    { subst r. repeat rewrite Regmap.gss. assumption. }
    repeat rewrite Regmap.gso by congruence.
    auto.
  - rewrite Regmap.gso by lia. auto.
Qed.

Lemma canary_size_nonneg: forall f, 0 <= canary_size f.
Proof.
  unfold canary_size. intros.
  destruct canary_needed. 2: lia.
  destruct canary64; lia.
Qed.

Lemma canary_perm_store: forall m1 m2 f sp0 chunk a v
  (CANARY_PERM : canary_perm m1 f sp0)
  (STORE : Mem.storev chunk m1 a v = Some m2),
    canary_perm m2 f sp0.
Proof.
  unfold canary_perm, Mem.storev. intros.
  destruct a; try discriminate.
  intros ofs RANGE.
  eapply Mem.perm_store_1. eassumption.
  apply CANARY_PERM. assumption.
Qed.

Lemma f_out_of_bounds_store: forall m1 m2 f sp0 chunk a v
  (CANARY_PERM : f_out_of_bounds m1 f sp0)
  (STORE : Mem.storev chunk m1 a v = Some m2),
    f_out_of_bounds m2 f sp0.
Proof.
  unfold f_out_of_bounds, Mem.storev. intros.
  destruct a; try discriminate.
  unfold loc_out_of_bounds in *. intro PERM.
  apply Mem.perm_store_2 with (m1:=m1) (chunk:=chunk) (b:=b) (ofs:=Ptrofs.unsigned i) (v := v) in PERM.
  pose proof (CANARY_PERM ofs BEYOND).
  contradiction.
  assumption.
Qed.

Lemma frame_canary_perm_store:
  forall bound m1 m2 m1' m2' frame chunk a v a' v'
         (CANARY_PERM : frame_canary_perm bound m1 m1' frame)
         (STORE : Mem.storev chunk m1 a v = Some m2)
         (STORE' : Mem.storev chunk m1' a' v' = Some m2'),
    frame_canary_perm bound m2 m2' frame.
Proof.
  intros. inv CANARY_PERM. constructor.
  - assumption.
  - eapply f_out_of_bounds_store; eassumption.
  - eapply canary_perm_store; eassumption.
Qed.

Lemma frame_canary_perm_advance:
  forall bound1 bound2 m m' frame
    (LE : Ple bound1 bound2)
    (PERM : frame_canary_perm bound1 m m' frame),
    frame_canary_perm bound2 m m' frame.
Proof.
  intros. inv PERM. constructor; trivial.
  unfold Ple, Plt in *. lia.
Qed.

Lemma mem_storev_valid_block_1:
  forall m m2 chunk a v sp,
    Mem.valid_block m sp ->
    Mem.storev chunk m a v = Some m2 ->
    Mem.valid_block m2 sp.
Proof.
  intros.
  destruct a; cbn in *; try discriminate.
  eapply Mem.store_valid_block_1; eassumption.
Qed.

Lemma free_with_canary:
  forall m m' m2 stk f
         (FREE : Mem.free m stk 0 (fn_stacksize f) = Some m2)
         (MEM : Mem.extends m m')
         (OUT_OF_BOUNDS : f_out_of_bounds m f stk)
         (CANARY_PERM : canary_perm m' f stk),
    exists m2',
      Mem.free m' stk 0 (fn_stacksize (transf_function f)) = Some m2' /\
        (Mem.extends m2 m2').
Proof.
  intros.
  assert(RANGE_PERM' : Mem.range_perm m' stk 0 (fn_stacksize (transf_function f)) Cur Freeable).
  { pose proof (Mem.free_range_perm _ _ _ _ _ FREE) as RANGE_PERM.
    intros ofs RANGE.
    assert (ofs < fn_stacksize f \/ ofs >= fn_stacksize f) as ZZ by lia.
    destruct ZZ.
    - apply Mem.perm_extends with (m1 := m). assumption.
      apply RANGE_PERM. lia.
    - unfold canary_perm in CANARY_PERM.
      apply CANARY_PERM. cbn in RANGE. lia.
  }
  destruct (Mem.range_perm_free _ _ _ _ RANGE_PERM') as (m2' & FREE').
  exists m2'. split. assumption.
  eapply Mem.free_right_extends. 2: eassumption.
  { eapply Mem.extends_extends_compose. 2: eassumption.
    eapply Mem.free_left_extends.
    apply Mem.extends_refl. eassumption. }
  intros.
  assert (ofs < fn_stacksize f \/ fn_stacksize f <= ofs) as ZZ by lia.
  destruct ZZ as [BELOW | ABOVE].
  - assert (0 <= ofs < fn_stacksize f) as RANGE by lia.
    apply (Mem.perm_free_2 _ _ _ _ _ FREE _ k p RANGE). assumption.
  - unfold f_out_of_bounds in *.
    pose proof (OUT_OF_BOUNDS ofs ABOVE) as OOB.
    unfold loc_out_of_bounds in OOB. apply OOB.
    pose proof (Mem.perm_free_3 _ _ _ _ _ FREE _ _ _ _ H).
    apply Mem.perm_max with (k:=k).
    apply Mem.perm_implies with (p1:=p). assumption.
    constructor.
Qed.

Lemma f_out_of_bounds_free: forall m m2 f sp b lo hi
  (OOB : f_out_of_bounds m f sp)
  (FREE: Mem.free m b lo hi = Some m2),         
    f_out_of_bounds m2 f sp.
Proof.
  unfold f_out_of_bounds, loc_out_of_bounds. intros.
  pose proof (OOB ofs BEYOND) as PERM.
  intro PERM2. apply PERM.
  eapply Mem.perm_free_3; eassumption.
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
      * eapply mem_storev_valid_block_1; eassumption.
      * eapply canary_perm_store; eassumption.
      * eapply f_out_of_bounds_store; eassumption. 
      * eapply Forall_impl.
        intros. eapply frame_canary_perm_store; eassumption.
        eassumption.
        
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
        destruct REGS as (REGS1 & REGS2).
        pose proof (REGS1 r REG_OK) as LESSDEF.
        rewrite PTR in LESSDEF. rewrite PTR in H0.
        inv LESSDEF. assumption.
      * rewrite symbols_preserved.
        destruct (Genv.find_symbol ge i). 2: discriminate.
        apply function_ptr_translated. exact H0.
    + apply match_callstates; trivial.
      * constructor. exact VALID_SP. assumption.
      * constructor. 2: assumption.
        constructor; trivial.
        eapply max_reg_function_def. eassumption. reflexivity.
      * constructor. 
        constructor; assumption.
        eapply Forall_impl. 2: eassumption.
        intros.
        eapply frame_canary_perm_advance. 2: eassumption.
        unfold Mem.valid_block, Plt, Ple in *. lia.
        
  (* Itailcall *)
  - rename m' into m2. rename m'0 into m'. rename stk' into s'.
    rename H2 into FREE.
    destruct (free_with_canary _ _ _ _ _ FREE MEM OUT_OF_BOUNDS CANARY_PERM) as (m2' & FREE' & EXTENDS2).
    assert (ARGS_LESSDEF : Val.lessdef_list (rs ## args) (rs' ## args)).
    { apply match_regs_args with (f := f). assumption.
      intros r IN. eapply max_reg_function_use. eassumption.
      cbn. destruct ros ; [right ; assumption | assumption]. }
    eexists. split.
    + apply plus_one. apply exec_Itailcall with (sig:=(funsig fd)) (ros:=ros).
      3: apply sig_preserved.
      * apply transf_code; eassumption.
      * destruct ros; cbn in *.
        -- apply functions_translated.
           assert (REG_OK : (r <= max_reg_function f)%positive).
           { eapply max_reg_function_use. eassumption. cbn.
             left. reflexivity. }
           destruct (Genv.find_funct_inv _ _ H0) as (b & PTR).
           destruct REGS as (REGS1 & REGS2).
           pose proof (REGS1 r REG_OK) as LESSDEF.
           rewrite PTR in LESSDEF. rewrite PTR in H0.
           inv LESSDEF. assumption.
        -- rewrite symbols_preserved.
           destruct (Genv.find_symbol ge i). 2: discriminate.
           apply function_ptr_translated. exact H0.
      * eassumption.
    + constructor; trivial.
      * eapply Tailrecproof.ubound_stack_advance. 2: eassumption.
        erewrite Mem.nextblock_free. 2: eassumption.
        unfold Mem.valid_block, Ple, Plt in *. lia.
      * eapply Forall_impl. 2: exact STACK_CANARY_PERM.
        intros a PERM. inv PERM. constructor.
        -- erewrite Mem.nextblock_free with (m1:=m) by eassumption.
           unfold Mem.valid_block, Plt, Ple in *. lia.
        -- eapply f_out_of_bounds_free; eassumption.
        -- unfold canary_perm in *. intros ofs RANGE.
           eapply Mem.perm_free_1. eassumption. left.
           unfold Plt in *. lia.
           apply CANARY_PERM0. assumption.
        
  (* Ibuiltin *)
  - rename m' into m2. rename m'0 into m'.
    rename H0 into ARGS. rename H1 into CALL.
    assert (forall r, Val.lessdef rs#r rs'#r) as LESSDEF_REGS.
    { destruct REGS as (REGS1 & REGS2). intro r.
      assert (r <= max_reg_function f \/ max_reg_function f < r)%positive as ZZ by lia.
      destruct ZZ as [BELOW | ABOVE].
      - apply REGS1. trivial.
      - rewrite REGS2 by trivial. constructor. }
    destruct (eval_builtin_args_lessdef _ LESSDEF_REGS MEM ARGS)
             as (vargs' & ARGS' & LESSDEF_ARGS).
    destruct (external_call_mem_extends ef _ _ _ _ CALL MEM LESSDEF_ARGS) as
      (vres' & m2' & CALL' & LESSDEF_RES & EXTENDS2 & UNCHANGED).
    eexists. split.
    + apply plus_one.
      apply exec_Ibuiltin with (ef:=ef) (args:=args) (vargs:=vargs').
      * apply transf_code; eassumption.
      * apply eval_builtin_args_preserved with (ge1:=ge).
        -- apply symbols_preserved.
        -- assumption.
      * apply external_call_symbols_preserved with (ge1:=ge).
        { apply senv_preserved. }
        eassumption.
    + constructor; trivial.
      * pose proof (external_call_nextblock _ _ _ _ _ _ _ CALL).
        unfold Mem.valid_block, Ple, Plt in *. lia.
      * destruct UNCHANGED.
        unfold canary_perm in *.
        intros ofs RANGE.
        apply unchanged_on_perm.
        -- apply OUT_OF_BOUNDS. lia.
        -- erewrite <- Mem.valid_block_extends; eassumption.
        -- apply CANARY_PERM ; assumption.
      * unfold f_out_of_bounds in *.
        intros ofs RANGE.
        unfold loc_out_of_bounds in *.
        intro PERM2. apply (OUT_OF_BOUNDS ofs RANGE).
        eapply external_call_max_perm. exact CALL.
        assumption. assumption.
      * (* regmap_setres *)
        split; intros.
        -- apply set_res_lessdef. assumption.
           exact LESSDEF_REGS.
        -- pose proof (max_reg_function_def f pc _ r H) as REMAIN.
           destruct REGS as (REGS1 & REGS2).
           destruct res; cbn in *.
           { destruct (peq x r).
              - subst. unfold Ple in *.
                pose proof (REMAIN (eq_refl (Some r))). lia.
              - rewrite Regmap.gso by congruence.
                apply REGS2; assumption.
           }
           all: apply REGS2; assumption.

      * eapply Forall_impl. 2: eassumption.
        intros. inv H0. constructor. assumption.
        -- unfold f_out_of_bounds in *.
           intros ofs RANGE.
           unfold loc_out_of_bounds in *.
           intro PERM2. apply (OOB ofs RANGE).
           eapply external_call_max_perm. exact CALL.
           2: assumption.
           unfold Mem.valid_block, Plt, Ple in *. lia.
        -- unfold canary_perm in *.
           intros ofs RANGE.
           destruct UNCHANGED.
           apply unchanged_on_perm.
           ++ apply OOB. lia.
           ++ rewrite <- Mem.valid_block_extends.
              2: eassumption.
              unfold Mem.valid_block, Plt, Ple in *. lia.
           ++ exact (CANARY_PERM0 ofs RANGE).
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
      destruct REGS as (REGS1 & REGS2).
      pose proof (REGS1 arg REG_OK) as LESSDEF.
      rewrite H0 in LESSDEF.
      inv LESSDEF. reflexivity.
      eassumption.
    + constructor; trivial.

  (* Ireturn *)
  - rename m' into m2. rename m'0 into m'. rename stk' into s'.
    rename H0 into FREE.
    destruct (free_with_canary _ _ _ _ _ FREE MEM OUT_OF_BOUNDS CANARY_PERM) as (m2' & FREE' & EXTENDS2).
    eexists. split.
    + apply plus_one. apply exec_Ireturn.
      apply transf_code; eassumption.
      eassumption.
    + constructor; trivial.
      * rewrite Mem.nextblock_free with (m1:=m) (bf:=stk) (lo:=0) (hi:=fn_stacksize f) by assumption.
        unfold Mem.valid_block in *.
        eapply Tailrecproof.ubound_stack_advance. 2: eassumption.
        unfold Ple, Plt in *. lia.
      * eapply Forall_impl. 2: exact STACK_CANARY_PERM.
        intros a PERM. inv PERM. constructor.
        -- erewrite Mem.nextblock_free with (m1:=m) by eassumption.
           unfold Mem.valid_block, Plt, Ple in *. lia.
        -- eapply f_out_of_bounds_free; eassumption.
        -- unfold canary_perm in *. intros ofs RANGE.
           eapply Mem.perm_free_1. eassumption. left.
           unfold Plt in *. lia.
           apply CANARY_PERM0. assumption.
      * destruct or; cbn. 2: constructor.
        destruct REGS as (REGS1 & REGS2).
        apply (REGS1 r).
        eapply max_reg_function_use. eassumption. constructor. reflexivity.
        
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
    + cbn.
      apply match_regular_states; trivial.
      * eapply Mem.valid_new_block; eassumption.
      * eapply Tailrecproof.ubound_stack_advance. 2: eassumption.
        erewrite <- Mem.alloc_result. 2: exact ALLOC.
        unfold Ple. lia.
      * unfold canary_perm. intros ofs RANGE.
        eapply Mem.perm_alloc_2. exact ALLOC'.
        cbn.
        assert (f.(fn_stacksize) < 0 \/ f.(fn_stacksize) >= 0) as ZZ by lia.
        destruct ZZ.
        { rewrite canary_size_0_if_incorrect_size in RANGE by assumption.
          lia. }
        lia.
      * unfold f_out_of_bounds. intros ofs RANGE.
        unfold loc_out_of_bounds. intro PERM.
        pose proof (Mem.perm_alloc_3 _ _ _ _ _ ALLOC _ _ _ PERM).
        lia.
      * apply match_regs_params. assumption.
        apply Forall_forall. intros.
        apply max_reg_function_params. assumption.
      * eapply Forall_impl. 2: exact STACK_CANARY_PERM.
        intros a PERM. inv PERM. constructor.
        -- erewrite Mem.alloc_result by eassumption.
           fold (Mem.valid_block m' sp).
           rewrite <- Mem.valid_block_extends. 2: eassumption.
           exact VALID_SP.
        -- unfold f_out_of_bounds in *. intros ofs RANGE.
           unfold loc_out_of_bounds in *. intro PERM.
           pose proof (OOB ofs RANGE) as NOT_PERM. apply NOT_PERM.
           eapply Mem.perm_alloc_4. exact ALLOC. assumption.
           pose proof (Mem.alloc_result _ _ _ _ _ ALLOC). subst stk.
           unfold Mem.valid_block, Plt in *. lia.
        -- unfold canary_perm in *. intros ofs RANGE.
           eapply Mem.perm_alloc_1. exact ALLOC'.
           apply CANARY_PERM. assumption.
       
  (* external call *)
  - rename m' into m2. rename m'0 into m'.
    destruct (external_call_mem_extends _ _ _ _ _ H MEM ARGS) as (v' & m2' & CALL' & LESSDEF2 & EXTENDS2 & UNCHANGED).
    eexists. split.
    + apply plus_one. apply exec_function_external.
      apply external_call_symbols_preserved with (ge1:=ge).
      apply senv_preserved.
      exact CALL'.
    + constructor; trivial.
      * eapply Tailrecproof.ubound_stack_advance. 2: eassumption.
        eapply external_call_nextblock. eassumption.
      * eapply Forall_impl. 2: exact STACK_CANARY_PERM.
        intros a PERM. inv PERM.
        constructor.
        -- unfold Mem.valid_block in *.
           pose proof (external_call_nextblock _ _ _ _ _ _ _ H).
           unfold Ple, Plt in *. lia.
        -- unfold f_out_of_bounds in *. intros ofs RANGE.
           pose proof (OOB ofs RANGE) as OOB'.
           unfold loc_out_of_bounds in *. intro ZZ. apply OOB'.
           eapply external_call_max_perm; eassumption.
        -- unfold canary_perm in *. intros ofs RANGE.
           eapply Mem.perm_unchanged_on. exact UNCHANGED.
           2: (apply CANARY_PERM; assumption).
           unfold f_out_of_bounds in OOB. apply OOB. lia.
         
  (* return *)
  - inv STACKS. inv H1. inv UBOUND_STACK. eexists. split.
    + apply plus_one. constructor.
    + inv STACK_CANARY_PERM; inv H1.
      constructor; trivial.
      apply match_regs_assign; trivial.
Admitted.

End PRESERVATION.
