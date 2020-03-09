Require Import Coqlib Maps AST Integers Values Memory Events Globalenvs Smallstep.
Require Import Op Machregs Locations Stacklayout Conventions.
Require Import Mach Machblock OptionMonad.


(** Registers and States *)

Inductive preg: Type :=
  | PC: preg (* program counter *)
  | RA: preg (* return-address *)
  | SP: preg (* stack-pointer *)
  | preg_of: mreg -> preg.
Coercion preg_of: mreg >-> preg.

Lemma preg_eq: forall (x y: preg), {x=y} + {x<>y}.
Proof.
 decide equality.
 apply mreg_eq.
Defined.

Module PregEq.
  Definition t := preg.
  Definition eq := preg_eq.
End PregEq.

Module Pregmap := EMap(PregEq).

Definition regset := Pregmap.t val.

(* Declare Scope asm. *)
Notation "a # b" := (a b) (at level 1, only parsing) : asm.
Notation "a # b <- c" := (Pregmap.set b c a) (at level 1, b at next level) : asm.


Definition to_Machrs (rs: regset): Mach.regset :=
 fun (r:mreg) => rs r.
Coercion to_Machrs: regset >-> Mach.regset.

Definition set_from_Machrs (mrs: Mach.regset) (rs: regset): regset :=
 fun (r:preg) => 
   match r with 
   | preg_of mr => mrs mr
   | _ => rs r
   end.

Local Open Scope option_monad_scope.
Local Open Scope asm.

Record state: Type := State { _rs: regset; _m: mem }.
Definition outcome := option state.
Definition Next rs m: outcome := Some (State rs m).
Definition Stuck: outcome := None.

(* Asm semantic on Mach *)

Section RELSEM.

(** "oracle" stating the successive position (ie offset) of each block in the final assembly function *)
Variable next: function -> Z -> Z.

Inductive is_pos (f: function): Z -> code -> Prop :=
  | First_pos: is_pos f 0 (fn_code f)
  | Next_pos pos b c: is_pos f pos (b::c) -> is_pos f (next f pos) c.

Fixpoint label_pos (f: function) (lbl: label) (pos: Z) (c: code) {struct c} : option Z :=
  match c with
  | nil => None
  | b :: c' =>
    if is_label lbl b then Some pos else label_pos f lbl (next f pos) c'
  end.

Definition goto_label (f: function) (lbl: label) (rs: regset) (m: mem) :=
  SOME pos <- label_pos f lbl 0 (fn_code f) IN
  match rs#PC with
  | Vptr b _ => Next (rs#PC <- (Vptr b (Ptrofs.repr pos))) m
  | _          => Stuck
  end.

Definition next_addr (f: function) (rs: regset): option val :=
  match rs#PC with
  | Vptr b ofs => Some (Vptr b (Ptrofs.repr (next f (Ptrofs.unsigned ofs))))
  | _          => None
  end.

Variable ge:genv.

Inductive basic_step (f: function) (rs: regset) (m:mem): basic_inst -> regset -> mem -> Prop :=
  | exec_MBgetstack:
      forall ofs ty dst v,
      load_stack m (rs#SP) ty ofs = Some v ->
      basic_step f rs m (MBgetstack ofs ty dst) (rs#dst <- v) m
  | exec_MBsetstack:
      forall (src: mreg) ofs ty m' rs',
      store_stack m (rs#SP) ty ofs (rs src) = Some m' ->
      rs' = set_from_Machrs (undef_regs (destroyed_by_setstack ty) rs) rs ->
      basic_step f rs m (MBsetstack src ofs ty) rs' m'
  | exec_MBgetparam:
      forall ofs ty (dst: mreg) v rs' psp,
      load_stack m (rs#SP) Tptr f.(fn_link_ofs) = Some psp ->
      load_stack m psp ty ofs = Some v ->
      rs' = (rs # temp_for_parent_frame <- Vundef # dst <- v) ->
      basic_step f rs m (MBgetparam ofs ty dst) rs' m
  | exec_MBop:
      forall op args v rs' (res: mreg),
      eval_operation ge (rs#SP) op (to_Machrs rs)##args m = Some v ->
      rs' = (set_from_Machrs (undef_regs (destroyed_by_op op) rs) rs)#res <- v ->
      basic_step f rs m (MBop op args res) rs' m
  | exec_MBload:
      forall addr args a v rs' trap chunk (dst: mreg),
      eval_addressing ge (rs#SP) addr (to_Machrs rs)##args = Some a ->
      Mem.loadv chunk m a = Some v ->
      rs' = (set_from_Machrs (undef_regs (destroyed_by_load chunk addr) rs) rs)#dst <- v ->
      basic_step f rs m (MBload trap chunk addr args dst) rs' m
  | exec_MBload_notrap1:
      forall addr args rs' chunk (dst: mreg),
      eval_addressing ge (rs#SP) addr (to_Machrs rs)##args = None ->
      rs' = (set_from_Machrs (undef_regs (destroyed_by_load chunk addr) rs) rs)#dst <- (default_notrap_load_value chunk) ->
      basic_step f rs m (MBload NOTRAP chunk addr args dst) rs' m
  | exec_MBload_notrap2:
      forall addr args a rs' chunk (dst: mreg),
      eval_addressing ge (rs#SP) addr (to_Machrs rs)##args = Some a ->
      Mem.loadv chunk m a = None ->
      rs' = (set_from_Machrs (undef_regs (destroyed_by_load chunk addr) rs) rs)#dst <- (default_notrap_load_value chunk) ->
      basic_step f rs m (MBload NOTRAP chunk addr args dst) rs' m
  | exec_MBstore:
      forall chunk addr args (src: mreg) m' a rs',
      eval_addressing ge (rs#SP) addr (to_Machrs rs)##args = Some a ->
      Mem.storev chunk m a (rs src) = Some m' ->
      rs' = set_from_Machrs (undef_regs (destroyed_by_store chunk addr) rs) rs ->
      basic_step f rs m (MBstore chunk addr args src) rs' m'
  .


Inductive body_step (f: function) : bblock_body -> regset -> mem -> regset -> mem -> Prop :=
   | exec_nil_body rs m:
       body_step f nil rs m rs m
   | exec_cons_body rs m bi p rs' m' rs'' m'':
       basic_step f rs m bi rs' m' ->
       body_step f p rs' m' rs'' m'' ->
       body_step f (bi::p) rs m rs'' m''
   .


Definition find_function_ptr (ros: mreg + ident) (rs: regset) : option val :=
  match ros with
  | inl r => Some (rs#r)
  | inr symb =>
      SOME b <- Genv.find_symbol ge symb IN
      Some (Vptr b Ptrofs.zero)
  end.

Definition exec_epilogue (f: function) (rs: regset) (m: mem) : outcome :=
   SOME sp <- load_stack m rs#SP Tptr f.(fn_link_ofs) IN
   SOME ra <- load_stack m rs#SP Tptr f.(fn_retaddr_ofs) IN
   match rs#SP with
   | Vptr stk ofs =>
     SOME m' <- Mem.free m stk 0 f.(fn_stacksize) IN
     Next (rs#SP <- sp #RA <- ra) m'
   | _ => Stuck
   end.


Inductive cfi_step (f: function): control_flow_inst -> regset -> mem -> trace -> regset -> mem -> Prop :=
  | exec_MBcall sig ros rs m pc:
      find_function_ptr ros rs = Some pc ->
      cfi_step f (MBcall sig ros) rs m E0 ((rs#RA <- (rs#PC))#PC <- pc) m
  | exec_MBreturn rs m rs' m':
      exec_epilogue f rs m = Next rs' m' ->
      cfi_step f MBreturn rs m E0 (rs'#PC <- (rs'#RA)) m'
  | exec_MBgoto lbl rs m rs' m':
      goto_label f lbl rs m = Next rs' m' ->
      cfi_step f (MBgoto lbl) rs m E0 rs' m'.

(* TODO à finir...

  | exec_MBtailcall:
      forall s fb stk soff sig ros c rs m f f' m',
      find_function_ptr ge ros rs = Some f' ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_link_ofs) = Some (parent_sp s) ->
      load_stack m (Vptr stk soff) Tptr f.(fn_retaddr_ofs) = Some (parent_ra s) ->
      Mem.free m stk 0 f.(fn_stacksize) = Some m' ->
      cfi_step (MBtailcall sig ros) (State s fb (Vptr stk soff) c rs m)
        E0 (Callstate s f' rs m')
  | exec_MBbuiltin:
      forall s f sp rs m ef args res b c vargs t vres rs' m',
      eval_builtin_args ge rs sp m args vargs ->
      external_call ef ge vargs m t vres m' ->
      rs' = set_res res vres (undef_regs (destroyed_by_builtin ef) rs) ->
      cfi_step (MBbuiltin ef args res) (State s f sp (b :: c) rs m)
         t (State s f sp c rs' m')
  | exec_MBcond_true:
      forall s fb f sp cond args lbl c rs m c' rs',
      eval_condition cond rs##args m = Some true ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      find_label lbl f.(fn_code) = Some c' ->
      rs' = undef_regs (destroyed_by_cond cond) rs ->
      cfi_step (MBcond cond args lbl) (State s fb sp c rs m)
        E0 (State s fb sp c' rs' m)
  | exec_MBcond_false:
      forall s f sp cond args lbl b c rs m rs',
      eval_condition cond rs##args m = Some false ->
      rs' = undef_regs (destroyed_by_cond cond) rs ->
      cfi_step (MBcond cond args lbl) (State s f sp (b :: c) rs m)
        E0 (State s f sp c rs' m)
  | exec_MBjumptable:
      forall s fb f sp arg tbl c rs m n lbl c' rs',
      rs arg = Vint n ->
      list_nth_z tbl (Int.unsigned n) = Some lbl ->
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      find_label lbl f.(fn_code) = Some c' ->
      rs' = undef_regs destroyed_by_jumptable rs ->
      cfi_step (MBjumptable arg tbl) (State s fb sp c rs m)
        E0 (State s fb sp c' rs' m)
  .
*)

Inductive exit_step f : option control_flow_inst -> regset -> mem -> trace -> regset -> mem -> Prop :=
  | exec_Some_exit ctl rs m t rs' m':
      cfi_step f ctl rs m t rs' m' ->
      exit_step f (Some ctl) rs m t rs' m'
  | exec_None_exit rs m:
      exit_step f None rs m E0 rs m
  .

Inductive exec_bblock f: bblock -> regset -> mem -> trace -> regset -> mem -> Prop :=
  | exec_bblock_all (bb: bblock) rs0 m0 rs1 m1 pc t rs2 m2: 
       body_step f (body bb) rs0 m0 rs1 m1 ->
       next_addr f rs1 = Some pc ->
       exit_step f (exit bb) (rs1#PC <- pc) m1 t rs2 m2 ->
       exec_bblock f bb rs0 m0 t rs2 m2.

Definition exec_prologue f (pos:Z) (rs: regset) (m:mem) : option state :=
    if Z.eq_dec pos 0 then
      let (m1, stk) := Mem.alloc m 0 f.(fn_stacksize) in
      let sp := Vptr stk Ptrofs.zero in
      SOME m2 <- store_stack m1 sp Tptr f.(fn_link_ofs) rs#SP IN
      SOME m3 <- store_stack m2 sp Tptr f.(fn_retaddr_ofs) rs#RA IN
      Next ((set_from_Machrs (undef_regs destroyed_at_function_entry rs) rs)#SP <- sp) m3
    else
      Next rs m.

Inductive step: state -> trace -> state -> Prop :=
  | exec_step_internal b ofs f bb c rs0 m0 rs1 m1 t rs2 m2:
      rs0 PC = Vptr b ofs ->
      Genv.find_funct_ptr ge b = Some (Internal f) ->
      is_pos f (Ptrofs.unsigned ofs) (bb::c) ->
      exec_prologue f (Ptrofs.unsigned ofs) rs0 m0 = Next rs1 m1 ->
      exec_bblock f bb rs1 m1 t rs2 m2 ->
      step (State rs0 m0) t (State rs2 m2).
(* TODO: à finir 
  | exec_step_external b ef args res rs m t rs' m':
      rs PC = Vptr b Ptrofs.zero ->
      Genv.find_funct_ptr ge b = Some (External ef) ->
      extcall_arguments rs m (ef_sig ef) args ->
      external_call ef ge args m t res m' ->
      rs' = (set_pair (loc_external_result (ef_sig ef)) res (undef_caller_save_regs rs)) #PC <- (rs RA) ->
      step (State rs m) t (State rs' m').
*)

End RELSEM.

Inductive initial_state (p: program): state -> Prop :=
  | initial_state_intro: forall m0,
      let ge := Genv.globalenv p in
      Genv.init_mem p = Some m0 ->
      let rs0 :=
        (Pregmap.init Vundef)
        # PC <- (Genv.symbol_address ge p.(prog_main) Ptrofs.zero)
        # SP <- Vnullptr
        # RA <- Vnullptr in
      initial_state p (State rs0 m0).

Inductive final_state: state -> int -> Prop :=
  | final_state_intro: forall rs m r retcode,
      loc_result signature_main = One r ->
      rs PC = Vnullptr ->
      rs r = Vint retcode ->
      final_state (State rs m) retcode.

Definition semantics (next: function -> Z -> Z) (p: program) :=
  Semantics (step next) (initial_state p) final_state (Genv.globalenv p).


(** Translation from Machblock semantics to PseudoAsmblock semantics (needs additional checks) 
TODO: put this in another file ?
*)
Require Import Errors.


Section TRANSLATION.

(** "oracle" returning the last offset of the final assembly function in memory *)
Variable max_pos: function -> Z.

(* In the actual Asmblock code, the prologue will be inserted in the first block of the function.
   But, this block should have an empty header.
*)

Definition has_header (c: code) : bool :=
  match c with
  | nil => false
  | bb::_ => match header bb with
             | nil => false
             | _ => true
             end
  end.

Definition insert_implicit_prologue c :=
 if has_header c then {| header := nil; body := nil; exit := None |}::c else c.

Definition transl_function (f: function) : function :=
  {| fn_sig:=fn_sig f;
     fn_code:=insert_implicit_prologue (fn_code f);
     fn_stacksize := fn_stacksize f;
     fn_link_ofs := fn_link_ofs f;
     fn_retaddr_ofs := fn_retaddr_ofs f
 |}.

Definition transf_function (f: function) : res function :=
  let tf := transl_function f in
  if zlt Ptrofs.max_unsigned (max_pos tf)
  then Error (msg "code size exceeded")
  else OK tf.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef transf_function f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.

End TRANSLATION.

(** Proof of the translation
TODO: put this in another file ?
*)

Require Import Linking.

Section PRESERVATION.

Variable next: function -> Z -> Z.

Hypothesis next_progress: forall (f:function) (pos:Z), ((next f pos) > pos)%Z.

Definition max_pos (f: function) : Z :=
  Z.iter (list_length_z f.(fn_code)) (next f) 0.

Definition match_prog (p: program) (tp: program) :=
  match_program (fun _ f tf => transf_fundef max_pos f = OK tf) eq p tp.

Lemma transf_program_match:
  forall p tp, transf_program max_pos p = OK tp -> match_prog p tp.
Proof.
  intros. eapply match_transform_partial_program; eauto.
Qed.

Local Open Scope Z_scope.
Local Open Scope asm.
Local Open Scope option_monad_scope.

Variable prog: program.
Variable tprog: program.

Hypothesis TRANSF: match_prog prog tprog.
Let ge := Genv.globalenv prog.
Let tge := Genv.globalenv tprog.

(** * Agreement between Mach registers and PseudoAsm registers *)
Record agree (ms: Mach.regset) (sp: val) (rs: regset) : Prop := mkagree {
  agree_sp: rs#SP = sp;
  agree_sp_def: sp <> Vundef;
  agree_mregs: forall r: mreg, (ms r)=(rs#r)
}.

(** [transl_code_at_pc pc fb f tf c] holds if the code pointer [pc] points
  within the code generated by Machblock function (originally [f] -- but translated as [tf]),
  and [c] is the tail of the code at the position corresponding to the code pointer [pc].
*)
Inductive transl_code_at_pc (b:block) (f:function) (tf:function) (c:code): val -> Prop :=
  transl_code_at_pc_intro ofs:
    Genv.find_funct_ptr ge b = Some (Internal f) ->
    transf_function max_pos f = OK tf ->
    (* we have passed the first block containing the prologue *)
    ((Ptrofs.unsigned ofs) > 0)%Z -> 
    (* the code is identical in the two functions *)
    is_pos next tf (Ptrofs.unsigned ofs) c ->
    transl_code_at_pc b f tf c (Vptr b ofs).

Inductive match_stack: list stackframe -> Prop :=
  | match_stack_nil:
      match_stack nil
  | match_stack_cons: forall fb sp ra c s f tf,
      Genv.find_funct_ptr ge fb = Some (Internal f) ->
      transl_code_at_pc fb f tf c ra ->
      sp <> Vundef ->
      match_stack s ->
      match_stack (Stackframe fb sp ra c :: s).

(** Semantic preservation is proved using simulation diagrams
  of the following form.
<<
           s1 ---------------- s2
            |                   |
           t|                  *|t
            |                   |
            v                   v
           s1'---------------- s2'
>>
  The invariant is the [match_states] predicate below...

*)

Inductive match_states: Machblock.state -> state -> Prop :=
  | match_states_internal s fb sp c ms m rs f tf
        (STACKS: match_stack s)
        (FIND: Genv.find_funct_ptr ge fb = Some (Internal f))
        (AT: transl_code_at_pc fb f tf c (rs PC))
        (AG: agree ms sp rs):
      match_states (Machblock.State s fb sp c ms m)
                   (State rs m)
  | match_states_prologue s sp fb ms rs0 m0 f rs1 m1 
        (STACKS: match_stack s)
        (AG: agree ms sp rs1)
        (ATPC: rs0 PC = Vptr fb Ptrofs.zero)
        (ATLR: rs0 RA = parent_ra s)
        (FIND: Genv.find_funct_ptr ge fb = Some (Internal f))
        (PROL: exec_prologue f 0 rs0 m0 = Next rs1 m1):
      match_states (Machblock.State s fb sp (fn_code f) ms m1)
                   (State rs0 m0)
  | match_states_call s fb ms m rs
        (STACKS: match_stack s)
        (AG: agree ms (parent_sp s) rs)
        (ATPC: rs PC = Vptr fb Ptrofs.zero)
        (ATLR: rs RA = parent_ra s):
      match_states (Machblock.Callstate s fb ms m)
                   (State rs m)
  | match_states_return s ms m rs
        (STACKS: match_stack s)
        (AG: agree ms (parent_sp s) rs)
        (ATPC: rs PC = parent_ra s):
      match_states (Machblock.Returnstate s ms m)
                   (State rs m).

Definition measure (s: Machblock.state) : nat :=
  match s with
  | Machblock.State _ _ _ _ _ _ => 0%nat
  | Machblock.Callstate _ _ _ _ => 1%nat
  | Machblock.Returnstate _ _ _ => 1%nat
  end.

Definition rao (f: function) (c: code) (ofs: ptrofs) : Prop :=
  forall tf,
  transf_function max_pos f = OK tf ->
  is_pos next tf (Ptrofs.unsigned ofs) c.

Lemma symbols_preserved:
  forall (s: ident), Genv.find_symbol tge s = Genv.find_symbol ge s.
Proof (Genv.find_symbol_match TRANSF).

Lemma senv_preserved:
  Senv.equiv ge tge.
Proof (Genv.senv_match TRANSF).

Lemma functions_translated:
  forall b f,
  Genv.find_funct_ptr ge b = Some f ->
  exists tf,
  Genv.find_funct_ptr tge b = Some tf /\ transf_fundef max_pos f = OK tf.
Proof (Genv.find_funct_ptr_transf_partial TRANSF).

Lemma functions_transl fb f tf:
  Genv.find_funct_ptr ge fb = Some (Internal f) ->
  transf_function max_pos f = OK tf ->
  Genv.find_funct_ptr tge fb = Some (Internal tf).
Proof.
  intros. exploit functions_translated; eauto. intros [tf' [A B]].
  monadInv B. rewrite H0 in EQ; inv EQ; auto.
Qed.

Lemma stackinfo_preserved f tf:
  transf_function max_pos f = OK tf ->
  tf.(fn_stacksize) = f.(fn_stacksize) 
  /\ tf.(fn_retaddr_ofs) = f.(fn_retaddr_ofs)
   /\ tf.(fn_link_ofs) = f.(fn_link_ofs).
Proof.
  unfold transf_function.
  destruct (zlt _ _); try congruence.
  intros EQ0; inv EQ0. simpl; intuition.
Qed.

Lemma transf_initial_states st1: Machblock.initial_state prog st1 ->
  exists st2, initial_state tprog st2 /\ match_states st1 st2.
Proof.
  intro H. inversion H. unfold ge0 in *.
  econstructor; split.
  - econstructor.
    eapply (Genv.init_mem_transf_partial TRANSF); eauto.
  - replace (Genv.symbol_address (Genv.globalenv tprog) (prog_main tprog) Ptrofs.zero)
     with (Vptr fb Ptrofs.zero).
    + econstructor; eauto.
      * constructor.
      * split; auto; simpl; unfold Vnullptr; destruct Archi.ptr64; congruence.
    + unfold Genv.symbol_address.
      rewrite (match_program_main TRANSF).
      rewrite symbols_preserved.
      unfold ge. simplify_someHyp. auto.
Qed.

Lemma transf_final_states st1 st2 r:
  match_states st1 st2 -> Machblock.final_state st1 r -> final_state st2 r.
Proof.
  intros H H0. inv H0. inv H.
  econstructor; eauto.
  exploit agree_mregs; eauto.
  erewrite H2. intro H3; inversion H3.
  auto.
Qed.


(** TODO: add all intermediate lemmas, by mimicking ToyAsm/PseudoAsmGenProof.v *)

(** Instruction step simulation lemma: the simulation lemma for stepping one instruction 

<<
           s1 ---------------- s2
            |                   |
           t|                  +|t
            |                   |
            v                   v
           s1'---------------- s2'
>>

*)

Lemma inst_step_simulation s fb f sp c t ms m s1' tf rs
  (STEP: Machblock.step rao ge (Machblock.State s fb sp c ms m) t s1')
  (STACKS: match_stack s)
  (FIND: Genv.find_funct_ptr ge fb = Some (Internal f))
  (AT: transl_code_at_pc fb f tf c (rs PC))
  (AG: agree ms sp rs):
  exists s2' : state, plus (step next) tge (State rs m) t s2' /\ match_states s1' s2'.
Admitted. (* TODO: A COMMENCER PAR Ça *)

Lemma step_simulation s1 t s1':
  Machblock.step rao ge s1 t s1' ->
  forall s2, match_states s1 s2 ->
  (exists s2', plus (step next) tge s2 t s2' /\ match_states s1' s2') \/ ((measure s1' < measure s1)%nat /\ t = E0 /\ match_states s1' s2).
Proof.
  intros STEP s2 MATCH; destruct MATCH.
  - exploit inst_step_simulation; eauto. 
  - admit. (* TODO: simulation du premier bloc (avec prologue) *)
  - inv STEP; simpl; exploit functions_translated; eauto.
    intros (tf0 & FINDtf & TRANSf);
    monadInv TRANSf.
    * (* internal calls *) 
      right.
      unfold transf_function in EQ. 
       destruct (zlt _ _); simpl in *; inv EQ.
      intuition.
      admit.
      (* TODO *)
    * left. admit. (* (* external calls *)
      exploit extcall_arguments_match; eauto.
      intros (args' & H'1 & H'2).
      exploit external_call_mem_extends; eauto.
      intros (res' & m2' & P & Q & R & S).
      eexists; split.
      + eapply plus_one. 
        eapply exec_step_external; eauto.
        eapply external_call_symbols_preserved; eauto. apply senv_preserved.
      + econstructor; eauto.
        unfold loc_external_result. 
        apply agree_set_other; auto. apply agree_set_pair; auto.
        apply agree_undef_caller_save_regs; auto. *)
  - (* Returnstate *)
   inv STEP; simpl; right.
   inv STACKS; simpl in *; subst.
   repeat (econstructor; eauto).
Admitted.

(** * The main simulation theorem *)

Theorem transf_program_correct:
  forward_simulation (Machblock.semantics rao prog) (semantics next tprog).
Proof.
  eapply forward_simulation_star with (measure := measure).
  apply senv_preserved.
  - eexact transf_initial_states.
  - eexact transf_final_states.
  - eexact step_simulation.
Qed.

End PRESERVATION.

