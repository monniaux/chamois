(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*      Integration of "filtering" operations by                       *)
(*            David Monniaux, CNRS, Verimag                            *)
(*                                                                     *)
(*      Better support for "extern const" into the CSE                 *)
(*      + values analysis of "known EF_runtime"                        *)
(*      by Sylvain Boulmé, Verimag UGA                                 *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

From Coq Require Import FunInd.
Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import Compopts AST Linking.
Require Import Values Memory Globalenvs Builtins Events.
Require Import Registers Op RTL.
Require Import ValueDomain ValueAOp Liveness.
Require Import Axioms.
Require Kildall MultiFixpoint.
Require Import OptionMonad.

(** * The dataflow analysis *)

Definition areg (ae: aenv) (r: reg) : aval := AE.get r ae.
Definition aregs (ae: aenv) (rl: list reg) : list aval := List.map (areg ae) rl.


Fixpoint ae_set_multiple (regs : list reg) (avals : list aval) (ae : aenv): aenv :=
  match regs, avals with
  | (r::regs0), (av::avals0) =>
      ae_set_multiple regs0 avals0 (AE.set r av ae)
  | nil, _ | _, nil => ae
  end.

Lemma ematch_restrict:
  forall bc e ae (av : aval) r
         (VMATCH : vmatch bc (e # r) av)
         (EMATCH : ematch bc e ae),
    ematch bc e (AE.set r av ae).
Proof.
  unfold ematch.
  intros.
  assert (ae <> AE.bot) as NOT_BOT.
  { intro BOT.
    pose proof (EMATCH r) as EMATCH_r.
    rewrite BOT in EMATCH_r.
    rewrite AE.get_bot in EMATCH_r.
    inv EMATCH_r.
  }
  assert ( ~ AVal.eq av AVal.bot) as NOT_BOT2.
  { intro BOT.
    rewrite BOT in VMATCH.
    inv VMATCH.
  }
  rewrite (AE.gsspec r r0 NOT_BOT NOT_BOT2).
  destruct (peq r0 r).
  { subst r0.
    assumption.
  }
  apply EMATCH.
Qed.

Lemma ematch_restrict_multiple bc:
  forall regs avals e ae 
  (ARG_MATCH : list_forall2 (vmatch bc) (e ## regs) avals)
  (EMATCH : ematch bc e ae),
  ematch bc e (ae_set_multiple regs avals ae).
Proof.
  induction regs; cbn; intros.
  assumption.
  inv ARG_MATCH.
  apply IHregs.
  assumption.
  apply ematch_restrict; assumption.
Qed.

Definition filter_condition (cond: condition) (regs: list reg) (ae : aenv) : aenv :=
  ae_set_multiple regs (filter_static_condition cond (aregs ae regs)) ae.

Definition transfer_condition (cond : condition) (args : list reg) ae am : VA.t * VA.t :=
  match eval_static_condition cond (aregs ae args) with
  | Bnone =>
      if Compopts.va_strict tt
      then (VA.Bot, VA.Bot)
      else (VA.State ae am, VA.State ae am)
  | Just true =>
      (VA.State ae am, VA.Bot)
  | Maybe true =>
      if Compopts.va_strict tt
      then (VA.State ae am, VA.Bot)
      else (VA.State ae am, VA.State ae am)
  | Just false =>
      (VA.Bot, VA.State ae am)
  | Maybe false =>
      if Compopts.va_strict tt
      then (VA.Bot, VA.State ae am)
      else (VA.State ae am, VA.State ae am)
  | Btop =>
      (VA.State (filter_condition cond args ae) am,
        VA.State (filter_condition (negate_condition cond) args ae) am)
  end.

(** Analysis of function calls.  We treat specially the case where
  neither the arguments nor the global variables point within the
  stack frame of the current function.  In this case, no pointer
  within the stack frame escapes during the call.

  We also consider known runtime functions: they do not modify memory,
  and we interpret abstractly the computation of their result.
*)

Definition mafter_public_call : amem := mtop.

Definition mafter_private_call (am_before: amem) : amem :=
  {| am_stack := am_before.(am_stack);
     am_glob := PTree.empty _;
     am_nonstack := Nonstack;
     am_top := plub (ab_summary (am_stack am_before)) Nonstack |}.

Definition analyze_call (am: amem) (aargs: list aval) :=
  if pincl am.(am_nonstack) Nonstack
  && forallb (fun av => vpincl av Nonstack) aargs
  then (Ifptr Nonstack, mafter_private_call am)
  else (Vtop, mafter_public_call).

Local Open Scope option_monad_scope.

Definition analyze_known_runtime_call (dm: defmap) (ros: reg + qualident) (aargs: list aval) :=
  SOME bf <- is_known_runtime_function dm ros IN
  SOME v <- builtin_function_sem bf (map val_of_aval aargs) IN
  aval_of_val v.

Definition transfer_call (dm: defmap) (ros: reg + qualident) (ae: aenv) (am: amem) (args: list reg) (res: reg) :=
  let aargs := aregs ae args in
  let (av, am') :=
    match analyze_known_runtime_call dm ros aargs with
    | Some av => (av, am)
    | None => analyze_call am aargs
    end
  in VA.State (AE.set res av ae) am'.

(** Analysis of builtins. *)

Fixpoint abuiltin_arg (ae: aenv) (am: amem) (rm: romem) (ba: builtin_arg reg) : aval :=
  match ba with
  | BA r => areg ae r
  | BA_int n => I n
  | BA_long n => L n
  | BA_float n => F n
  | BA_single n => FS n
  | BA_loadstack chunk ofs => loadv chunk rm am (Ptr (Stk ofs))
  | BA_addrstack ofs => Ptr (Stk ofs)
  | BA_loadglobal chunk id ofs => loadv chunk rm am (Ptr (Gl id ofs))
  | BA_addrglobal id ofs => Ptr (Gl id ofs)
  | BA_splitlong hi lo => longofwords (abuiltin_arg ae am rm hi) (abuiltin_arg ae am rm lo)
  | BA_addptr ba1 ba2 =>
      let v1 := abuiltin_arg ae am rm ba1 in
      let v2 := abuiltin_arg ae am rm ba2 in
      if Archi.ptr64 then addl v1 v2 else add v1 v2
  end.

Definition set_builtin_res (br: builtin_res reg) (av: aval) (ae: aenv) : aenv :=
  match br with
  | BR r => AE.set r av ae
  | _ => ae
  end.

Definition transfer_builtin_default
              (ae: aenv) (am: amem) (rm: romem)
              (args: list (builtin_arg reg)) (res: builtin_res reg) :=
  let (av, am') := analyze_call am (map (abuiltin_arg ae am rm) args) in
  VA.State (set_builtin_res res av ae) am'.

Definition eval_static_builtin_function
              (ae: aenv) (am: amem) (rm: romem)
              (bf: builtin_function) (args: list (builtin_arg reg)) :=
  match builtin_function_sem bf
                 (map val_of_aval (map (abuiltin_arg ae am rm) args)) with
  | Some v => aval_of_val v
  | None => None
  end.

Definition transfer_builtin
              (ae: aenv) (am: amem) (rm: romem) (ef: external_function)
              (args: list (builtin_arg reg)) (res: builtin_res reg) :=
  match ef, args with
  | EF_vload chunk, addr :: nil =>
      let aaddr := abuiltin_arg ae am rm addr in
      let a :=
        if va_strict tt
        then vlub (loadv chunk rm am aaddr) (vnormalize chunk (Ifptr Glob))
        else vnormalize chunk Vtop in
      VA.State (set_builtin_res res a ae) am
  | EF_vstore chunk, addr :: v :: nil =>
      let aaddr := abuiltin_arg ae am rm addr in
      let av := abuiltin_arg ae am rm v in
      let am' := storev chunk am aaddr av in
      VA.State (set_builtin_res res ntop ae) (mlub am am')
  | EF_memcpy ochk, dst :: src :: nil =>
      match ochk with
      | None => VA.State (set_builtin_res res ntop ae) am
      | Some chk =>
        let sz := Zpos (cpy_sz chk) in
        let adst := abuiltin_arg ae am rm dst in
        let asrc := abuiltin_arg ae am rm src in
        let p := loadbytes am rm (aptr_of_aval asrc) in
        let am' := storebytes am (aptr_of_aval adst) sz p in
        VA.State (set_builtin_res res ntop ae) am'
      end
  | (EF_annot _ _ _ | EF_debug _ _ _ | EF_profiling _ _), _ =>
      VA.State (set_builtin_res res ntop ae) am
  | EF_annot_val _ _ _, v :: nil =>
      let av := abuiltin_arg ae am rm v in
      VA.State (set_builtin_res res av ae) am
  | EF_observe _, _ =>
      VA.State (set_builtin_res res Vtop ae) am
  | (EF_builtin name sg | EF_runtime name sg), _ =>
      match lookup_builtin_function name sg with
      | Some bf => 
          let av := match eval_static_builtin_function ae am rm bf args with
                    | Some av => av | None => Vtop end
          in VA.State (set_builtin_res res av ae) am
      | None => transfer_builtin_default ae am rm args res
      end
  | _, _ =>
      transfer_builtin_default ae am rm args res
  end.

Record va_ctx: Type := mk_va_ctx { va_dm:> defmap; va_rm:> romem }. 

(** The transfer function for one instruction.  Given the abstract state
  "before" the instruction, computes the abstract state "after". *)

Definition transfer (f: function) (vc: va_ctx) (pc: node) (ae: aenv) (am: amem) : list (node * VA.t) :=
  match f.(fn_code)!pc with
  | None => nil
  | Some(Inop s) => (s, (VA.State ae am)) :: nil
  | Some(Iop op args res s) =>
      let a := eval_static_operation op (aregs ae args) in
      (s, VA.State (AE.set res a ae) am) :: nil
  | Some(Iload TRAP chunk addr args dst s) =>
      let a := loadv chunk vc am
                     (eval_static_addressing addr (aregs ae args)) in
      (s, (VA.State (AE.set dst a ae) am)) :: nil
  (* TODO: maybe a case analysis on the results of loadv? *)
  | Some(Iload NOTRAP chunk addr args dst s) =>
      (s, (VA.State (AE.set dst Vtop ae) am)) :: nil
  | Some(Istore chunk addr args src s) =>
      let am' := storev chunk am (eval_static_addressing addr (aregs ae args)) (areg ae src) in
      (s, (VA.State ae am')) :: nil
  | Some(Icall sig ros args res s) =>
      (s, (transfer_call vc ros ae am args res)) :: nil
  | Some(Itailcall sig ros args) => nil
  | Some(Ibuiltin ef args res s) =>
      (s, (transfer_builtin ae am vc ef args res)) :: nil
  | Some(Icond cond args s1 s2 _) =>
      match transfer_condition cond args ae am with
      | (va1, va2) => (s1, va1) :: (s2, va2) :: nil
      end
  | Some(Ijumptable arg tbl) =>
      mapi (fun i s => (s, (VA.State (AE.set arg (I (Int.repr i)) ae) am))) tbl
  | Some(Ireturn arg) => nil
  | Some(Iassert cond args s1) =>
      (s1, VA.State ae am) :: nil
  end.

Definition relax_ae kills ae :=
  match kills with
  | None => ae
  | Some regs => eforget regs ae
  end.

Lemma relax_ae_ge :
  forall kills ae am va
         (GE : VA.ge va (VA.State (relax_ae kills ae) am)),
    VA.ge va (VA.State ae am).
Proof.
  unfold relax_ae. intros.
  destruct kills. 2: assumption.
  eapply VA.ge_trans. exact GE.
  constructor.
  { apply eforget_ge. }
  unfold VA.ge in GE.
  destruct va. contradiction. auto.
Qed.

Definition relax_next kills (va : node * VA.t) :=
  ((fst va),
           match snd va with
           | VA.Bot => VA.Bot
           | VA.State ae' am' =>
               VA.State (relax_ae kills ae') am'
           end).

(** Below, [lastuses = None] => do not apply relaxation, see below *)
Definition transfer' (f: function) (lastuses: option (PTree.t (list reg))) vc
                     (pc: node) (before: VA.t) : list (node * VA.t) :=
  match before with
  | VA.Bot => nil
  | VA.State ae am =>
      List.map (relax_next (SOME lu <- lastuses IN lu!pc)) (transfer f vc pc ae am)
  end.

(** The forward dataflow analysis. *)

Module VAW <: SEMILATTICE_WITH_WIDENING.
  Include ValueDomain.VA.
  Definition widen := lub.
  Definition ge_widen_left := ge_lub_left. 
  Definition ge_widen_right := ge_lub_right. 
End VAW.

Module MDS := MultiFixpoint.Solver(Kildall.NodeSetForward)(VAW).

Definition mfunction_entry :=
  {| am_stack := ablock_init Pbot;
     am_glob := PTree.empty _;
     am_nonstack := Nonstack;
     am_top := Nonstack |}.

(** Below, [relax=false] => do not remove dead registers from the abstract state, because it may degrade with some optimizations (e.g. a previous version of the CSE) *)

(* =======
Definition analyze (rm: romem) (f: function): PMap.t VA.t :=
  let lu := Liveness.last_uses f in
  let entry := VA.State (einit_regs f.(fn_params) f.(fn_sig).(sig_args)) mfunction_entry in
  match DS.fixpoint f.(fn_code) successors_instr (transfer' f lu rm)
                    f.(fn_entrypoint) entry with
>>>>>>> 926c4208a0a5ce614eda78ce33f649c24e9a2acd
 *)
Definition analyze (relax:bool) (vc: va_ctx) (f: function): PMap.t VA.t :=
  let lu := ASSERT relax IN Some (last_uses f) in
  let entry := (f.(fn_entrypoint),
                 VA.State (einit_regs f.(fn_params)  f.(fn_sig).(sig_args)) mfunction_entry) :: nil in
  match MDS.solution_opt (fun (_ : node) => true) (transfer' f lu vc) entry
                    with
  | None => PMap.init (VA.State AE.top mtop)
  | Some res => res
  end.

(** Constructing the approximation of read-only globals *)

Definition store_init_data (ab: ablock) (p: Z) (id: init_data) : ablock :=
  match id with
  | Init_int8 n => ablock_store Mint8unsigned ab p (I n)
  | Init_int16 n => ablock_store Mint16unsigned ab p (I n)
  | Init_int32 n => ablock_store Mint32 ab p (I n)
  | Init_int64 n => ablock_store Mint64 ab p (L n)
  | Init_float32 n => ablock_store Mfloat32 ab p
                        (if propagate_float_constants tt then FS n else ntop)
  | Init_float64 n => ablock_store Mfloat64 ab p
                        (if propagate_float_constants tt then F n else ntop)
  | Init_addrof symb ofs => ablock_store Mptr ab p (Ptr (Gl symb ofs))
  | Init_space n => ab
  end.

Fixpoint store_init_data_list (ab: ablock) (p: Z) (idl: list init_data)
                              {struct idl}: ablock :=
  match idl with
  | nil => ab
  | id :: idl' => store_init_data_list (store_init_data ab p id) (p + init_data_size id) idl'
  end.

(** When CompCert is used in separate compilation mode, the [gvar_init]
  initializer attached to a readonly global variable may not correspond
  to the actual initial value of this global.  This occurs in two cases:
- an [extern const] variable, which is represented by [gvar_init = nil];
- a [const] variable without an explicit initializer, which is treated
  by the linker as a "common" symbol, and is represented by
  [gvar_init = Init_space sz :: nil].

In both cases, the variable can be defined and initialized in another
compilation unit which is later linked with the current compilation unit. *)

Definition definitive_initializer (init: list init_data) : bool :=
  match init with
  | nil => false
  | Init_space _ :: nil => false
  | _ => true
  end.

Definition alloc_global {fdef: Type} (rm: romem) (idg: qualident * globdef fdef unit): romem :=
  match idg with
  | (id, Gfun f) =>
      QITree.remove id rm
  | (id, Gvar v) =>
      if v.(gvar_readonly) && negb v.(gvar_volatile)
      then 
         let oab := if definitive_initializer v.(gvar_init) 
                   then Some (store_init_data_list (ablock_init Pbot) 0 v.(gvar_init))
                   else None in
         QITree.set id oab rm
      else QITree.remove id rm
  end.

Definition romem_for {genF : Type} (p: AST.program genF unit) : romem :=
  List.fold_left alloc_global p.(prog_defs) (PTree.empty _).

(** * Soundness proof *)

(** Properties of the dataflow solution. *)

Lemma analyze_entrypoint:
  forall relax vc f vl m bc,
  (forall v, In v vl -> vmatch bc v (Ifptr Nonstack)) ->
  Val.has_argtype_list vl f.(fn_sig).(sig_args) ->
  mmatch bc m mfunction_entry ->
  exists ae am,
     (analyze relax vc f)!!(fn_entrypoint f) = VA.State ae am
  /\ ematch bc (init_regs vl (fn_params f)) ae
  /\ mmatch bc m am.
Proof.
  intros.
  unfold analyze.
  set (lu := Liveness.last_uses f).
  set (entry := VA.State (einit_regs f.(fn_params) f.(fn_sig).(sig_args)) mfunction_entry).
  destruct MDS.solution_opt as [res | ] eqn: SOLUTION.
  - assert (A: VA.ge res!!(fn_entrypoint f) entry).
    { apply (MDS.solution_includes_initial _ _ _ _ _ _ SOLUTION).
      constructor. reflexivity.
    }
    destruct (res!!(fn_entrypoint f)) as [ | ae am ]; simpl in A. contradiction.
    destruct A as [A1 A2].
    exists ae, am.
    split. auto.
    split. eapply ematch_ge; eauto. apply ematch_init; auto.
    auto.
  - exists AE.top, mtop.
    split. apply PMap.gi.
    split. apply ematch_ge with (einit_regs (fn_params f) f.(fn_sig).(sig_args)).
    apply ematch_init; auto. apply AE.ge_top.
    eapply mmatch_top'; eauto.
Qed.

Lemma analyze_successor:
  forall relax f n ae am s vc ae' am'
  (CURRENT : (analyze relax vc f)!!n = VA.State ae am),
  In (s, VA.State ae' am') (transfer f vc n ae am) ->
  VA.ge (analyze relax vc f)!!s (VA.State ae' am').
Proof.
  unfold analyze; intros.
  set (entry := VA.State (einit_regs f.(fn_params)  f.(fn_sig).(sig_args)) mfunction_entry) in *.
  destruct MDS.solution_opt as [res | ] eqn:SOLUTION.
  - assert (MDS.is_stable (transfer' f (ASSERT relax IN Some (last_uses f)) vc) res) as STABLE. 
    { eapply (MDS.solution_stable _ _ _ _ _ SOLUTION).
      Unshelve. reflexivity. }
    unfold MDS.is_stable in STABLE.
    eapply relax_ae_ge.
    eapply STABLE with (n := n).
    rewrite CURRENT.
    unfold transfer'. simpl.
    refine (in_map _ _ _ H).
  - rewrite PMap.gi. constructor. apply AE.ge_top.
    intros. eapply mmatch_top'; eauto.
Qed.

Lemma analyze_succ:
  forall relax e m vc f n ae am s ae' am' bc
  (ANALYZE : (analyze relax vc f)!!n = VA.State ae am)
  (HIN : In (s, (VA.State ae' am')) (transfer f vc n ae am)),
  ematch bc e ae' ->
  mmatch bc m am' ->
  exists ae'' am'',
     (analyze relax vc f)!!s = VA.State ae'' am''
  /\ ematch bc e ae''
  /\ mmatch bc m am''.
Proof.
  intros.
  pose proof (analyze_successor _ _ _ _ _ _ _ _ _ ANALYZE HIN) as GE.
  destruct ((analyze _ vc f) # s) as [ | ae'' am''].
  { destruct GE. }
  destruct GE as [AE_GE MMATCH].
  exists ae''. exists am''. split. reflexivity. split.
  { eapply ematch_ge; eauto. }
  eauto.
Qed.

(** ** Analysis of registers and builtin arguments *)

Lemma areg_sound:
  forall bc e ae r, ematch bc e ae -> vmatch bc (e#r) (areg ae r).
Proof.
  intros. apply H.
Qed.

Lemma aregs_sound:
  forall bc e ae rl, ematch bc e ae -> list_forall2 (vmatch bc) (e##rl) (aregs ae rl).
Proof.
  induction rl; simpl; intros. constructor. constructor; [apply areg_sound|]; auto.
Qed.

Global Hint Resolve areg_sound aregs_sound: va.

Lemma abuiltin_arg_sound:
  forall {F V : Type} (ge : Genv.t F V) bc rs sp m ae rm am,
  ematch bc rs ae ->
  romatch bc m rm ->
  mmatch bc m am ->
  genv_match bc ge ->
  bc sp = BCstack ->
  forall a v,
  eval_builtin_arg ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m a v ->
  vmatch bc v (abuiltin_arg ae am rm a).
Proof.
  intros until am; intros EM RM MM GM SP.
  induction 1; simpl; eauto with va.
- eapply loadv_sound; eauto. simpl. rewrite Ptrofs.add_zero_l. auto with va.
- simpl. rewrite Ptrofs.add_zero_l. auto with va.
- eapply loadv_sound; eauto. apply symbol_address_sound; auto.
- apply symbol_address_sound; auto.
- destruct Archi.ptr64; auto with va.
Qed.

Lemma abuiltin_args_sound:
  forall {F V : Type} (ge : Genv.t F V) bc rs sp m ae rm am,
  ematch bc rs ae ->
  romatch bc m rm ->
  mmatch bc m am ->
  genv_match bc ge ->
  bc sp = BCstack ->
  forall al vl,
  eval_builtin_args ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl ->
  list_forall2 (vmatch bc) vl (map (abuiltin_arg ae am rm) al).
Proof.
  intros until am; intros EM RM MM GM SP.
  induction 1; simpl.
- constructor.
- constructor; auto. eapply abuiltin_arg_sound; eauto.
Qed.

Lemma set_builtin_res_sound:
  forall bc rs ae v av res,
  ematch bc rs ae ->
  vmatch bc v av ->
  ematch bc (regmap_setres res v rs) (set_builtin_res res av ae).
Proof.
  intros. destruct res; simpl; auto. apply ematch_update; auto.
Qed.

Lemma eval_static_builtin_function_sound:
  forall {F V : Type} (ge : Genv.t F V)
         bc rs sp m ae rm am (bf: builtin_function) al vl v va,
  ematch bc rs ae ->
  romatch bc m rm ->
  mmatch bc m am ->
  genv_match bc ge ->
  bc sp = BCstack ->
  eval_builtin_args ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl ->
  eval_static_builtin_function ae am rm bf al = Some va ->
  builtin_function_sem bf vl = Some v ->
  vmatch bc v va.
Proof.
  unfold eval_static_builtin_function; intros.
  exploit (abuiltin_args_sound ge); eauto. 
  set (vla := map (abuiltin_arg ae am rm) al) in *. intros VMA.
  destruct (builtin_function_sem bf (map val_of_aval vla)) as [v0|] eqn:A; try discriminate.
  assert (LD: Val.lessdef v0 v).
  { apply val_inject_lessdef.
    exploit (bs_inject _ (builtin_function_sem bf)). 
    apply val_inject_list_lessdef. eapply list_val_of_aval_sound; eauto.
    rewrite A, H6; simpl. auto.
  }
  inv LD. apply aval_of_val_sound; auto. discriminate.
Qed.

(** ** Constructing block classifications *)

Definition bc_nostack (bc: block_classification) : Prop :=
  forall b, bc b <> BCstack.

Section NOSTACK.

Variable bc: block_classification.
Hypothesis NOSTACK: bc_nostack bc.

Lemma pmatch_no_stack: forall b ofs p, pmatch bc b ofs p -> pmatch bc b ofs Nonstack.
Proof.
  intros. inv H; constructor; congruence.
Qed.

Lemma vmatch_no_stack: forall v x, vmatch bc v x -> vmatch bc v (Ifptr Nonstack).
Proof.
  induction 1; constructor; auto; eapply pmatch_no_stack; eauto.
Qed.

Lemma smatch_no_stack: forall m b p, smatch bc m b p -> smatch bc m b Nonstack.
Proof.
  intros. destruct H as [A B]. split; intros.
  eapply vmatch_no_stack; eauto.
  eapply pmatch_no_stack; eauto.
Qed.

Lemma mmatch_no_stack: forall m am astk,
  mmatch bc m am -> mmatch bc m {| am_stack := astk; am_glob := PTree.empty _; am_nonstack := Nonstack; am_top := Nonstack |}.
Proof.
  intros. destruct H. constructor; simpl; intros.
- elim (NOSTACK b); auto.
- rewrite QITree.gempty in H0; discriminate.
- eapply smatch_no_stack; eauto.
- eapply smatch_no_stack; eauto.
- auto.
Qed.

End NOSTACK.

(** ** Construction 1: allocating the stack frame at function entry *)

Ltac splitall := repeat (match goal with |- _ /\ _ => split end).

Theorem allocate_stack:
  forall {F V : Type} (ge : Genv.t F V) m sz al m' sp bc rm am,
  Mem.alloc m 0 sz al = (m', sp) ->
  genv_match bc ge ->
  romatch bc m rm ->
  mmatch bc m am ->
  bc_nostack bc ->
  exists bc',
     bc_incr bc bc'
  /\ bc' sp = BCstack
  /\ genv_match bc' ge
  /\ romatch bc' m' rm
  /\ mmatch bc' m' mfunction_entry
  /\ (forall b, Plt b sp -> bc' b = bc b)
  /\ (forall v x, vmatch bc v x -> vmatch bc' v (Ifptr Nonstack)).
Proof.
  intros until am; intros ALLOC GENV RO MM NOSTACK.
  exploit Mem.nextblock_alloc; eauto. intros NB.
  exploit Mem.alloc_result; eauto. intros SP.
  assert (SPINVALID: bc sp = BCinvalid).
  { rewrite SP. eapply bc_below_invalid. apply Plt_strict. eapply mmatch_below; eauto. }
(* Part 1: constructing bc' *)
  set (f := fun b => if eq_block b sp then BCstack else bc b).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    assert (forall b, f b = BCstack -> b = sp).
    { unfold f; intros. destruct (eq_block b sp); auto. eelim NOSTACK; eauto. }
    intros. transitivity sp; auto. symmetry; auto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    assert (forall b id, f b = BCglob id -> bc b = BCglob id).
    { unfold f; intros. destruct (eq_block b sp). congruence. auto. }
    intros. eapply (bc_glob bc); eauto.
  }
  set (bc' := BC f F_stack F_glob). unfold f in bc'.
  assert (BC'EQ: forall b, bc b <> BCinvalid -> bc' b = bc b).
  { intros; simpl. apply dec_eq_false. congruence. }
  assert (INCR: bc_incr bc bc').
  { red; simpl; intros. apply BC'EQ; auto. }
(* Part 2: invariance properties *)
  assert (SM: forall b p, bc b <> BCinvalid -> smatch bc m b p -> smatch bc' m' b Nonstack).
  {
    intros.
    apply smatch_incr with bc; auto.
    apply smatch_inv with m.
    apply smatch_no_stack with p; auto.
    intros. eapply Mem.loadbytes_alloc_unchanged; eauto. eapply mmatch_below; eauto.
  }
  assert (SMSTACK: smatch bc' m' sp Pbot).
  {
    split; intros.
    exploit Mem.load_alloc_same; eauto. intros EQ. subst v. constructor.
    exploit Mem.loadbytes_alloc_same; eauto with coqlib. congruence.
  }
(* Conclusions *)
  exists bc'; splitall.
- (* incr *)
  assumption.
- (* sp is BCstack *)
  simpl; apply dec_eq_true.
- (* genv match *)
  eapply genv_match_exten; eauto.
  simpl; intros. destruct (eq_block b sp); intuition congruence.
  simpl; intros. destruct (eq_block b sp); congruence.
- (* romatch *)
  apply romatch_exten with bc.
  eapply romatch_alloc; eauto. eapply mmatch_below; eauto.
  simpl; intros. destruct (eq_block b sp); intuition auto with va.
- (* mmatch *)
  constructor; simpl; intros.
  + (* stack *)
    apply ablock_init_sound. destruct (eq_block b sp).
    subst b. apply SMSTACK.
    elim (NOSTACK b); auto.
  + (* globals *)
    rewrite QITree.gempty in H0; discriminate.
  + (* nonstack *)
    destruct (eq_block b sp). congruence. eapply SM; auto. eapply mmatch_nonstack; eauto.
  + (* top *)
    destruct (eq_block b sp).
    subst b. apply smatch_ge with Pbot. apply SMSTACK. constructor.
    eapply SM; auto. eapply mmatch_top; eauto.
  + (* below *)
    red; simpl; intros. rewrite NB. destruct (eq_block b sp).
    subst b; rewrite SP; extlia.
    exploit mmatch_below; eauto. extlia.
- (* unchanged *)
  simpl; intros. apply dec_eq_false. apply Plt_ne. auto.
- (* values *)
  intros. apply vmatch_incr with bc; auto. eapply vmatch_no_stack; eauto.
Qed.

(** Construction 2: turn the stack into an "other" block, at public calls or function returns *)

Theorem anonymize_stack:
  forall {F V : Type} (ge : Genv.t F V) m sp bc rm am,
  genv_match bc ge ->
  romatch bc m rm ->
  mmatch bc m am ->
  bc sp = BCstack ->
  exists bc',
     bc_nostack bc'
  /\ bc' sp = BCother
  /\ (forall b, b <> sp -> bc' b = bc b)
  /\ (forall v x, vmatch bc v x -> vmatch bc' v Vtop)
  /\ genv_match bc' ge
  /\ romatch bc' m rm
  /\ mmatch bc' m mtop.
Proof.
  intros until am; intros GENV RO MM SP.
(* Part 1: constructing bc' *)
  set (f := fun b => if eq_block b sp then BCother else bc b).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    unfold f; intros.
    destruct (eq_block b1 sp); try discriminate.
    destruct (eq_block b2 sp); try discriminate.
    eapply bc_stack; eauto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    unfold f; intros.
    destruct (eq_block b1 sp); try discriminate.
    destruct (eq_block b2 sp); try discriminate.
    eapply bc_glob; eauto.
  }
  set (bc' := BC f F_stack F_glob). unfold f in bc'.

(* Part 2: matching wrt bc' *)
  assert (PM: forall b ofs p, pmatch bc b ofs p -> pmatch bc' b ofs Ptop).
  {
    intros. assert (pmatch bc b ofs Ptop) by (eapply pmatch_top'; eauto).
    inv H0. constructor; simpl. destruct (eq_block b sp); congruence.
  }
  assert (VM: forall v x, vmatch bc v x -> vmatch bc' v Vtop).
  {
    induction 1; constructor; eauto.
  }
  assert (SM: forall b p, smatch bc m b p -> smatch bc' m b Ptop).
  {
    intros. destruct H as [S1 S2]. split; intros.
    eapply VM. eapply S1; eauto.
    eapply PM. eapply S2; eauto.
  }
(* Conclusions *)
  exists bc'; splitall.
- (* nostack *)
  red; simpl; intros. destruct (eq_block b sp). congruence.
  red; intros. elim n. eapply bc_stack; eauto.
- (* bc' sp is BCother *)
  simpl; apply dec_eq_true.
- (* other blocks *)
  intros; simpl; apply dec_eq_false; auto.
- (* values *)
  auto.
- (* genv *)
  apply genv_match_exten with bc; auto.
  simpl; intros. destruct (eq_block b sp); intuition congruence.
  simpl; intros. destruct (eq_block b sp); auto.
- (* romatch *)
  apply romatch_exten with bc; auto.
  simpl; intros. destruct (eq_block b sp); intuition auto with va.
- (* mmatch top *)
  constructor; simpl; intros.
  + destruct (eq_block b sp). congruence. elim n. eapply bc_stack; eauto.
  + rewrite QITree.gempty in H0; discriminate.
  + destruct (eq_block b sp).
    subst b. eapply SM. eapply mmatch_stack; eauto.
    eapply SM. eapply mmatch_nonstack; eauto.
  + destruct (eq_block b sp).
    subst b. eapply SM. eapply mmatch_stack; eauto.
    eapply SM. eapply mmatch_top; eauto.
  + red; simpl; intros. destruct (eq_block b sp).
    subst b. eapply mmatch_below; eauto. congruence.
    eapply mmatch_below; eauto.
Qed.

(** Construction 3: turn the stack into an invalid block, at private calls *)

Theorem hide_stack:
  forall {F V : Type} (ge : Genv.t F V) m sp bc rm am,
  genv_match bc ge ->
  romatch bc m rm ->
  mmatch bc m am ->
  bc sp = BCstack ->
  pge Nonstack am.(am_nonstack) ->
  exists bc',
     bc_nostack bc'
  /\ bc' sp = BCinvalid
  /\ (forall b, b <> sp -> bc' b = bc b)
  /\ (forall v x, vge (Ifptr Nonstack) x -> vmatch bc v x -> vmatch bc' v Vtop)
  /\ genv_match bc' ge
  /\ romatch bc' m rm
  /\ mmatch bc' m mtop.
Proof.
  intros until am; intros GENV RO MM SP NOLEAK.
(* Part 1: constructing bc' *)
  set (f := fun b => if eq_block b sp then BCinvalid else bc b).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    unfold f; intros.
    destruct (eq_block b1 sp); try discriminate.
    destruct (eq_block b2 sp); try discriminate.
    eapply bc_stack; eauto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    unfold f; intros.
    destruct (eq_block b1 sp); try discriminate.
    destruct (eq_block b2 sp); try discriminate.
    eapply bc_glob; eauto.
  }
  set (bc' := BC f F_stack F_glob). unfold f in bc'.

(* Part 2: matching wrt bc' *)
  assert (PM: forall b ofs p, pge Nonstack p -> pmatch bc b ofs p -> pmatch bc' b ofs Ptop).
  {
    intros. assert (pmatch bc b ofs Nonstack) by (eapply pmatch_ge; eauto).
    inv H1. constructor; simpl; destruct (eq_block b sp); congruence.
  }
  assert (VM: forall v x, vge (Ifptr Nonstack) x -> vmatch bc v x -> vmatch bc' v Vtop).
  {
    intros. apply vmatch_ifptr; intros. subst v.
    inv H0; inv H; eapply PM; eauto.
  }
  assert (SM: forall b p, pge Nonstack p -> smatch bc m b p -> smatch bc' m b Ptop).
  {
    intros. destruct H0 as [S1 S2]. split; intros.
    eapply VM with (x := Ifptr p). constructor; auto. eapply S1; eauto.
    eapply PM. eauto. eapply S2; eauto.
  }
(* Conclusions *)
  exists bc'; splitall.
- (* nostack *)
  red; simpl; intros. destruct (eq_block b sp). congruence.
  red; intros. elim n. eapply bc_stack; eauto.
- (* bc' sp is BCinvalid *)
  simpl; apply dec_eq_true.
- (* other blocks *)
  intros; simpl; apply dec_eq_false; auto.
- (* values *)
  auto.
- (* genv *)
  apply genv_match_exten with bc; auto.
  simpl; intros. destruct (eq_block b sp); intuition congruence.
  simpl; intros. destruct (eq_block b sp); congruence.
- (* romatch *)
  apply romatch_exten with bc; auto.
  simpl; intros. destruct (eq_block b sp); intuition auto with va.
- (* mmatch top *)
  constructor; simpl; intros.
  + destruct (eq_block b sp). congruence. elim n. eapply bc_stack; eauto.
  + rewrite QITree.gempty in H0; discriminate.
  + destruct (eq_block b sp). congruence.
    eapply SM. eauto. eapply mmatch_nonstack; eauto.
  + destruct (eq_block b sp). congruence.
    eapply SM. eauto. eapply mmatch_nonstack; eauto.
    red; intros; elim n. eapply bc_stack; eauto.
  + red; simpl; intros. destruct (eq_block b sp). congruence.
    eapply mmatch_below; eauto.
Qed.

(** Construction 4: restore the stack after a public call *)

Theorem return_from_public_call:
  forall {F V : Type} (ge : Genv.t F V)
         (caller callee: block_classification) bound sp e ae v m rm,
  bc_below caller bound ->
  callee sp = BCother ->
  caller sp = BCstack ->
  (forall b, Plt b bound -> b <> sp -> caller b = callee b) ->
  genv_match caller ge ->
  ematch caller e ae ->
  Ple bound (Mem.nextblock m) ->
  vmatch callee v Vtop ->
  romatch callee m rm ->
  mmatch callee m mtop ->
  genv_match callee ge ->
  bc_nostack callee ->
  exists bc,
      vmatch bc v Vtop
   /\ ematch bc e ae
   /\ romatch bc m rm
   /\ mmatch bc m mafter_public_call
   /\ genv_match bc ge
   /\ bc sp = BCstack
   /\ (forall b, Plt b sp -> bc b = caller b)    (* NB: redundant with the more general property below *)
   /\ (forall b, Plt b bound -> bc b = caller b) (* NB: redundant with the more general property below *)
   /\ (forall b, b <> sp -> bc b = callee b).
Proof.
  intros until rm; intros BELOW SP1 SP2 SAME GE1 EM BOUND RESM RM MM GE2 NOSTACK.
(* Constructing bc *)
  set (f := fun b => if eq_block b sp then BCstack else callee b).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    assert (forall b, f b = BCstack -> b = sp).
    { unfold f; intros. destruct (eq_block b sp); auto. eelim NOSTACK; eauto. }
    intros. transitivity sp; auto. symmetry; auto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    assert (forall b id, f b = BCglob id -> callee b = BCglob id).
    { unfold f; intros. destruct (eq_block b sp). congruence. auto. }
    intros. eapply (bc_glob callee); eauto.
  }
  set (bc := BC f F_stack F_glob). unfold f in bc.
  assert (INCR: bc_incr caller bc).
  {
    red; simpl; intros. destruct (eq_block b sp). congruence.
    symmetry; apply SAME; auto.
  }
(* Invariance properties *)
  assert (PM: forall b ofs p, pmatch callee b ofs p -> pmatch bc b ofs Ptop).
  {
    intros. assert (pmatch callee b ofs Ptop) by (eapply pmatch_top'; eauto).
    inv H0. constructor; simpl. destruct (eq_block b sp); congruence.
  }
  assert (VM: forall v x, vmatch callee v x -> vmatch bc v Vtop).
  {
    intros. assert (vmatch callee v0 Vtop) by (eapply vmatch_top; eauto).
    inv H0; constructor; eauto.
  }
  assert (SM: forall b p, smatch callee m b p -> smatch bc m b Ptop).
  {
    intros. destruct H; split; intros. eapply VM; eauto. eapply PM; eauto.
  }
(* Conclusions *)
  exists bc; splitall.
- (* result value *)
  eapply VM; eauto.
- (* environment *)
  eapply ematch_incr; eauto.
- (* romem *)
  apply romatch_exten with callee; auto.
  intros; simpl. destruct (eq_block b sp); intuition auto with va.
- (* mmatch *)
  constructor; simpl; intros.
  + (* stack *)
    apply ablock_init_sound. destruct (eq_block b sp).
    subst b. eapply SM. eapply mmatch_nonstack; eauto. congruence.
    elim (NOSTACK b); auto.
  + (* globals *)
    rewrite QITree.gempty in H0; discriminate.
  + (* nonstack *)
    destruct (eq_block b sp). congruence. eapply SM; auto. eapply mmatch_nonstack; eauto.
  + (* top *)
    eapply SM. eapply mmatch_top; eauto.
    destruct (eq_block b sp); congruence.
  + (* below *)
    red; simpl; intros. destruct (eq_block b sp).
    subst b. eapply mmatch_below; eauto. congruence.
    eapply mmatch_below; eauto.
- (* genv *)
  eapply genv_match_exten with caller; eauto.
  simpl; intros. destruct (eq_block b sp). intuition congruence.
  split; intros. rewrite SAME in H by eauto with va. auto.
  apply <- (proj1 GE2) in H. apply (proj1 GE1) in H. auto.
  simpl; intros. destruct (eq_block b sp). congruence.
  rewrite <- SAME; eauto with va.
- (* sp *)
  simpl. apply dec_eq_true.
- (* unchanged 1 *)
  simpl; intros. destruct (eq_block b sp). congruence.
  symmetry. apply SAME; auto. eapply Plt_trans. eauto. apply BELOW. congruence.
- (* unchanged 2 *)
  simpl; intros. destruct (eq_block b sp). congruence.
  symmetry. apply SAME; auto.
- (* unchanged 3 *)
  simpl; intros. destruct (eq_block b sp); congruence.
Qed.

(** Construction 5: restore the stack after a private call *)

Theorem return_from_private_call:
  forall {F V : Type} (ge : Genv.t F V) (caller callee: block_classification) bound sp e ae v m rm am,
  bc_below caller bound ->
  callee sp = BCinvalid ->
  caller sp = BCstack ->
  (forall b, Plt b bound -> b <> sp -> caller b = callee b) ->
  genv_match caller ge ->
  ematch caller e ae ->
  bmatch caller m sp am.(am_stack) ->
  Ple bound (Mem.nextblock m) ->
  vmatch callee v Vtop ->
  romatch callee m rm ->
  mmatch callee m mtop ->
  genv_match callee ge ->
  bc_nostack callee ->
  exists bc,
      vmatch bc v (Ifptr Nonstack)
   /\ ematch bc e ae
   /\ romatch bc m rm
   /\ mmatch bc m (mafter_private_call am)
   /\ genv_match bc ge
   /\ bc sp = BCstack
   /\ (forall b, Plt b sp -> bc b = caller b)     (* NB: redundant with the more general property below *)
   /\ (forall b, Plt b bound -> bc b = caller b)  (* NB: redundant with the more general property below *)
   /\ (forall b, b <> sp -> bc b = callee b).
Proof.
  intros until am; intros BELOW SP1 SP2 SAME GE1 EM CONTENTS BOUND RESM RM MM GE2 NOSTACK.
(* Constructing bc *)
  set (f := fun b => if eq_block b sp then BCstack else callee b).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    assert (forall b, f b = BCstack -> b = sp).
    { unfold f; intros. destruct (eq_block b sp); auto. eelim NOSTACK; eauto. }
    intros. transitivity sp; auto. symmetry; auto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    assert (forall b id, f b = BCglob id -> callee b = BCglob id).
    { unfold f; intros. destruct (eq_block b sp). congruence. auto. }
    intros. eapply (bc_glob callee); eauto.
  }
  set (bc := BC f F_stack F_glob). unfold f in bc.
  assert (INCR1: bc_incr caller bc).
  {
    red; simpl; intros. destruct (eq_block b sp). congruence.
    symmetry; apply SAME; auto.
  }
  assert (INCR2: bc_incr callee bc).
  {
    red; simpl; intros. destruct (eq_block b sp). congruence. auto.
  }

(* Invariance properties *)
  assert (PM: forall b ofs p, pmatch callee b ofs p -> pmatch bc b ofs Nonstack).
  {
    intros. assert (pmatch callee b ofs Ptop) by (eapply pmatch_top'; eauto).
    inv H0. constructor; simpl; destruct (eq_block b sp); congruence.
  }
  assert (VM: forall v x, vmatch callee v x -> vmatch bc v (Ifptr Nonstack)).
  {
    intros. assert (vmatch callee v0 Vtop) by (eapply vmatch_top; eauto).
    inv H0; constructor; eauto.
  }
  assert (SM: forall b p, smatch callee m b p -> smatch bc m b Nonstack).
  {
    intros. destruct H; split; intros. eapply VM; eauto. eapply PM; eauto.
  }
  assert (BSTK: bmatch bc m sp (am_stack am)).
  {
    apply bmatch_incr with caller; eauto.
  }
(* Conclusions *)
  exists bc; splitall.
- (* result value *)
  eapply VM; eauto.
- (* environment *)
  eapply ematch_incr; eauto.
- (* romem *)
  apply romatch_exten with callee; auto.
  intros; simpl. destruct (eq_block b sp); intuition auto with va.
- (* mmatch *)
  constructor; simpl; intros.
  + (* stack *)
    destruct (eq_block b sp).
    subst b. exact BSTK.
    elim (NOSTACK b); auto.
  + (* globals *)
    rewrite QITree.gempty in H0; discriminate.
  + (* nonstack *)
    destruct (eq_block b sp). congruence. eapply SM; auto. eapply mmatch_nonstack; eauto.
  + (* top *)
    destruct (eq_block b sp).
    subst. apply smatch_ge with (ab_summary (am_stack am)). apply BSTK. apply pge_lub_l.
    apply smatch_ge with Nonstack. eapply SM. eapply mmatch_top; eauto. apply pge_lub_r.
  + (* below *)
    red; simpl; intros. destruct (eq_block b sp).
    subst b. apply Pos.lt_le_trans with bound. apply BELOW. congruence. auto.
    eapply mmatch_below; eauto.
- (* genv *)
  eapply genv_match_exten; eauto.
  simpl; intros. destruct (eq_block b sp); intuition congruence.
  simpl; intros. destruct (eq_block b sp); congruence.
- (* sp *)
  simpl. apply dec_eq_true.
- (* unchanged 1 *)
  simpl; intros. destruct (eq_block b sp). congruence.
  symmetry. apply SAME; auto. eapply Plt_trans. eauto. apply BELOW. congruence.
- (* unchanged 2 *)
  simpl; intros. destruct (eq_block b sp). 
  + congruence.
  + erewrite SAME; auto.
- (* unchanged 3 *)
  simpl; intros. destruct (eq_block b sp); congruence.
Qed.

(** Construction 6: external call *)

Lemma bc_ext: forall (bc bc0: block_classification),
  (forall b, bc_img bc b = bc_img bc0 b)
  -> bc = bc0.
Proof.
  destruct bc, bc0. cbn.
  intros EQ.
  assert (EQ1: bc_img0 = bc_img). {
    apply Axioms.extensionality; auto.
  }
  subst.
  replace bc_glob0 with bc_glob by (apply Axioms.proof_irr; eauto).
  replace bc_stack0 with bc_stack by (apply Axioms.proof_irr; eauto).
  auto.
Qed.

Theorem external_call_match:
  forall {F V : Type} (ge : Genv.t F V) ef vargs m t vres m' bc rm am,
  external_call ef ge vargs m t vres m' ->
  genv_match bc ge ->
  (forall v, In v vargs -> vmatch bc v Vtop) ->
  romatch bc m rm ->
  mmatch bc m am ->
  bc_nostack bc ->
  exists bc',
     bc_incr bc bc'
  /\ (forall b, Plt b (Mem.nextblock m) -> bc' b = bc b)
  /\ vmatch bc' vres Vtop
  /\ genv_match bc' ge
  /\ romatch bc' m' rm
  /\ mmatch bc' m' mtop
  /\ bc_nostack bc'
  /\ (forall b ofs n, Mem.valid_block m b -> bc b = BCinvalid -> Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n)
  /\ ((forall b, Mem.valid_block m' b -> Mem.valid_block m b) -> bc' = bc).
Proof.
  intros until am; intros EC GENV ARGS RO MM NOSTACK.
  (* Part 1: using ec_mem_inject *)
  exploit (@external_call_mem_inject ef _ _ ge vargs m t vres m' (inj_of_bc bc) m vargs).
  apply inj_of_bc_preserves_globals; auto.
  exact EC.
  eapply mmatch_inj; eauto. eapply mmatch_below; eauto.
  revert ARGS. generalize vargs.
  induction vargs0; simpl; intros; constructor.
  eapply vmatch_inj; eauto. auto.
  intros (j' & vres' & m'' & EC' & IRES & IMEM & UNCH1 & UNCH2 & IINCR & ISEP).
  assert (JBELOW: forall b, Plt b (Mem.nextblock m) -> j' b = inj_of_bc bc b).
  {
    intros. destruct (inj_of_bc bc b) as [[b' delta] | ] eqn:EQ.
    eapply IINCR; eauto.
    destruct (j' b) as [[b'' delta'] | ] eqn:EQ'; auto.
    exploit ISEP; eauto. tauto.
  }
  (* Part 2: constructing bc' from j' *)
  set (f := fun b => if plt b (Mem.nextblock m)
                     then bc b
                     else match j' b with None => BCinvalid | Some _ => BCother end).
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    assert (forall b, f b = BCstack -> bc b = BCstack).
    { unfold f; intros. destruct (plt b (Mem.nextblock m)); auto. destruct (j' b); discriminate. }
    intros. apply (bc_stack bc); auto.
  }
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    assert (forall b id, f b = BCglob id -> bc b = BCglob id).
    { unfold f; intros. destruct (plt b (Mem.nextblock m)); auto. destruct (j' b); discriminate. }
    intros. eapply (bc_glob bc); eauto.
  }
  set (bc' := BC f F_stack F_glob). unfold f in bc'.
  assert (INCR: bc_incr bc bc').
  {
    red; simpl; intros. apply pred_dec_true. eapply mmatch_below; eauto.
  }
  assert (BC'INV: forall b, bc' b <> BCinvalid -> exists b' delta, j' b = Some(b', delta)).
  {
    simpl; intros. destruct (plt b (Mem.nextblock m)).
    exists b, 0. rewrite JBELOW by auto. apply inj_of_bc_valid; auto.
    destruct (j' b) as [[b' delta] | ].
    exists b', delta; auto.
    congruence.
  }

  (* Part 3: injection wrt j' implies matching with top wrt bc' *)
  assert (PMTOP: forall b b' delta ofs, j' b = Some (b', delta) -> pmatch bc' b ofs Ptop).
  {
    intros. constructor. simpl; unfold f.
    destruct (plt b (Mem.nextblock m)).
    rewrite JBELOW in H by auto. eapply inj_of_bc_inv; eauto.
    rewrite H; congruence.
  }
  assert (VMTOP: forall v v', Val.inject j' v v' -> vmatch bc' v Vtop).
  {
    intros. inv H; constructor. eapply PMTOP; eauto.
  }
  assert (SMTOP: forall b, bc' b <> BCinvalid -> smatch bc' m' b Ptop).
  {
    intros; split; intros.
  - exploit BC'INV; eauto. intros (b' & delta & J').
    exploit Mem.load_inject. eexact IMEM. eauto. eauto. intros (v' & A & B).
    eapply VMTOP; eauto.
  - exploit BC'INV; eauto. intros (b'' & delta & J').
    exploit Mem.loadbytes_inject. eexact IMEM. eauto. eauto. intros (bytes & A & B).
    inv B. inv H3. inv H7. eapply PMTOP; eauto.
  }
  (* Conclusions *)
  exists bc'; splitall.
- (* incr *)
  exact INCR.
- (* unchanged *)
  simpl; intros. apply pred_dec_true; auto.
- (* vmatch res *)
  eapply VMTOP; eauto.
- (* genv match *)
  apply genv_match_exten with bc; auto.
  simpl; intros; split; intros.
  rewrite pred_dec_true by (eapply mmatch_below; eauto with va). auto.
  destruct (plt b (Mem.nextblock m)). auto. destruct (j' b); congruence.
  simpl; intros. rewrite pred_dec_true by (eapply mmatch_below; eauto with va). auto.
- (* romatch m' *)
  red; simpl; intros. destruct (plt b (Mem.nextblock m)).
  exploit RO; eauto. intros (R & Q).
  split; auto.
  intros ab X. destruct (R _ X) as [R0 P]; eauto. split; auto.
  + apply bmatch_incr with bc; auto. apply bmatch_ext with m; auto.
  intros. eapply external_call_readonly with (m2 := m'); eauto.
  + intros; red; intros; elim (Q ofs).
  eapply external_call_max_perm with (m2 := m'); eauto.
  + destruct (j' b); congruence.
- (* mmatch top *)
  constructor; simpl; intros.
  + apply ablock_init_sound. apply SMTOP. simpl; congruence.
  + rewrite QITree.gempty in H0; discriminate.
  + apply SMTOP; auto.
  + apply SMTOP; auto.
  + red; simpl; intros. destruct (plt b (Mem.nextblock m)).
    eapply Pos.lt_le_trans. eauto. eapply external_call_nextblock; eauto.
    destruct (j' b) as [[bx deltax] | ] eqn:J'.
    eapply Mem.valid_block_inject_1; eauto.
    congruence.
- (* nostack *)
  red; simpl; intros. destruct (plt b (Mem.nextblock m)).
  apply NOSTACK; auto.
  destruct (j' b); congruence.
- (* unmapped blocks are invariant *)
  intros. eapply Mem.loadbytes_unchanged_on_1; auto.
  apply UNCH1; auto. intros; red. unfold inj_of_bc; rewrite H0; auto.
- (* equality of bc *) 
  intros IMP.
  apply bc_ext. unfold bc'. cbn.
  intros b.
  destruct (plt b (Mem.nextblock m)); auto.
  case (block_class_eq (bc b) BCinvalid).
  2: { intros H. exploit mmatch_below; eauto.
       contradiction. }
  intros INV.
  destruct (j' b) as [(b2,z)|] eqn: J'; auto.
  generalize (ISEP b b2 z). unfold inj_of_bc.
  rewrite INV.
  intros NVALID.
  eapply Mem.mi_freeblocks in IMEM.
  + erewrite IMEM in J'. congruence.
  + intro X; apply IMP in X. tauto.
Qed.

(** ** Semantic invariant *)

Section BUILTINS.

(* Preservation of the stack invariant *)
Inductive stack_preserving (bc  : block_classification) m  bound
                           (bc' : block_classification) m' bound' : Prop :=
  stack_preserving_intro
    (P_BC:   forall b, Plt b bound -> bc' b = bc b)
    (P_LOAD: forall b ofs n bytes,
               Plt b bound -> bc b = BCinvalid -> n >= 0 ->
               Mem.loadbytes m' b ofs n = Some bytes ->
               Mem.loadbytes m  b ofs n = Some bytes)
    (P_BOUND: Ple bound bound')
    .

Lemma stack_preserving_refl bc m bound:
  stack_preserving bc m bound bc m bound.
Proof.
  constructor; auto using Ple_refl.
Qed.

Lemma storev_stack_preserving chunk m addr v m' bc aaddr bound
  (STORE: Mem.storev chunk m addr v = Some m')
  (MATCH: vmatch bc addr aaddr):
  stack_preserving bc m bound bc m' bound.
Proof.
  constructor; auto using Ple_refl.
  destruct addr; simpl in STORE; try discriminate STORE.
  assert (A: pmatch bc b i Ptop)
    by (inv MATCH; eapply pmatch_top'; eauto).
  inv A.
  intros. symmetry; rewrite <- H3.
  eapply Mem.loadbytes_store_other; eauto. left; congruence.
Qed.

Lemma storebytes_stack_preserving m b ofs bytes m' bc aaddr bound
  (STORE: Mem.storebytes m b (Ptrofs.unsigned ofs) bytes = Some m')
  (MATCH: vmatch bc (Vptr b ofs) aaddr):
  stack_preserving bc m bound bc m' bound.
Proof.
  constructor; auto using Ple_refl.
  assert (A: pmatch bc b ofs Ptop)
    by (inv MATCH; eapply pmatch_top'; eauto).
  inv A.
  intros. symmetry; rewrite <- H3.
  eapply Mem.loadbytes_storebytes_other; eauto. left; congruence.
Qed.

(** returns [true] if [ef] is translated to default *)
Definition is_tr_default (ef: external_function) (args: list (builtin_arg reg)) :=
  match ef, args with
  | EF_vload _, _ :: nil
  | EF_vstore _, _ :: _ :: nil
  | EF_memcpy _, _ :: _ :: nil
  | EF_annot_val _ _ _, _ :: nil => false
  | (EF_annot _ _ _ | EF_debug _ _ _ | EF_profiling _ _ | EF_observe _), _ => false
  | (EF_builtin name sg | EF_runtime name sg), _ =>
      match lookup_builtin_function name sg with
      | Some bf => false
      | None => true
      end
  | _, _ => true
  end.

(** returns [true] if [ef] do never assign [bc] (see [sound_exec_builtin_aux]) *)
Definition bc_unchanged_builtin (ef: external_function): bool :=
  match ef with
  (* we safely ignore the arguments *)
<<<<<<< HEAD
  | EF_vload _ | EF_vstore _ | EF_memcpy _ _ | EF_annot_val _ _ _ | EF_observe _ => true
=======
  | EF_vload _ | EF_vstore _ | EF_memcpy _ | EF_annot_val _ _ _ => true
>>>>>>> origin/chamois-merge-btlmemcpy
  | _ => negb (is_tr_default ef nil)
  end.

Lemma sound_exec_builtin_aux
  (genF genV : Type) (ge : Genv.t genF genV)
  (rm : romem) sp bc e ae m am ef args vargs res vres m' t
  (EM: ematch  bc e ae)
  (RO: romatch bc m rm)
  (MM: mmatch  bc m am)
  (GE: genv_match bc ge)
  (SP: bc sp = BCstack)
  (EVAL : eval_builtin_args ge (fun r => e#r) (Vptr sp Ptrofs.zero) m args vargs)
  (CALL : external_call ef ge vargs m t vres m'):
  let e'  := regmap_setres res vres e in
  exists bc' ae' am',
    transfer_builtin ae am rm ef args res = VA.State ae' am' /\
    ematch  bc' e' ae' /\
    romatch bc' m' rm  /\
    mmatch  bc' m' am' /\
    genv_match bc' ge  /\
    bc' sp = BCstack   /\
    stack_preserving bc m sp bc' m' sp /\
    (bc_unchanged_builtin ef = true -> bc'=bc) /\
    (forall b, Plt b (Mem.nextblock m) -> bc' b = bc b).
Proof.
  Local Ltac intro_goal bc :=
    eexists bc, _, _; split; [reflexivity|];
    repeat (apply conj; [auto|]);
    (only 1 : apply set_builtin_res_sound);
    auto using stack_preserving_refl.

  assert (SPVALID: Plt sp (Mem.nextblock m)) by (eapply mmatch_below; eauto with va).
  (* The default case *)
  assert (UNCHANGED: is_tr_default ef args = true -> bc_unchanged_builtin ef = false). {
    destruct ef; simpl in *; try congruence; try (inv EVAL); try (inv CALL); 
    try (do 3 (try (match goal with
     | H: (list_forall2 _ _ _) |- _ => inv H
     end)); auto; fail).
   all: unfold builtin_or_external_sem in *; repeat autodestruct.
  }
  set (tr := transfer_builtin ae am rm ef args res).
  set (Goal := _).
  assert (DEFAULT: is_tr_default ef args = true -> tr = transfer_builtin_default ae am rm args res -> Goal);
  subst Goal. {
    intro ASSIGNS. intros ->; unfold transfer_builtin_default, analyze_call.
    set (aargs := map (abuiltin_arg ae am rm) args).
    assert (ARGS: list_forall2 (vmatch bc) vargs aargs) by (eapply abuiltin_args_sound; eauto).
    destruct (pincl (am_nonstack am) Nonstack &&
              forallb (fun av => vpincl av Nonstack) aargs)
          eqn: NOLEAK.
    - (* private builtin call *)
      InvBooleans. rewrite forallb_forall in H0.
      exploit (hide_stack ge); eauto. apply pincl_ge; auto.
      intros (bc1 & A & B & C & D & E & F & G).
      exploit (external_call_match ge); eauto.
      intros. exploit list_forall2_in_left; eauto. intros (av & U & V).
      eapply D; eauto with va. apply vpincl_ge. apply H0; auto.
      intros (bc2 & J & K & L & M & N & O & P & Q & _).
      exploit (return_from_private_call ge bc bc2); eauto.
      ** eapply mmatch_below; eauto.
      ** rewrite K; auto.
      ** intros. rewrite K; auto. rewrite C; auto.
      ** apply bmatch_inv with m. eapply mmatch_stack; eauto.
        intros. apply Q; auto.
      ** eapply external_call_nextblock; eauto.
      ** intros (bc3 & U & V & W & X & Y & Z & U1 & U2 & _).
       intro_goal bc3.
       + constructor; intros; auto using Ple_refl.
         rewrite <- Q. assumption.
         * red. eapply Plt_trans; eauto.
         * rewrite C; auto with ordered_type.
       + rewrite UNCHANGED; try congruence.
    - (* public builtin call *)
      exploit (anonymize_stack ge); eauto.
      intros (bc1 & A & B & C & D & E & F & G).
      exploit (external_call_match ge); eauto.
      intros. exploit list_forall2_in_left; eauto. intros (av & U & V). eapply D; eauto with va.
      intros (bc2 & J & K & L & M & N & O & P & Q & _).
      exploit (return_from_public_call ge bc bc2); eauto.
      eapply mmatch_below; eauto.
      rewrite K; auto.
      intros. rewrite K; auto. rewrite C; auto.
      eapply external_call_nextblock; eauto.
      intros (bc3 & U & V & W & X & Y & Z & AA & AB & _).
      intro_goal bc3.
      + constructor; intros; auto using Ple_refl.
        rewrite <- Q. assumption.
        * red. eapply Plt_trans; eauto.
        * rewrite C; auto with ordered_type.
      + rewrite UNCHANGED; congruence.
  }
  unfold transfer_builtin in tr.
  destruct ef; simpl in *; auto.
  1-2: (* builtin function *) red in CALL;
    destruct (lookup_builtin_function name sg) as [bf|] eqn:LK; auto;
    inv CALL; clear DEFAULT;
    intro_goal bc;
    destruct (eval_static_builtin_function ae am rm bf args) as [av|] eqn:ES; auto; [
      eapply eval_static_builtin_function_sound; eauto
    | set (aargs := map (abuiltin_arg ae am rm) args); 
      replace (map (abuiltin_arg ae am rm) args) with aargs in ES; auto;
      assert (ARGS: list_forall2 (vmatch bc) vargs aargs) by (eapply abuiltin_args_sound; eauto);
      exploit (bs_inject _ (builtin_function_sem bf)); [
        eapply vmatch_list_inj; eapply ARGS
      | rewrite H; simpl; intros INJ; eapply vmatch_inj_top; eauto ] ].
  - (* volatile load *)
    inv EVAL; auto. inv H0; auto.
    inv CALL. rename H1 into LOAD.
    exploit (abuiltin_arg_sound ge); eauto. intros VM1.
    intro_goal bc.
    inv LOAD.
    + (* true volatile access *)
      assert (V: vmatch bc v (Ifptr Glob)).
      { inv H2; simpl in *; constructor. econstructor. eapply GE; eauto. }
      destruct (va_strict tt). apply vmatch_lub_r. apply vnormalize_sound. auto.
      apply vnormalize_sound. eapply vmatch_ge; eauto. constructor. constructor.
    + (* normal memory access *)
      exploit loadv_sound; eauto. simpl; eauto. intros V.
      destruct (va_strict tt).
      apply vmatch_lub_l. auto.
      eapply vnormalize_cast; eauto. eapply vmatch_top; eauto.
  - (* volatile store *)
    inv EVAL; auto. inv H0; auto. inv H2; auto.
    inv CALL. rename H7 into STORE.
    exploit (abuiltin_arg_sound ge). eauto. eauto. eauto. eauto. eauto. eexact H.  intros VM1.
    exploit (abuiltin_arg_sound ge). eauto. eauto. eauto. eauto. eauto. eexact H1. intros VM2.
    inv STORE.
    + (* true volatile access *)
      intro_goal bc.
      * constructor.
      * apply mmatch_lub_l; auto.
    + (* normal memory access *)
      intro_goal bc.
      * constructor.
      * eapply romatch_store; eauto.
      * apply mmatch_lub_r. eapply storev_sound; eauto. auto.
      * eapply storev_stack_preserving with (addr := Vptr b ofs); eauto.
  - (* memcpy *)
    inv EVAL; auto. inv H0; auto. inv H2; auto.
    inv CALL; simpl in *. { (* sz = 0 *) 
      intro_goal bc. constructor.
    }
    exploit (abuiltin_arg_sound ge). eauto. eauto. eauto. eauto. eauto. eexact H.  intros VM1.
    exploit (abuiltin_arg_sound ge). eauto. eauto. eauto. eauto. eauto. eexact H1. intros VM2.
    intro_goal bc.
    + constructor.
    + simpl. eapply romatch_storebytes; eauto.
    + eapply storebytes_sound; eauto.
      * apply match_aptr_of_aval; auto.
      * eapply Mem.loadbytes_length; eauto.
      * intros. eapply loadbytes_sound; eauto. apply match_aptr_of_aval; auto.
    + eapply storebytes_stack_preserving; eauto.
  - (* annot *)
    inv CALL. intro_goal bc. constructor.
  - (* annot val *)
    inv EVAL; auto. inv H0; auto.
    inv CALL. intro_goal bc.
    eapply abuiltin_arg_sound; eauto.
  - (* observe *)
    inv CALL. intro_goal bc. constructor.
  - (* debug *)
    inv CALL. intro_goal bc. constructor.
  - (* profiling *)
    inv CALL. intro_goal bc. constructor.
Qed.

Lemma sound_exec_builtin
  (genF genV : Type) (ge : Genv.t genF genV)
  (rm : romem) sp bc e ae m am ef args vargs res vres m' t
  (EM: ematch  bc e ae)
  (RO: romatch bc m rm)
  (MM: mmatch  bc m am)
  (GE: genv_match bc ge)
  (SP: bc sp = BCstack)
  (EVAL : eval_builtin_args ge (fun r => e#r) (Vptr sp Ptrofs.zero) m args vargs)
  (CALL : external_call ef ge vargs m t vres m'):
  let e'  := regmap_setres res vres e in
  exists bc' ae' am',
    transfer_builtin ae am rm ef args res = VA.State ae' am' /\
    ematch  bc' e' ae' /\
    romatch bc' m' rm  /\
    mmatch  bc' m' am' /\
    genv_match bc' ge  /\
    bc' sp = BCstack   /\
    stack_preserving bc m sp bc' m' sp.
Proof.
  intros; exploit sound_exec_builtin_aux; eauto.
  intros (bc' & ae' & am' & TR & ? & ? & ? & ? & ? & ? & ?).
  do 3 eexists; intuition eauto.
Qed.

End BUILTINS.

Definition vc_for {F} (p: AST.program (AST.fundef F) unit): va_ctx := mk_va_ctx (defmap_for p) (romem_for p).

Section SOUNDNESS.

Variable relax: bool.
Variable cu prog: program.
(* Variable LINK: linkorder cu prog. (* Hypothesis moved directly in lemma *) *)
Let ge := Genv.globalenv prog.
Let vc := vc_for cu.

Inductive sound_stack: block_classification -> list stackframe -> mem -> block -> Prop :=
  | sound_stack_nil: forall bc m bound,
      sound_stack bc nil m bound
  | sound_stack_public_call:
      forall (bc: block_classification) res f sp pc e stk m bound bc' bound' ae
        (STK: sound_stack bc' stk m sp)
        (INCR: Ple bound' bound)
        (BELOW: bc_below bc' bound')
        (SP: bc sp = BCother)
        (SP': bc' sp = BCstack)
        (SAME: forall b, Plt b bound' -> b <> sp -> bc b = bc' b)
        (GE: genv_match bc' ge)
        (AN: VA.ge (analyze relax vc f)!!pc (VA.State (AE.set res Vtop ae) mafter_public_call))
        (EM: ematch bc' e ae),
      sound_stack bc (Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk) m bound
  | sound_stack_private_call:
     forall (bc: block_classification) res f sp pc e stk m bound bc' bound' ae am
        (STK: sound_stack bc' stk m sp)
        (INCR: Ple bound' bound)
        (BELOW: bc_below bc' bound')
        (SP: bc sp = BCinvalid)
        (SP': bc' sp = BCstack)
        (SAME: forall b, Plt b bound' -> b <> sp -> bc b = bc' b)
        (GE: genv_match bc' ge)
        (AN: VA.ge (analyze relax vc f)!!pc (VA.State (AE.set res (Ifptr Nonstack) ae) (mafter_private_call am)))
        (EM: ematch bc' e ae)
        (CONTENTS: bmatch bc' m sp am.(am_stack)),
      sound_stack bc (Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk) m bound.

Inductive sound_state_base (bc: block_classification): state -> Prop :=
  | sound_regular_state:
      forall s f sp pc e m ae am
        (STK: sound_stack bc s m sp)
        (AN: (analyze relax vc f)!!pc = VA.State ae am)
        (EM: ematch bc e ae)
        (RO: romatch bc m vc)
        (MM: mmatch bc m am)
        (GE: genv_match bc ge)
        (SP: bc sp = BCstack),
      sound_state_base bc (State s f (Vptr sp Ptrofs.zero) pc e m)
  | sound_call_state:
      forall s fd args m
        (STK: sound_stack bc s m (Mem.nextblock m))
        (ARGS: forall v, In v args -> vmatch bc v Vtop)
        (RO: romatch bc m vc)
        (MM: mmatch bc m mtop)
        (GE: genv_match bc ge)
        (NOSTK: bc_nostack bc),
      sound_state_base bc (Callstate s fd args m)
  | sound_return_state:
      forall s v m
        (STK: sound_stack bc s m (Mem.nextblock m))
        (RES: vmatch bc v Vtop)
        (RO: romatch bc m vc)
        (MM: mmatch bc m mtop)
        (GE: genv_match bc ge)
        (NOSTK: bc_nostack bc),
      sound_state_base bc (Returnstate s v m)
  | sound_call_known_EF:
      forall res f sp pc rs stk m v av ae am args name sg bf
        (STK: sound_stack bc stk m sp)
        (AN: VA.ge (analyze relax vc f)!!pc (VA.State (AE.set res av ae) am))
        (EM : ematch bc rs ae)
        (RO : romatch bc m vc)
        (MM : mmatch bc m am)
        (GE : genv_match bc ge)
        (SP : bc sp = BCstack)
        (LOOKUP: lookup_builtin_function name sg = Some bf)
        (AV : aval_of_val v = Some av)
        (SEM : builtin_function_sem bf (map val_of_aval (aregs ae args)) = Some v),
        sound_state_base bc (Callstate (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk) (External (EF_runtime name sg)) (rs ## args) m)
  | sound_return_known_EF:
      forall res f sp pc rs stk m v av ae am
        (STK: sound_stack bc stk m sp)
        (AN: VA.ge (analyze relax vc f)!!pc (VA.State (AE.set res av ae) am))
        (EM : ematch bc rs ae)
        (RO : romatch bc m vc)
        (MM : mmatch bc m am)
        (GE : genv_match bc ge)
        (SP : bc sp = BCstack)
        (AV : aval_of_val v = Some av),
        sound_state_base bc (Returnstate (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk) v m)
   .

(** Properties of the [sound_stack] invariant on call stacks. *)

Lemma sound_stack_ext:
  forall m' bc stk m bound,
  sound_stack bc stk m bound ->
  (forall b ofs n bytes,
       Plt b bound -> bc b = BCinvalid -> n >= 0 ->
       Mem.loadbytes m' b ofs n = Some bytes ->
       Mem.loadbytes m b ofs n = Some bytes) ->
  sound_stack bc stk m' bound.
Proof.
  induction 1; intros INV.
- constructor.
- assert (Plt sp bound') by eauto with va.
  eapply sound_stack_public_call; eauto. apply IHsound_stack; intros.
  apply INV. extlia. rewrite SAME; auto with ordered_type. extlia. auto. auto.
- assert (Plt sp bound') by eauto with va.
  eapply sound_stack_private_call; eauto. apply IHsound_stack; intros.
  apply INV. extlia. rewrite SAME; auto with ordered_type. extlia. auto. auto.
  apply bmatch_ext with m; auto. intros. apply INV. extlia. auto. auto. auto.
Qed.

Lemma sound_stack_new_bound:
  forall bc stk m bound bound',
  sound_stack bc stk m bound ->
  Ple bound bound' ->
  sound_stack bc stk m bound'.
Proof.
  intros. inv H.
- constructor.
- eapply sound_stack_public_call with (bound' := bound'0); eauto. extlia.
- eapply sound_stack_private_call with (bound' := bound'0); eauto. extlia.
Qed.

Lemma sound_stack_exten:
  forall bc stk m bound (bc1: block_classification),
  sound_stack bc stk m bound ->
  (forall b, Plt b bound -> bc1 b = bc b) ->
  sound_stack bc1 stk m bound.
Proof.
  intros. inv H.
- constructor.
- assert (Plt sp bound') by eauto with va.
  eapply sound_stack_public_call; eauto.
  rewrite H0; auto. extlia.
  intros. rewrite H0; auto. extlia.
- assert (Plt sp bound') by eauto with va.
  eapply sound_stack_private_call; eauto.
  rewrite H0; auto. extlia.
  intros. rewrite H0; auto. extlia.
Qed.

Lemma sound_stack_preserved stk bc m bound bc' m' bound':
  sound_stack bc  stk m  bound ->
  stack_preserving bc m bound bc' m' bound' ->
  sound_stack bc' stk m' bound'.
Proof.
  intro S; inversion 1.
  apply sound_stack_ext with (m' := m') in S.
    2:exact P_LOAD.
  apply sound_stack_exten with (bc1 := bc') in S.
    2:exact P_BC.
  apply sound_stack_new_bound with (bound' := bound') in S.
    2:exact P_BOUND.
  exact S.
Qed.

Lemma sound_stack_inv:
  forall m' bc stk m bound,
  sound_stack bc stk m bound ->
  (forall b ofs n, Plt b bound -> bc b = BCinvalid -> n >= 0 -> Mem.loadbytes m' b ofs n = Mem.loadbytes m b ofs n) ->
  sound_stack bc stk m' bound.
Proof.
  intros. eapply sound_stack_ext; eauto. intros. rewrite <- H0; auto.
Qed.

Lemma sound_stack_storev:
  forall chunk m addr v m' bc aaddr stk bound,
  Mem.storev chunk m addr v = Some m' ->
  vmatch bc addr aaddr ->
  sound_stack bc stk m bound ->
  sound_stack bc stk m' bound.
Proof.
  intros; exploit sound_stack_preserved; eauto.
  eapply storev_stack_preserving; eauto.
Qed.

Lemma sound_stack_free:
  forall m b lo hi m' bc stk bound,
  Mem.free m b lo hi = Some m' ->
  sound_stack bc stk m bound ->
  sound_stack bc stk m' bound.
Proof.
  intros. eapply sound_stack_ext; eauto. intros.
  eapply Mem.loadbytes_free_2; eauto.
Qed.

(** ** Preservation of the semantic invariant by one step of execution *)

Lemma sound_succ_state:
  forall bc pc ae am instr ae' am'  s f sp pc' e' m'
  (ANALYZE : (analyze relax vc f)!!pc = VA.State ae am)
  (INSTR : f.(fn_code)!pc = Some instr)
  (TRANSFER : In (pc', (VA.State ae' am')) (transfer f vc pc ae am))
  (EM : ematch bc e' ae')
  (MM : mmatch bc m' am')
  (RO : romatch bc m' vc)
  (GENV : genv_match bc ge)
  (BC : bc sp = BCstack)
  (STACK : sound_stack bc s m' sp),
  sound_state_base bc (State s f (Vptr sp Ptrofs.zero) pc' e' m').
Proof.
  intros. exploit analyze_succ; eauto. intros (ae'' & am'' & AN'' & EM'' & MM'').
  econstructor; eauto.
Qed.

Lemma filter_condition_sound bc rs cond args ae m
    (EMATCH : ematch bc rs ae)
    (COND : eval_condition cond (rs ## args) m = Some true):
  ematch bc rs (filter_condition cond args ae).
Proof.
  unfold filter_condition.
  apply ematch_restrict_multiple. 2: assumption.
  apply filter_static_condition_sound with (m := m). 2: assumption.
  apply ValueAnalysis.aregs_sound.
  assumption.
Qed.

Lemma transfer_condition_sound_true:
  forall bc (cond : condition) (args : list reg) rs ae m am
         (EVAL : eval_condition cond (rs ## args) m = Some true)
         (EMATCH : ematch bc rs ae)
         (MMATCH : mmatch bc m am),
  exists ae', (fst (transfer_condition cond args ae am)) =
                (VA.State ae' am) /\
                (ematch bc rs ae').
Proof.
  intros. unfold transfer_condition.
  assert (list_forall2 (vmatch bc) (rs ## args) (aregs ae args)) as AMATCH by auto with va.
  pose proof (eval_static_condition_sound bc cond (rs ## args) m (aregs ae args) AMATCH) as SOUND.
  rewrite EVAL in SOUND. inv SOUND; cbn.
  - eexists; eauto.
  - destruct (va_strict tt); cbn; eexists; eauto.
  - eexists. split. reflexivity.
    apply filter_condition_sound with (m := m); assumption.
Qed.

Lemma transfer_condition_sound_false:
  forall bc (cond : condition) (args : list reg) rs ae m am
         (EVAL : eval_condition cond (rs ## args) m = Some false)
         (EMATCH : ematch bc rs ae)
         (MMATCH : mmatch bc m am),
  exists ae', (snd (transfer_condition cond args ae am)) =
                (VA.State ae' am) /\
                (ematch bc rs ae').
Proof.
  intros. unfold transfer_condition.
  assert (list_forall2 (vmatch bc) (rs ## args) (aregs ae args)) as AMATCH by auto with va.
  pose proof (eval_static_condition_sound bc cond (rs ## args) m (aregs ae args) AMATCH) as SOUND.
  rewrite EVAL in SOUND. inv SOUND; cbn.
  - eexists; eauto.
  - destruct (va_strict tt); cbn ; eexists; eauto.
  - eexists. split. reflexivity.
    apply filter_condition_sound with (m := m). assumption.
    rewrite eval_negate_condition. rewrite EVAL. reflexivity.
Qed.

(** Returns [true] if [analyze] do never assign [bc] from [st] (see [sound_step_base])

   This information is useful for the CSE: it enables to store abstract values in the CSE (numbering) domain,
   and proves that there are preserved, while stepping from such a [st].

*)

Definition bc_known_EF (st: state): bool :=
  match st with
  | State _ f _ pc rs _ =>
     match (fn_code f)!pc with
     | Some (Icall _ ros _ _ _) =>
       match find_function ge ros rs with
       | Some (External(EF_runtime name sg)) =>
         match lookup_builtin_function name sg with
         | Some _ => true
         | _ => false
         end
       | _ => false
       end
     | _ => false
     end
  | _ => false
  end.

(** Specifies how [analyze] assign [bc] into [bc'] from [st] (see [sound_step_base])

   This information is useful for the CSE: it enables to store abstract values in the CSE (numbering) domain,
   and proves that there are preserved (including those involving romem), while stepping from such a [st].

*)

Definition bc_changed (st: state) (bc' bc: block_classification) : Prop :=
  match st with
  | State _ f sp pc _ _ =>
     match (fn_code f)!pc with
     | Some (Itailcall _ _ _) | Some (Ireturn _) => True
     | Some (Ibuiltin ef _ _ _) => bc_unchanged_builtin ef = true -> bc' = bc
     | Some (Icall _ _ _ _ _) => bc_known_EF st = true -> 
         forall sp0 b, sp = (Vptr sp0 Ptrofs.zero) -> b <> sp0 -> bc' b = bc b
     | _ => true = true -> bc' = bc
     end
  | Callstate _ (External (EF_runtime name sg)) _ _ =>
     (* NB: we could generalize this condition for any [ef] that does not allocate memory
        -- see last condition of [external_call_match] *)
     match lookup_builtin_function name sg with
     | Some _ => bc' = bc
     | _ => True
     end
  | Returnstate (Stackframe res _ sp _ rs :: _) _ _ =>
        forall sp0, sp = (Vptr sp0 Ptrofs.zero) -> bc' sp0 = BCstack /\ forall b, b <> sp0 -> bc' b = bc b
  | _ => True
  end.

Theorem sound_step_base bc st t st'
  (STEP: RTL.step ge st t st')
  (SOUND: sound_state_base bc st)
  (LINK: linkorder cu prog) 
  : exists bc', sound_state_base bc' st' /\ bc_changed st bc' bc.
Proof.
  destruct STEP; inv SOUND; cbn; try rewrite H.

- (* nop *)
  eexists; split; auto.
  eapply sound_succ_state; eauto. simpl; auto.
  unfold transfer; rewrite H. constructor; auto.

- (* op *)
  eexists; split; auto.
  eapply sound_succ_state; eauto. simpl; auto.
  { unfold transfer; rewrite H. constructor; eauto. }
  apply ematch_update; auto. eapply eval_static_operation_sound; eauto with va.

- (* load *)
  eexists; split; auto.
  destruct trap; inv H0.
  + eapply sound_succ_state; eauto. simpl; auto.
    { unfold transfer; rewrite H. constructor; eauto. }
    apply ematch_update; auto. eapply loadv_sound; eauto with va.
    eapply eval_static_addressing_sound; eauto with va.
  + eapply sound_succ_state; eauto. simpl; auto.
    { unfold transfer; rewrite H. constructor; eauto. }
    apply ematch_update; auto.
    eapply vmatch_top.
    eapply loadv_sound; try eassumption.
    eapply eval_static_addressing_sound; eauto with va.
  + eapply sound_succ_state; eauto. simpl; auto.
    { unfold transfer; rewrite H. constructor; eauto. }
    apply ematch_update; auto. econstructor.
- (* store *)
  eexists; split; auto.
  exploit eval_static_addressing_sound; eauto with va. intros VMADDR.
  eapply sound_succ_state; eauto. simpl; auto.
  { unfold transfer; rewrite H. constructor; eauto. }
  eapply storev_sound; eauto.
  destruct a; simpl in H1; try discriminate. eapply romatch_store; eauto.
  eapply sound_stack_storev; eauto.

- (* call *)
  assert (TR: transfer f vc pc ae am = (pc', (transfer_call vc ros ae am args res)) :: nil).
  { unfold transfer; rewrite H; constructor; eauto. }
  unfold transfer_call, analyze_call in TR.
  destruct analyze_known_runtime_call eqn: KNOWN.
  { (* known runtime function *)
    revert KNOWN.
    unfold analyze_known_runtime_call. do 2 autodestruct.
    intros SEM KNOWN AV.
    eapply is_known_runtime_function_sound in KNOWN; eauto.
    destruct KNOWN as (name & sg & FD & LOOKUP). subst.
    exploit analyze_successor; eauto.
    { rewrite TR. constructor. reflexivity. }
    exists bc; split; auto.
    intros; eapply sound_call_known_EF; eauto.
  }
  destruct (pincl (am_nonstack am) Nonstack &&
            forallb (fun av => vpincl av Nonstack) (aregs ae args)) eqn:NOLEAK.
+ (* private call *)
  InvBooleans.
  exploit analyze_successor; eauto.
  { rewrite TR. constructor. reflexivity. }
  exploit (hide_stack ge); eauto. { apply pincl_ge; auto. }
  intros (bc' & A & B & C & D & E & F & G) GE'.
  exists bc'; split.
  * eapply sound_call_state; eauto.
    ** eapply sound_stack_private_call with (bound' := Mem.nextblock m) (bc' := bc); eauto.
       apply Ple_refl.
       eapply mmatch_below; eauto.
       eapply mmatch_stack; eauto.
    ** intros. exploit list_in_map_inv; eauto. intros (r & P & Q). subst v.
       apply D with (areg ae r).
       rewrite forallb_forall in H2. apply vpincl_ge.
       apply H2. apply in_map; auto.
       auto with va.
 * simplify_option. inv H4; auto.
+ (* public call *)
  exploit analyze_successor; eauto.
  { rewrite TR. constructor. reflexivity. }
  exploit (anonymize_stack ge); eauto.
  intros (bc' & A & B & C & D & E & F & G) GE'.
  exists bc'; split. 
  * eapply sound_call_state; eauto.
    ** eapply sound_stack_public_call with (bound' := Mem.nextblock m) (bc' := bc); eauto.
       apply Ple_refl.
       eapply mmatch_below; eauto.
    ** intros. exploit list_in_map_inv; eauto. intros (r & P & Q). subst v.
       apply D with (areg ae r). auto with va.
  * simplify_option. inv H2; auto.

- (* tailcall *)
  exploit (anonymize_stack ge); eauto.
  intros (bc' & A & B & C & D & E & F & G).
  eexists; split; try_simplify_someHyps. intros; eapply sound_call_state; eauto.
  erewrite Mem.nextblock_free by eauto.
  apply sound_stack_new_bound with stk.
  apply sound_stack_exten with bc.
  eapply sound_stack_free; eauto.
  intros. apply C. apply Plt_ne; auto.
  apply Plt_Ple. eapply mmatch_below; eauto. congruence.
  intros. exploit list_in_map_inv; eauto. intros (r & P & Q). subst v.
  apply D with (areg ae r). auto with va.
  eapply romatch_free; eauto.
  eapply mmatch_free; eauto.

- (* builtin *)
  exploit sound_exec_builtin_aux; eauto.
  intros (bc' & ae' & am' & TR & ? & ? & ? & ? & ? & ? & ? & ?).
  exists bc'; split; auto.
  eapply sound_succ_state; eauto.
  * unfold transfer. rewrite H. rewrite TR; simpl. intuition eauto.
  * eapply sound_stack_preserved; eauto.

- (* cond *)
  destruct b.
  + destruct (transfer_condition_sound_true bc cond args rs ae m am H0 EM MM) as
      (ae' & TFR & EM').
    clear EM.
    eexists; split; auto. eapply sound_succ_state; eauto.
    unfold transfer. rewrite H. destruct transfer_condition.
    cbn in TFR. subst t. left. reflexivity.
  + destruct (transfer_condition_sound_false bc cond args rs ae m am H0 EM MM) as
      (ae' & TFR & EM').
    clear EM.
    eexists; split; auto. eapply sound_succ_state; eauto.
    unfold transfer. rewrite H. destruct transfer_condition.
    cbn in TFR. subst t0. right. left. reflexivity.

- (* jumptable *)
  eexists; split; auto. eapply sound_succ_state; try (clear EM; eauto; fail).
  {
    unfold transfer. rewrite H.
    apply list_nth_z_in with (n := (Int.unsigned n)).
    rewrite list_nth_z_mapi with (x := pc').
    2: assumption.
    rewrite Int.repr_unsigned.
    reflexivity.
  }
  apply ematch_restrict. 2: assumption.
  rewrite H0. constructor.

- (* return *)
  exploit (anonymize_stack ge); eauto.
  intros (bc' & A & B & C & D & E & F & G).
  exists bc'; split; try_simplify_someHyps. intros; eapply sound_return_state; eauto.
  erewrite Mem.nextblock_free by eauto.
  apply sound_stack_new_bound with stk.
  apply sound_stack_exten with bc.
  eapply sound_stack_free; eauto.
  intros. apply C. apply Plt_ne; auto.
  apply Plt_Ple. eapply mmatch_below; eauto with va.
  destruct or; simpl. eapply D; eauto. constructor.
  eapply romatch_free; eauto.
  eapply mmatch_free; eauto.

- (* assert *)
  eexists; split; auto. eapply sound_succ_state; eauto.
  unfold transfer. rewrite H. auto with datatypes.

- (* internal function *)
  exploit (allocate_stack ge); eauto.
  intros (bc' & A & B & C & D & E & F & G).
  exploit (analyze_entrypoint relax vc f args m' bc'); eauto.
  intros (ae & am & AN & EM & MM').
  eexists bc'. split; auto.
  econstructor; eauto.
  erewrite Mem.alloc_result by eauto.
  apply sound_stack_exten with bc; auto.
  apply sound_stack_inv with m; auto.
  intros. eapply Mem.loadbytes_alloc_unchanged; eauto.
  intros. apply F. erewrite Mem.alloc_result by eauto. auto.

- (* (unknown) external function *)
  exploit (external_call_match ge); eauto with va.
  intros (bc' & A & B & C & D & E & F & G & K & UNCH).
  eexists bc'. split.
  * econstructor; eauto.
    apply sound_stack_new_bound with (Mem.nextblock m).
    apply sound_stack_exten with bc; auto.
    apply sound_stack_inv with m; auto.
    eapply external_call_nextblock; eauto.
  * simplify_option.
    intros LOOKUP. revert H. unfold builtin_or_external_sem.
    rewrite LOOKUP. intros SEM. inv SEM; auto.

- (* known external function *)
  exists bc; split. 2: simplify_option.
  revert H. cbn. unfold builtin_or_external_sem.
  rewrite LOOKUP. intros KNOWN. inv KNOWN.
  eapply sound_return_known_EF; eauto.
  eapply builtin_function_sem_lessdef in SEM.
  2: { eapply list_val_of_aval_sound; eauto using aregs_sound. }
  destruct SEM as (vres & BF & LESSDEF).
  try_simplify_someHyps. intros.
  inv LESSDEF; auto.
  simpl in AV. congruence.

- (* (standard) return *)
  inv STK.
  + (* from public call *)
   exploit (return_from_public_call ge); eauto.
   intros; rewrite SAME; auto.
   intros (bc1 & A & B & C & D & E & F & G & _ & UNCH).
   destruct (analyze relax vc f)#pc as [ |ae' am'] eqn:EQ; simpl in AN; try contradiction. destruct AN as [A1 A2].
   exists bc1. split.
   * eapply sound_regular_state; eauto.
     eapply sound_stack_exten; eauto.
     eapply ematch_ge; eauto. apply ematch_update. auto. auto.
   * intros sp1 X; inv X; auto.
  + (* from private call *)
   exploit (return_from_private_call ge); eauto.
   intros; rewrite SAME; auto.
   intros (bc1 & A & B & C & D & E & F & G & _ & UNCH).
   destruct (analyze relax vc f)#pc as [ |ae' am'] eqn:EQ; simpl in AN; try contradiction. destruct AN as [A1 A2].
   exists bc1; split.
   * eapply sound_regular_state with (bc := bc1); eauto.
     eapply sound_stack_exten; eauto.
     eapply ematch_ge; eauto. apply ematch_update. auto. auto.
   * intros sp1 X; inv X; auto.

- (* return from known EF *)
   exists bc; split. 2: intuition congruence.
   destruct (analyze relax vc f)#pc as [ |ae' am'] eqn:EQ; simpl in AN; try contradiction. destruct AN as [A1 A2].
   eapply sound_regular_state; eauto.
   eapply ematch_ge; eauto. apply ematch_update; auto using aval_of_val_sound.
Qed.

Definition eventually := Smallstep.eventually RTL.step RTL.final_state ge.

Theorem sound_step_bc_known_EF bc st t st'
  (STEP: RTL.step ge st t st')
  (SOUND: sound_state_base bc st)
  (OK: bc_known_EF st = true)
  (LINK: linkorder cu prog)
  : eventually 2%nat st' (sound_state_base bc).
Proof.
  exploit sound_step_base; eauto.
  intros (bc1 & SOUND1 & UNCH1). 
  inv STEP; cbn in *; try_simplify_someHyps; try congruence.
  intros OK PC FIND. revert OK; rewrite FIND; simplify_option.
  intros. apply Smallstep.eventually_later. intros rr F; inv F.
  intros t s1 STEP1.
  exploit sound_step_base; eauto.
  intros (bc2 & SOUND2 & UNCH2).
  inv STEP1.
  hnf in H5. rewrite EQ1 in H5. inv H5. rename H into SEM.
  rename m' into m. cbn in *.
  rewrite EQ1 in UNCH2. subst.
  split; auto.
  apply Smallstep.eventually_later. intros rr F; inv F.
  intros t s2 STEP2.
  exploit sound_step_base; eauto.
  intros (bc3 & SOUND3 & UNCH3).
  inv STEP2.
  split; auto. apply Smallstep.eventually_now.
  inv SOUND.
  cbn in *.
  replace bc with bc3; auto.
  apply bc_ext.
  exploit UNCH3; eauto. clear UNCH3.
  intros (SP3 & UNCH3).
  intros b0; case (peq b0 sp0).
  { intros; subst. congruence. }
  intros X; rewrite UNCH3; eauto.
Qed.

End SOUNDNESS.

(** ** Extension to separate compilation *)

(** Following Kang et al, POPL 2016, we now extend the results above
  to the case where only one compilation unit is analyzed, and not the
  whole program.  *)

Section LINKING.

Variable relax: bool.
Variable prog: program.
Let ge := Genv.globalenv prog.

Inductive sound_state: state -> Prop :=
  | sound_state_intro: forall st,
      (forall cunit, linkorder cunit prog -> exists bc, sound_state_base relax cunit prog bc st) ->
      sound_state st.

Theorem sound_step:
  forall st t st', RTL.step ge st t st' -> sound_state st -> sound_state st'.
Proof.
  destruct 2 as [cu SOUND]. constructor; intros. exploit SOUND; eauto. intros (bc & H1).
  exploit sound_step_base; eauto. intros (bc' & A & B); eauto.
Qed.

Remark sound_state_inv:
  forall st cunit,
  sound_state st -> linkorder cunit prog -> exists bc, sound_state_base relax cunit prog bc st.
Proof.
  intros. inv H. eauto.
Qed.

End LINKING.

(** ** Soundness of the initial memory abstraction *)

Section INITIAL.
Variable genF : Type.
Variable prog: AST.program genF unit.
Local Definition genv := Genv.t genF unit.

Let ge := Genv.globalenv prog.

Lemma initial_block_classification:
  forall m,
  Genv.init_mem prog = Some m ->
  exists bc,
     genv_match bc ge
  /\ bc_below bc (Mem.nextblock m)
  /\ bc_nostack bc
  /\ (forall b id, bc b = BCglob id -> Genv.find_symbol ge id = Some b)
  /\ (forall b, Mem.valid_block m b -> bc b <> BCinvalid).
Proof.
  intros.
  set (f := fun b =>
              if plt b (Genv.genv_next ge) then
                match Genv.invert_symbol ge b with None => BCother | Some id => BCglob id end
              else
                BCinvalid).
  assert (F_glob: forall b1 b2 id, f b1 = BCglob id -> f b2 = BCglob id -> b1 = b2).
  {
    unfold f; intros.
    destruct (plt b1 (Genv.genv_next ge)); try discriminate.
    destruct (Genv.invert_symbol ge b1) as [id1|] eqn:I1; inv H0.
    destruct (plt b2 (Genv.genv_next ge)); try discriminate.
    destruct (Genv.invert_symbol ge b2) as [id2|] eqn:I2; inv H1.
    exploit Genv.invert_find_symbol. eexact I1.
    exploit Genv.invert_find_symbol. eexact I2.
    congruence.
  }
  assert (F_stack: forall b1 b2, f b1 = BCstack -> f b2 = BCstack -> b1 = b2).
  {
    unfold f; intros.
    destruct (plt b1 (Genv.genv_next ge)); try discriminate.
    destruct (Genv.invert_symbol ge b1); discriminate.
  }
  set (bc := BC f F_stack F_glob). unfold f in bc.
  exists bc; splitall.
- split; simpl; intros.
  + split; intros.
    * rewrite pred_dec_true by (eapply Genv.genv_symb_range; eauto).
      erewrite Genv.find_invert_symbol; eauto.
    * apply Genv.invert_find_symbol.
      destruct (plt b (Genv.genv_next ge)); try discriminate.
      destruct (Genv.invert_symbol ge b); congruence.
  + rewrite ! pred_dec_true by assumption.
    destruct (Genv.invert_symbol); split; congruence.
- red; simpl; intros. destruct (plt b (Genv.genv_next ge)); try congruence.
  erewrite <- Genv.init_mem_genv_next by eauto. auto.
- red; simpl; intros.
  destruct (plt b (Genv.genv_next ge)).
  destruct (Genv.invert_symbol ge b); congruence.
  congruence.
- simpl; intros. destruct (plt b (Genv.genv_next ge)); try discriminate.
  destruct (Genv.invert_symbol ge b) as [id' | ] eqn:IS; inv H0.
  apply Genv.invert_find_symbol; auto.
- intros; simpl. unfold ge; erewrite Genv.init_mem_genv_next by eauto.
  rewrite pred_dec_true by assumption.
  destruct (Genv.invert_symbol (Genv.globalenv prog) b); congruence.
Qed.

Section INIT.

Variable bc: block_classification.
Hypothesis GMATCH: genv_match bc ge.

Lemma store_init_data_summary:
  forall ab p id,
  pge Glob (ab_summary ab) ->
  pge Glob (ab_summary (store_init_data ab p id)).
Proof.
  intros.
  assert (DFL: forall chunk av,
               vge (Ifptr Glob) av ->
               pge Glob (ab_summary (ablock_store chunk ab p av))).
  {
    intros. simpl. unfold vplub; destruct av; auto.
    inv H0. apply plub_least; auto.
    inv H0. apply plub_least; auto.
  }
  destruct id; auto.
  simpl. destruct (propagate_float_constants tt); auto.
  simpl. destruct (propagate_float_constants tt); auto.
  apply DFL. constructor. constructor.
Qed.

Lemma store_init_data_list_summary:
  forall idl ab p,
  pge Glob (ab_summary ab) ->
  pge Glob (ab_summary (store_init_data_list ab p idl)).
Proof.
  induction idl; simpl; intros. auto. apply IHidl. apply store_init_data_summary; auto.
Qed.

Lemma store_init_data_sound:
  forall m b p id m' ab,
  Genv.store_init_data ge m b p id = Some m' ->
  bmatch bc m b ab ->
  bmatch bc m' b (store_init_data ab p id).
Proof.
  intros. destruct id; try (eapply ablock_store_sound; eauto; constructor).
- (* float32 *)
  simpl. destruct (propagate_float_constants tt); eapply ablock_store_sound; eauto; constructor.
- (* float64 *)
  simpl. destruct (propagate_float_constants tt); eapply ablock_store_sound; eauto; constructor.
- (* space *)
  simpl in H. inv H. auto.
- (* addrof *)
  simpl in H. destruct (Genv.find_symbol ge q) as [b'|] eqn:FS; try discriminate.
  eapply ablock_store_sound; eauto. constructor. constructor. apply GMATCH; auto.
Qed.

Lemma store_init_data_list_sound:
  forall idl m b p m' ab,
  Genv.store_init_data_list ge m b p idl = Some m' ->
  bmatch bc m b ab ->
  bmatch bc m' b (store_init_data_list ab p idl).
Proof.
  induction idl; simpl; intros.
- inv H; auto.
- destruct (Genv.store_init_data ge m b p a) as [m1|] eqn:SI; try discriminate.
  eapply IHidl; eauto. eapply store_init_data_sound; eauto.
Qed.

Lemma store_init_data_other:
  forall m b p id m' ab b',
  Genv.store_init_data ge m b p id = Some m' ->
  b' <> b ->
  bmatch bc m b' ab ->
  bmatch bc m' b' ab.
Proof.
  intros. eapply bmatch_inv; eauto.
  intros. destruct id; try (eapply Mem.loadbytes_store_other; eauto; fail); simpl in H.
  inv H; auto.
  destruct (Genv.find_symbol ge q); try discriminate.
  eapply Mem.loadbytes_store_other; eauto.
Qed.

Lemma store_init_data_list_other:
  forall b b' ab idl m p m',
  Genv.store_init_data_list ge m b p idl = Some m' ->
  b' <> b ->
  bmatch bc m b' ab ->
  bmatch bc m' b' ab.
Proof.
  induction idl; simpl; intros.
  inv H; auto.
  destruct (Genv.store_init_data ge m b p a) as [m1|] eqn:SI; try discriminate.
  eapply IHidl; eauto. eapply store_init_data_other; eauto.
Qed.

Lemma store_zeros_same:
  forall p m b pos n m',
  store_zeros m b pos n = Some m' ->
  smatch bc m b p ->
  smatch bc m' b p.
Proof.
  intros until n. functional induction (store_zeros m b pos n); intros.
- inv H. auto.
- eapply IHo; eauto. change p with (vplub (I Int.zero) p).
  eapply smatch_store; eauto. constructor.
- discriminate.
Qed.

Lemma store_zeros_other:
  forall b' ab m b p n m',
  store_zeros m b p n = Some m' ->
  b' <> b ->
  bmatch bc m b' ab ->
  bmatch bc m' b' ab.
Proof.
  intros until n. functional induction (store_zeros m b p n); intros.
- inv H. auto.
- eapply IHo; eauto. eapply bmatch_inv; eauto.
  intros. eapply Mem.loadbytes_store_other; eauto.
- discriminate.
Qed.

Definition initial_mem_match (bc: block_classification) (m: mem) (g : genv) :=
  forall id b v,
  Genv.find_symbol g id = Some b -> Genv.find_var_info g b = Some v ->
  v.(gvar_volatile) = false -> v.(gvar_readonly) = true ->
  bmatch bc m b (store_init_data_list (ablock_init Pbot) 0 v.(gvar_init)).

Lemma alloc_global_match:
  forall m g idg m',
  Genv.genv_next g = Mem.nextblock m ->
  initial_mem_match bc m g ->
  Genv.alloc_global ge m idg = Some m' ->
  initial_mem_match bc m' (Genv.add_global g idg).
Proof.
  intros; red; intros. destruct idg as [id1 [fd | gv]]; simpl in *.
- destruct (Mem.alloc m 0 1) as [m1 b1] eqn:ALLOC.
  unfold Genv.find_symbol in H2; simpl in H2.
  unfold Genv.find_var_info, Genv.find_def in H3; simpl in H3.
  rewrite QITree.gsspec in H2. destruct (QITree.elt_eq id id1).
  inv H2. rewrite PTree.gss in H3. discriminate.
  assert (Plt b (Genv.genv_next g)) by (eapply Genv.genv_symb_range; eauto).
  rewrite PTree.gso in H3 by (apply Plt_ne; auto).
  assert (Mem.valid_block m b) by (red; rewrite <- H; auto).
  assert (b <> b1) by (apply Mem.valid_not_valid_diff with m; eauto with mem).
  apply bmatch_inv with m.
  eapply H0; eauto.
  intros. transitivity (Mem.loadbytes m1 b ofs n0).
  eapply Mem.loadbytes_drop; eauto.
  eapply Mem.loadbytes_alloc_unchanged; eauto.
- set (sz := init_data_list_size (gvar_init gv)) in *.
  destruct (zle _ _); try discriminate.
  destruct (Mem.alloc m 0 sz) as [m1 b1] eqn:ALLOC.
  destruct (store_zeros m1 b1 0 sz) as [m2 | ] eqn:STZ; try discriminate.
  destruct (Genv.store_init_data_list ge m2 b1 0 (gvar_init gv)) as [m3 | ] eqn:SIDL; try discriminate.
  unfold Genv.find_symbol in H2; simpl in H2.
  unfold Genv.find_var_info, Genv.find_def in H3; simpl in H3.
  rewrite QITree.gsspec in H2. destruct (QITree.elt_eq id id1).
+ injection H2; clear H2; intro EQ.
  rewrite EQ, PTree.gss in H3. injection H3; clear H3; intros EQ'; subst v.
  assert (b = b1). { erewrite Mem.alloc_result by eauto. congruence. }
  clear EQ. subst b.
  apply bmatch_inv with m3.
  eapply store_init_data_list_sound; eauto.
  apply ablock_init_sound.
  eapply store_zeros_same; eauto.
  split; intros.
  exploit Mem.load_alloc_same; eauto. intros EQ; subst v; constructor.
  exploit Mem.loadbytes_alloc_same; eauto with coqlib. congruence.
  intros. eapply Mem.loadbytes_drop; eauto.
  right; right; right. unfold Genv.perm_globvar. rewrite H4, H5. constructor.
+ assert (Plt b (Genv.genv_next g)) by (eapply Genv.genv_symb_range; eauto).
  rewrite PTree.gso in H3 by (apply Plt_ne; auto).
  assert (Mem.valid_block m b) by (red; rewrite <- H; auto).
  assert (b <> b1) by (apply Mem.valid_not_valid_diff with m; eauto with mem).
  apply bmatch_inv with m3.
  eapply store_init_data_list_other; eauto.
  eapply store_zeros_other; eauto.
  apply bmatch_inv with m.
  eapply H0; eauto.
  intros. eapply Mem.loadbytes_alloc_unchanged; eauto.
  intros. eapply Mem.loadbytes_drop; eauto.
Qed.

Lemma alloc_globals_match:
  forall gl m g m',
  Genv.genv_next g = Mem.nextblock m ->
  initial_mem_match bc m g ->
  Genv.alloc_globals ge m gl = Some m' ->
  initial_mem_match bc m' (Genv.add_globals g gl).
Proof.
  induction gl; simpl; intros.
- inv H1; auto.
- destruct (Genv.alloc_global ge m a) as [m1|] eqn:AG; try discriminate.
  eapply IHgl; eauto.
  erewrite Genv.alloc_global_nextblock; eauto. simpl. congruence.
  eapply alloc_global_match; eauto.
Qed.

Definition romem_consistent (defmap: QITree.t (globdef genF unit)) (rm: romem) :=
  forall id ab,
  rm!.id = Some ab ->
  exists v,
     defmap!.id = Some (Gvar v)
  /\ v.(gvar_readonly) = true
  /\ v.(gvar_volatile) = false
  /\ (ab <> None -> (definitive_initializer v.(gvar_init) = true /\ ab = Some (store_init_data_list (ablock_init Pbot) 0 v.(gvar_init)))).

Lemma alloc_global_consistent:
  forall dm rm idg,
  romem_consistent dm rm ->
  romem_consistent (QITree.set (fst idg) (snd idg) dm) (alloc_global rm idg).
Proof.
  intros; red; intros. destruct idg as [id1 [f1 | v1]]; simpl in *.
- rewrite QITree.grspec in H0. destruct (QITree.elt_eq id id1); try discriminate.
  rewrite QITree.gso by auto. apply H; auto.
- destruct (gvar_readonly v1 && negb (gvar_volatile v1)) eqn: R0.
  + InvBooleans. rewrite negb_true_iff in H2.
    rewrite QITree.gsspec in *. destruct (QITree.elt_eq id id1); inv H0; auto.
    exists v1.
    do 3 (split; auto).
    intros X.
    destruct (definitive_initializer (gvar_init v1)); intuition congruence.
  + rewrite QITree.grspec in H0. destruct (QITree.elt_eq id id1); try discriminate.
    rewrite QITree.gso by auto. apply H; auto.
Qed.

Lemma romem_for_consistent:
  forall cunit, romem_consistent (prog_defmap cunit) (romem_for cunit).
Proof.
  assert (REC: forall l dm rm,
            romem_consistent dm rm ->
            romem_consistent (fold_left (fun m idg => QITree.set (fst idg) (snd idg) m) l dm)
                             (fold_left alloc_global l rm)).
  { induction l; intros; simpl; auto. apply IHl. apply alloc_global_consistent; auto. }
  intros. apply REC.
  red; intros. rewrite QITree.gempty in H; discriminate.
Qed.

End INIT.
End INITIAL.

Arguments romem_consistent {genF}.
Arguments romem_for_consistent {genF}.
Arguments initial_mem_match {genF}.
Arguments alloc_globals_match {genF}.

Section INITIAL2.
Variable prog: program.

Let ge := Genv.globalenv prog.

Lemma romem_for_consistent_2:
  forall (cunit : program), linkorder cunit prog -> romem_consistent (prog_defmap prog) (romem_for cunit).
Proof.
  intros; red; intros.
  exploit (romem_for_consistent cunit); eauto. intros (v & DM & RO & VO & AB).
  destruct (prog_defmap_linkorder _ _ _ _ H DM) as (gd & P & Q).
  inv Q. exists v2.
  split; auto.
  inv H2; simpl in *.
  inv H3; simpl in *; intuition (auto with *).
Qed.

Lemma genv_find_empty : forall genF genV x b,
  Genv.find_var_info (Genv.empty_genv genF genV x) b = None.
Proof.
  intros.
  unfold Genv.find_var_info, Genv.empty_genv, Genv.find_def.
  cbn.
  rewrite PTree.gempty.
  reflexivity.
Qed.

Theorem initial_mem_matches:
  forall m
  (INIT : Genv.init_mem prog = Some m),
  exists bc,
     genv_match bc ge
  /\ bc_below bc (Mem.nextblock m)
  /\ bc_nostack bc
  /\ (forall cunit, linkorder cunit prog -> romatch bc m (romem_for cunit))
  /\ (forall b, Mem.valid_block m b -> bc b <> BCinvalid).
Proof.
  intros.
  exploit initial_block_classification; eauto. intros (bc & GE & BELOW & NOSTACK & INV & VALID).
  exists bc; splitall; auto.
  intros.
  assert (A: initial_mem_match bc m ge).
  { eapply (alloc_globals_match prog bc GE) with (m := Mem.empty); auto.
    red. unfold Genv.find_symbol; simpl; intros.
    rewrite genv_find_empty in H1.
    discriminate.
  }
  assert (B: romem_consistent (prog_defmap prog) (romem_for cunit)) by (apply romem_for_consistent_2; auto).
  red; intros.
  exploit B; eauto. intros (v & DM & RO & NVOL & EQ).
  rewrite Genv.find_def_symbol in DM. destruct DM as (b1 & FS & FD).
  rewrite <- Genv.find_var_info_iff in FD.
  assert (b1 = b).
  { rewrite INV with (b:=b) in FS by auto.
    congruence.
  }
  subst b1.
  split. destruct oab.
  - destruct EQ as (DEFN & X); [congruence | inv X].
    intros ab X. inv X. split.
    * apply store_init_data_list_summary. constructor.
    * split. { eapply A; eauto. }
      intros; eapply ablock_load_sound; eauto.
  - intros ab X; inv X.
  - intros; exploit Genv.init_mem_characterization; eauto.
    intros (P & Q & R1 & R2).
    red; intros. exploit Q; eauto. intros [U V].
    unfold Genv.perm_globvar in V; rewrite RO, NVOL in V. inv V.
Qed.

Theorem sound_initial:
  forall relax st, initial_state prog st -> sound_state relax prog st.
Proof.
  destruct 1.
  exploit initial_mem_matches; eauto.
  intros (bc & GE & BELOW & NOSTACK & RM & VALID).
  constructor; intros. eexists; eapply sound_call_state; simpl; eauto.
- constructor.
- tauto.
- apply mmatch_inj_top with m0.
  replace (inj_of_bc bc) with (Mem.flat_inj (Mem.nextblock m0)).
  eapply Genv.initmem_inject; eauto.
  symmetry; apply extensionality; unfold Mem.flat_inj; intros x.
  destruct (plt x (Mem.nextblock m0)).
  apply inj_of_bc_valid; auto.
  unfold inj_of_bc. erewrite bc_below_invalid; eauto.
Qed.
End INITIAL2.

Global Hint Resolve areg_sound aregs_sound: va.

(** * Interface with other optimizations *)

Ltac InvSoundState :=
  match goal with
  | H1: sound_state ?relax ?prog ?st, H2: linkorder ?cunit ?prog |- _ =>
      let bc := fresh "bc" in let S := fresh "S" in generalize (sound_state_inv _ _ _ _ H1 H2); intros (bc & S); inv S
  end.

Definition avalue (a: VA.t) (r: reg) : aval :=
  match a with
  | VA.Bot => Vbot
  | VA.State ae am => AE.get r ae
  end.

Lemma avalue_sound:
  forall relax cunit prog s f sp pc e m r,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  exists bc,
     vmatch bc e#r (avalue (analyze relax (vc_for cunit) f)!!pc r)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. InvSoundState. exists bc; split; auto. rewrite AN. apply EM.
Qed.

Definition aaddr (a: VA.t) (r: reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae am => aptr_of_aval (AE.get r ae)
  end.

Lemma aaddr_sound:
  forall relax cunit prog s f sp pc e m r b ofs,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  e#r = Vptr b ofs ->
  exists bc,
     pmatch bc b ofs (aaddr (analyze relax (vc_for cunit) f)!!pc r)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. InvSoundState. exists bc; split; auto.
  unfold aaddr; rewrite AN. apply match_aptr_of_aval. rewrite <- H1. apply EM.
Qed.

Definition vaddressing (a: VA.t) (addr: addressing) (args: list reg) : aval :=
  match a with
  | VA.Bot => Vbot
  | VA.State ae am => eval_static_addressing addr (aregs ae args)
  end.

Lemma vaddressing_sound:
  forall relax cunit prog s f sp pc e m addr args v,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  eval_addressing (Genv.globalenv prog) (Vptr sp Ptrofs.zero) addr e##args = Some v ->
  exists bc,
     vmatch bc v (vaddressing (analyze relax (vc_for cunit) f)!!pc addr args)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. InvSoundState. exists bc; split; auto.
  unfold vaddressing. rewrite AN.
  eapply eval_static_addressing_sound; eauto with va.
Qed.


Definition aaddressing (a: VA.t) (addr: addressing) (args: list reg) : aptr :=
  aptr_of_aval (vaddressing a addr args).

Lemma aaddressing_sound:
  forall relax cunit prog s f sp pc e m addr args b ofs,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  eval_addressing (Genv.globalenv prog) (Vptr sp Ptrofs.zero) addr e##args = Some (Vptr b ofs) ->
  exists bc,
     pmatch bc b ofs (aaddressing (analyze relax (vc_for cunit) f)!!pc addr args)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. exploit vaddressing_sound; eauto.
  intros (bc & VM & P & Q).
  exists bc; intuition.
  apply match_aptr_of_aval. auto.
Qed.

(** This is a less precise version of [abuiltin_arg], where memory
    contents are not taken into account. *)

Definition aaddr_arg (a: VA.t) (ba: builtin_arg reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae am =>
      match ba with
      | BA r => aptr_of_aval (AE.get r ae)
      | BA_addrstack ofs => Stk ofs
      | BA_addrglobal id ofs => Gl id ofs
      | _ => Ptop
      end
  end.

Lemma aaddr_arg_sound_1:
  forall {F V : Type} (ge : Genv.t F V) bc rs ae m rm am sp a b ofs,
  ematch bc rs ae ->
  romatch bc m rm ->
  mmatch bc m am ->
  genv_match bc ge ->
  bc sp = BCstack ->
  eval_builtin_arg ge (fun r : positive => rs # r) (Vptr sp Ptrofs.zero) m a (Vptr b ofs) ->
  pmatch bc b ofs (aaddr_arg (VA.State ae am) a).
Proof.
  intros.
  apply pmatch_ge with (aptr_of_aval (abuiltin_arg ae am rm a)).
  simpl. destruct a; try (apply pge_top); simpl; apply pge_refl.
  apply match_aptr_of_aval. eapply abuiltin_arg_sound; eauto.
Qed.

Lemma aaddr_arg_sound:
  forall relax cunit prog s f sp pc e m a b ofs,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  eval_builtin_arg (Genv.globalenv prog) (fun r => e#r) (Vptr sp Ptrofs.zero) m a (Vptr b ofs) ->
  exists bc,
     pmatch bc b ofs (aaddr_arg (analyze relax (vc_for cunit) f)!!pc a)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. InvSoundState. rewrite AN. exists bc; split; auto.
  eapply aaddr_arg_sound_1; eauto.
Qed.

(* the more precise version *)
Definition xaaddr_arg (rm: romem) (a: VA.t) (ba: builtin_arg reg) : aptr :=
  match a with
  | VA.Bot => Pbot
  | VA.State ae am => aptr_of_aval (abuiltin_arg ae am rm ba)
  end.

Lemma xaaddr_arg_sound_1:
  forall {F V : Type} (ge : Genv.t F V) bc rs ae m rm am sp a b ofs,
  ematch bc rs ae ->
  romatch bc m rm ->
  mmatch bc m am ->
  genv_match bc ge ->
  bc sp = BCstack ->
  eval_builtin_arg ge (fun r : positive => rs # r) (Vptr sp Ptrofs.zero) m a (Vptr b ofs) ->
  pmatch bc b ofs (xaaddr_arg rm (VA.State ae am) a).
Proof.
  intros.
  unfold xaaddr_arg.
  apply match_aptr_of_aval. eapply abuiltin_arg_sound; eauto.
Qed.

Lemma xaaddr_arg_sound:
  forall relax cunit prog s f sp pc e m a b ofs,
  sound_state relax prog (State s f (Vptr sp Ptrofs.zero) pc e m) ->
  linkorder cunit prog ->
  eval_builtin_arg (Genv.globalenv prog) (fun r => e#r) (Vptr sp Ptrofs.zero) m a (Vptr b ofs) ->
  exists bc,
     pmatch bc b ofs (xaaddr_arg (romem_for cunit) (analyze relax (vc_for cunit) f)!!pc a)
  /\ genv_match bc (Genv.globalenv prog)
  /\ bc sp = BCstack.
Proof.
  intros. InvSoundState. rewrite AN. exists bc; split; auto.
  eapply xaaddr_arg_sound_1; eauto.
Qed.
