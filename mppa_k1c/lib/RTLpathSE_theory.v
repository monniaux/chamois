(* A theory of symbolic execution on RTLpath

NB: an efficient implementation with hash-consing will be defined in ...

*)

Require Import Coqlib Maps.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.
Require Coq.Logic.FunctionalExtensionality.

(* NOTE for the implementation of the symbolic execution.
   It is important to remove dependency of Op on memory.
   Here is an way to formalize this 

Parameter mem_irrel: operation -> bool.
Hypothesis eval_operation_mem_irrel: forall (ge: RTL.genv) sp o args m1 m2, mem_irrel o = true -> eval_operation ge sp o args m1 = eval_operation ge sp o args m2.

*)

(** * Syntax and semantics of symbolic values *)


Record sgenv := { 
  the_ge: RTL.genv;
  the_sp: val
}.

(* symbolic value *)
Inductive sval :=
  | Sinput (r: reg)
  | Sop (op:operation) (lsv: list_sval)  (sm: smem) (* TODO for the implementation: add an additionnal case without dependency on sm*)
  | Sload (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) 
with list_sval := 
  | Snil
  | Scons (sv: sval) (lsv: list_sval)
(* symbolic memory *)
with smem :=
  | Sinit 
  | Sstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval).

Scheme sval_mut := Induction for sval Sort Prop
with list_sval_mut := Induction for list_sval Sort Prop
with smem_mut := Induction for smem Sort Prop.

Fixpoint list_val_inj (l: list sval): list_sval :=
  match l with
  | nil => Snil
  | v::l => Scons v (list_val_inj l)
  end.

Local Open Scope option_monad_scope.

Fixpoint sval_eval (sge: sgenv) (sv: sval) (rs0: regset) (m0: mem): option val :=
  match sv with
  | Sinput r => Some (rs0#r)
  | Sop op l sm =>
     SOME args <- list_sval_eval sge l rs0 m0 IN
     SOME m <- smem_eval sge sm rs0 m0 IN
     eval_operation sge.(the_ge) sge.(the_sp) op args m
  | Sload sm chunk addr lsv =>
     SOME args <- list_sval_eval sge lsv rs0 m0 IN
     SOME a <- eval_addressing sge.(the_ge) sge.(the_sp) addr args IN
     SOME m <- smem_eval sge sm rs0 m0 IN
     Mem.loadv chunk m a 
  end
with list_sval_eval (sge: sgenv) (lsv: list_sval) (rs0: regset) (m0: mem): option (list val) :=
  match lsv with
  | Snil => Some nil
  | Scons sv lsv' => 
    SOME v <- sval_eval sge sv rs0 m0 IN
    SOME lv <- list_sval_eval sge lsv' rs0 m0 IN
    Some (v::lv)
  end
with smem_eval (sge: sgenv) (sm: smem) (rs0: regset) (m0: mem): option mem :=
  match sm with
  | Sinit => Some m0
  | Sstore sm chunk addr lsv srce =>
     SOME args <- list_sval_eval sge lsv rs0 m0 IN
     SOME a <- eval_addressing sge.(the_ge) sge.(the_sp) addr args IN
     SOME m <- smem_eval sge sm rs0 m0 IN
     SOME sv <- sval_eval sge srce rs0 m0 IN
     Mem.storev chunk m a sv
  end.

(* Syntax and Semantics of local symbolic internal states *)
Record local_istate := { pre: sgenv -> regset -> mem -> Prop; the_sreg: reg -> sval; the_smem: smem }.

Definition sem_local_istate (sge: sgenv) (st: local_istate) (rs0: regset) (m0: mem) (rs: regset) (m: mem): Prop :=
  st.(pre) sge rs0 m0
  /\ smem_eval sge st.(the_smem) rs0 m0 = Some m
  /\ forall (r:reg), sval_eval sge (st.(the_sreg) r) rs0 m0 = Some (rs#r).

Definition has_aborted_on_basic (sge: sgenv) (st: local_istate) (rs0: regset) (m0: mem): Prop :=
  ~(st.(pre) sge rs0 m0)
  \/ smem_eval sge st.(the_smem) rs0 m0 = None
  \/ exists (r: reg), sval_eval sge (st.(the_sreg) r) rs0 m0 = None.

(* Syntax and semantics of symbolic exit states *)
Record exit_istate := { the_cond: condition; cond_args: list_sval; exit_ist: local_istate; cond_ifso: node }.

Definition seval_condition sge (cond: condition) (lsv: list_sval) (sm: smem) rs0 m0 : option bool :=
  SOME args <- list_sval_eval sge lsv rs0 m0 IN
  SOME m <- smem_eval sge sm rs0 m0 IN
  eval_condition cond args m.

Definition has_not_yet_exit sge (lx: list exit_istate) rs0 m0: Prop :=
  forall ext, List.In ext lx -> seval_condition sge ext.(the_cond) ext.(cond_args) ext.(exit_ist).(the_smem) rs0 m0 = Some false.

Definition has_aborted_on_test sge (lx: list exit_istate) rs0 m0: Prop :=
  exists ext,  List.In ext lx /\ seval_condition sge ext.(the_cond) ext.(cond_args) ext.(exit_ist).(the_smem) rs0 m0 = None.

Inductive sem_early_exit (sge: sgenv) (lx:list exit_istate) (rs0: regset) (m0: mem) rs m pc: Prop :=
  SEE_intro ext lx':
    is_tail (ext::lx') lx ->
    has_not_yet_exit sge lx' rs0 m0 ->
    seval_condition sge ext.(the_cond) ext.(cond_args) ext.(exit_ist).(the_smem) rs0 m0 = Some true ->
    sem_local_istate sge ext.(exit_ist) rs0 m0 rs m ->
    ext.(cond_ifso) = pc ->
    sem_early_exit sge lx rs0 m0 rs m pc.


(** * Syntax and Semantics of symbolic internal state *)
Record s_istate := { the_pc: node; early_exit: list exit_istate; curr: local_istate + exit_istate }. 

Definition get_curr (st:s_istate): local_istate :=
  let (_,_,c) := st in
  match c with
  | inl x => x
  | inr x => x.(exit_ist)
  end.

Definition get_exit (st:s_istate): list exit_istate :=
  let (_,_,c) := st in
  match c with
  | inl _ => st.(early_exit)
  | inr cnd => cnd::(st.(early_exit))
  end.

Definition sem_istate (sge: sgenv) (st: s_istate) (rs0: regset) (m0: mem) (is: istate): Prop :=
  if (is.(continue)) 
  then 
    sem_local_istate sge (get_curr st) rs0 m0 is.(the_rs) is.(the_mem) 
    /\ st.(the_pc) = is.(RTLpath.the_pc)
    /\ has_not_yet_exit sge (get_exit st) rs0 m0
  else sem_early_exit sge (get_exit st) rs0 m0 is.(the_rs) is.(the_mem) is.(RTLpath.the_pc).

Definition has_aborted (sge: sgenv) (st: s_istate) (rs0: regset) (m0: mem): Prop :=
    has_aborted_on_basic sge (get_curr st) rs0 m0
 \/ has_aborted_on_test sge (get_exit st) rs0 m0.


Definition sem_option_istate sge (st: s_istate) rs0 m0 (ois: option istate): Prop :=
  match ois with
  | Some is => sem_istate sge st rs0 m0 is
  | None => has_aborted sge st rs0 m0
  end.

Definition sem_option2_istate sge (ost: option s_istate) rs0 m0 (ois: option istate) : Prop :=
  match ost with
  | Some st => sem_option_istate sge st rs0 m0 ois
  | None => ois=None
  end.

(** * Symbolic execution of one internal step *)

Definition sreg_set (st:local_istate) (r:reg) (sv:sval) :=
  {| pre:=(fun sge rs m => sval_eval sge (st.(the_sreg) r) rs m <> None /\ (st.(pre) sge rs m));
     the_sreg:=fun y => if Pos.eq_dec r y then sv else st.(the_sreg) y;
     the_smem:= st.(the_smem)|}.

Definition smem_set (st:local_istate) (sm:smem) :=
  {| pre:=(fun sge rs m => smem_eval sge st.(the_smem) rs m <> None /\ (st.(pre) sge rs m));
     the_sreg:= st.(the_sreg);
     the_smem:= sm |}.

Definition sist (st: s_istate) (pc: node) (nxt: local_istate + exit_istate): option s_istate :=
   Some {| the_pc := pc; early_exit := get_exit st; curr:= nxt |}.

Definition symb_istep (i: instruction) (st: s_istate): option s_istate := 
  match i with
  | Inop pc' => 
      sist st pc' (inl (get_curr st))
  | Iop op args dst pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := sreg_set prev dst (Sop op vargs prev.(the_smem)) in
      sist st pc' (inl next)
  | Iload chunk addr args dst pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := sreg_set prev dst (Sload prev.(the_smem) chunk addr vargs) in
      sist st pc' (inl next)
  | Istore chunk addr args src pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := smem_set prev (Sstore prev.(the_smem) chunk addr vargs (prev.(the_sreg) src)) in
      sist st pc' (inl next)
   | Icond cond args ifso ifnot =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := {| the_cond:=cond; cond_args:=vargs; exit_ist := prev; cond_ifso := ifso |} in
      sist st ifnot (inr next) 
  | _ => None (* TODO jumptable ? *)
  end.

Lemma list_sval_eval_inj sge l rs0 m0 (sreg: reg -> sval) rs: 
   (forall r : reg, sval_eval sge (sreg r) rs0 m0 = Some (rs # r)) ->
   list_sval_eval sge (list_val_inj (map sreg l)) rs0 m0 = Some (rs ## l).
Proof.
  intros H; induction l as [|r l]; simpl; auto.
  inversion_SOME v.
  inversion_SOME lv.
  generalize (H r).
  try_simplify_someHyps.
Qed.

Lemma symb_istep_preserv_early_exits i sge st rs0 m0 rs m pc st':
  sem_early_exit sge (get_exit st) rs0 m0 rs m pc ->
  symb_istep i st = Some st' ->
  sem_early_exit sge (get_exit st') rs0 m0 rs m pc.
Proof.
  intros H.
  destruct i; simpl; unfold sist, sem_istate, sem_local_istate; simpl; try_simplify_someHyps.
  destruct H as [ext lx TAIL NYE COND INV PC].
  econstructor; try (eapply is_tail_cons; eapply TAIL); eauto.
Qed.

Lemma sreg_set_preserv_has_aborted sge st rs0 m0 r sv:
  has_aborted_on_basic sge st rs0 m0 ->
  has_aborted_on_basic sge (sreg_set st r sv) rs0 m0.
Proof.
  unfold has_aborted_on_basic. simpl; intuition.
  destruct H as [r1 H]. destruct (Pos.eq_dec r r1) as [TEST|TEST] eqn: HTEST.
  - subst; rewrite H; intuition.
  - right. right. exists r1. rewrite HTEST. auto.
Qed.

Lemma smem_set_preserv_has_aborted sge st rs0 m0 m:
  has_aborted_on_basic sge st rs0 m0 ->
  has_aborted_on_basic sge (smem_set st m) rs0 m0.
Proof.
  unfold has_aborted_on_basic. simpl; intuition.
Qed.

Lemma symb_istep_preserv_has_aborted i sge rs0 m0 st st': 
  symb_istep i st = Some st' ->
  has_aborted sge st rs0 m0 -> has_aborted sge st' rs0 m0.
Proof.
  Local Hint Resolve sreg_set_preserv_has_aborted smem_set_preserv_has_aborted.
  unfold has_aborted.
  destruct i; simpl; unfold sist, sem_istate, sem_local_istate; simpl; try_simplify_someHyps; intuition eauto.
  (* COND *)
  right. unfold has_aborted_on_test in * |- *.
  destruct H as (ext & H1 & H2).
  simpl; exists ext; intuition.
Qed.

Lemma symb_istep_WF i st:
  symb_istep i st = None -> default_succ i = None.
Proof.
  destruct i; simpl; unfold sist; simpl; congruence.
Qed.

Lemma symb_istep_default_succ i st st':
  symb_istep i st = Some st' -> default_succ i = Some (st'.(the_pc)).
Proof.
  destruct i; simpl; unfold sist; simpl; try congruence;
  intro H; inversion_clear H; simpl; auto.
Qed.

Lemma symb_istep_correct sge i st rs0 m0 rs m:
  sem_local_istate sge (get_curr st) rs0 m0 rs m ->
  has_not_yet_exit sge (get_exit st) rs0 m0 ->
  sem_option2_istate sge (symb_istep i st) rs0 m0
                         (step_istate sge.(the_ge) i sge.(the_sp) rs m).
Proof.
  intros (PRE & MEM & REG) NYE.
  destruct i; simpl; auto.
  + (* Nop *)
    unfold sem_istate, sem_local_istate; simpl; try_simplify_someHyps.
  + (* Op *)
    inversion_SOME v; intros OP; simpl.
    - unfold sem_istate, sem_local_istate; simpl; intuition.
      * exploit REG. try_simplify_someHyps.
      * destruct (Pos.eq_dec r r0); [|rewrite Regmap.gso; auto].
        subst; rewrite Regmap.gss; simpl; auto.
        erewrite list_sval_eval_inj; simpl; auto.
        try_simplify_someHyps.
    - unfold has_aborted, has_aborted_on_basic; simpl. 
      left. right. right.
      exists r. destruct (Pos.eq_dec r r); try congruence.
      simpl. erewrite list_sval_eval_inj; simpl; auto.
      try_simplify_someHyps.
  + (* LOAD *)
    inversion_SOME a0; intros ADD.
    { inversion_SOME v; intros LOAD; simpl.
      - unfold sem_istate, sem_local_istate; simpl; intuition.
        * exploit REG. try_simplify_someHyps.
        * destruct (Pos.eq_dec r r0); [|rewrite Regmap.gso; auto].
          subst; rewrite Regmap.gss; simpl.
          erewrite list_sval_eval_inj; simpl; auto.
          try_simplify_someHyps.
      - unfold has_aborted, has_aborted_on_basic; simpl.
        left. right. right.
        exists r. destruct (Pos.eq_dec r r); try congruence.
        simpl. erewrite list_sval_eval_inj; simpl; auto.
        try_simplify_someHyps. }
    { unfold has_aborted, has_aborted_on_basic; simpl. 
      left. right. right.
      exists r. destruct (Pos.eq_dec r r); try congruence.
      simpl. erewrite list_sval_eval_inj; simpl; auto.
      rewrite ADD; simpl; auto. }
   + (* STORE *)
    inversion_SOME a0; intros ADD.
    { inversion_SOME m'; intros STORE; simpl.
      - unfold sem_istate, sem_local_istate; simpl; intuition.
        * congruence.
        * erewrite list_sval_eval_inj; simpl; auto.
          erewrite REG.
          try_simplify_someHyps.
      - unfold has_aborted, has_aborted_on_basic; simpl.
        left. right. left.
        erewrite list_sval_eval_inj; simpl; auto.
        erewrite REG.
        try_simplify_someHyps. }
    { unfold has_aborted, has_aborted_on_basic; simpl.
      left. right. left.
      erewrite list_sval_eval_inj; simpl; auto.
      erewrite ADD; simpl; auto. }
   + (* COND *)
    Local Hint Resolve is_tail_refl.
    Local Hint Unfold sem_local_istate.
    inversion_SOME b; intros COND.
    { destruct b; simpl; unfold sem_istate, sem_local_istate; simpl.
      - intros; econstructor; eauto; simpl.
        unfold seval_condition.
        erewrite list_sval_eval_inj; simpl; auto.
        try_simplify_someHyps.
      - intuition. unfold has_not_yet_exit in * |- *. simpl.
        intuition. subst. simpl.
        unfold seval_condition.
        erewrite list_sval_eval_inj; simpl; auto.
        try_simplify_someHyps. }
    { unfold has_aborted, has_aborted_on_test; simpl.
      right. eexists; intuition eauto. simpl.
        unfold seval_condition.
        erewrite list_sval_eval_inj; simpl; auto.
        try_simplify_someHyps. }
Qed.

Lemma symb_istep_correct_None sge i st rs0 m0 rs m:
  sem_local_istate sge (get_curr st) rs0 m0 rs m ->
  symb_istep i st = None -> 
  step_istate sge.(the_ge) i sge.(the_sp) rs m = None.
Proof.
  intros (PRE & MEM & REG).
  destruct i; simpl; unfold sist, sem_istate, sem_local_istate; simpl; try_simplify_someHyps.
Qed.

(** * Symbolic execution of the internal steps of a path *)
Fixpoint symb_isteps (path:nat) (f: function) (st: s_istate): option s_istate :=
  match path with
  | O => sist st st.(the_pc) (inl (get_curr st))
  | S p =>
    SOME i <- (fn_code f)!(st.(the_pc)) IN
    SOME st1 <- symb_istep i st IN
    symb_isteps p f st1
  end.

Lemma symb_isteps_correct_false sge path f rs0 m0 st' is: 
  is.(continue)=false -> 
  forall st, sem_istate sge st rs0 m0 is -> 
  symb_isteps path f st = Some st' ->
  sem_istate sge st' rs0 m0 is.
Proof.
  Local Hint Resolve symb_istep_preserv_early_exits.
  intros CONT; unfold sem_istate; rewrite CONT.
  induction path; simpl.
  + unfold sist; try_simplify_someHyps.
  + intros st; inversion_SOME i.
    inversion_SOME st1; eauto.
Qed.

Lemma symb_isteps_preserv_has_aborted sge path f rs0 m0 st': forall st, 
  symb_isteps path f st = Some st' ->
  has_aborted sge st rs0 m0 -> has_aborted sge st' rs0 m0.
Proof.
  Local Hint Resolve symb_istep_preserv_has_aborted.
  induction path; simpl.
  + unfold sist; try_simplify_someHyps.
  + intros st; inversion_SOME i.
    inversion_SOME st1; eauto.
Qed.

Lemma symb_isteps_WF path f: forall st,
  symb_isteps path f st = None -> nth_default_succ (fn_code f) path st.(the_pc) = None.
Proof.
  induction path; simpl.
  + unfold sist. intuition congruence.
  + intros st; destruct ((fn_code f) ! (the_pc st)); simpl; try tauto.
    destruct (symb_istep i st) as [st1|] eqn: Hst1; simpl.
    - intros; erewrite symb_istep_default_succ; eauto.
    - intros; erewrite symb_istep_WF; eauto.
Qed.

(* remark: unused lemma ? *)
Lemma symb_isteps_default_succ path f st': forall st,
  symb_isteps path f st = Some st' -> nth_default_succ (fn_code f) path st.(the_pc) = Some st'.(the_pc).
Proof.
  induction path; simpl.
  + unfold sist. intros st H. inversion_clear H; simpl; try congruence.
  + intros st; destruct ((fn_code f) ! (the_pc st)); simpl; try congruence.
    destruct (symb_istep i st) as [st1|] eqn: Hst1; simpl; try congruence.
    intros; erewrite symb_istep_default_succ; eauto.
Qed.

Lemma symb_isteps_correct_true sge path (f:function) rs0 m0: forall st is,
  is.(continue)=true -> 
  sem_istate sge st rs0 m0 is -> 
  nth_default_succ (fn_code f) path st.(the_pc) <> None ->
  sem_option2_istate sge (symb_isteps path f st) rs0 m0
                         (path_step_istate sge.(the_ge) path f sge.(the_sp) is.(the_rs) is.(the_mem) is.(RTLpath.the_pc))
  .
Proof.
  Local Hint Resolve symb_isteps_correct_false symb_isteps_preserv_has_aborted symb_isteps_WF.
  induction path; simpl.
  + intros st is CONT INV WF;
    unfold sem_istate, sist in * |- *;
    try_simplify_someHyps. simpl.
    destruct is; simpl in * |- *; subst; intuition auto.
  + intros st is CONT; unfold sem_istate at 1; rewrite CONT.
    intros (LOCAL & PC & NYE) WF.
    rewrite <- PC.
    inversion_SOME i; intro Hi; rewrite Hi in WF |- *; simpl; auto.
    exploit symb_istep_correct; eauto. 
    inversion_SOME st1; intros Hst1; erewrite Hst1; simpl.
    - inversion_SOME is1; intros His1;rewrite His1; simpl. 
      * destruct (continue is1) eqn:CONT1.
        (* continue is0 = true *)
        intros; eapply IHpath; eauto.
        destruct i; simpl in * |- *; unfold sist in * |- *; try_simplify_someHyps.
        (* continue is0 = false -> EARLY EXIT *)
        destruct (symb_isteps path f st1) as [st2|] eqn: Hst2; simpl; eauto.
        destruct WF. erewrite symb_istep_default_succ; eauto.
        (* try_simplify_someHyps; eauto. *)
      * destruct (symb_isteps path f st1) as [st2|] eqn: Hst2; simpl; eauto.
    - intros His1;rewrite His1; simpl; auto.
Qed.

(*

(* Remark: the properties below do not hold, because of path=0!
   if we use [symb_isteps 0%nat f st = Some st], they hold...

   But these properties are probably not very useful for our goal.

*) 

Lemma symb_isteps_right_assoc_decompose f path: forall st st',
  symb_isteps (S path) f st = Some st' ->
  exists st0, symb_isteps path f st = Some st0 /\ symb_isteps 1%nat f st0 = Some st'.
Proof.
  induction path; simpl; eauto.
  intros st st'.
  inversion_SOME i1.
  inversion_SOME st1.
  try_simplify_someHyps; eauto.
Qed.

Lemma symb_isteps_right_assoc_compose f path: forall st st0 st',
  symb_isteps path f st = Some st0 ->
  symb_isteps 1%nat f st0 = Some st' ->
  symb_isteps (S path) f st = Some st'.
Proof.
  induction path.
  + intros st st0 st' H. simpl in H.
    try_simplify_someHyps; auto.
  + intros st st0 st'.
    assert (X:exists x, x=(S path)); eauto.
    destruct X as [x X]. 
    intros H1 H2. rewrite <- X.
    generalize H1; clear H1. simpl.
    inversion_SOME i1. intros Hi1; rewrite Hi1.
    inversion_SOME st1. intros Hst1; rewrite Hst1.
    subst; eauto.
Qed.
*)
