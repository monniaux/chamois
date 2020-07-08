(** Implementation and refinement of the symbolic execution
 *)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.
Require Import Errors Duplicate.
Require Import RTLpathSE_theory.
Require Import Axioms.

Local Open Scope error_monad_scope.
Local Open Scope option_monad_scope.

(** * TODO: refine symbolic values/symbolic memories with hash-consed symbolic values *)

(* Implementation of local symbolic internal states 
TODO: use refined symbolic values instead of those from RTLpathSE_theory.
*)

(** name : Hash-consed Symbolic Internal state local. Later on we will use the
    refinement to introduce hash consing *)
Record hsistate_local := 
  { 
    (** [hsi_lsmem] represents the list of smem symbolic evaluations.
        The first one of the list is the current smem *)
    hsi_lsmem:> list smem;
    (** For the values in registers:
        1) we store a list of sval evaluations
        2) we encode the symbolic regset by a PTree *)
    hsi_ok_lsval: list sval;
    hsi_sreg:> PTree.t sval
  }.

Definition hsi_sreg_get (hst: PTree.t sval) r: sval :=
   match PTree.get r hst with 
   | None => Sinput r
   | Some sv => sv
   end.

(* NB: short cut for (seval_sval ge sp (hsi_sreg_get hst r) rs0 m0) *)
Definition hsi_sreg_eval ge sp (hst: PTree.t sval) r rs0 m0: option val :=
   match PTree.get r hst with 
   | None => Some (Regmap.get r rs0)
   | Some sv => seval_sval ge sp sv rs0 m0
   end.

Definition hsi_smem_get (hst: list smem): smem :=
   match hst with 
   | nil => Sinit
   | sm::_ => sm
   end.

(* NB: short cut for (seval_smem ge sp (hsi_smem_get hst) rs0 m0) *)
Definition hsi_smem_eval ge sp (hst: list smem) rs0 m0 : option mem :=
   match hst with 
   | nil => Some m0
   | sm::_ => seval_smem ge sp sm rs0 m0
   end.

(* (* negation of sabort_local *)
Definition sok_local (ge: RTL.genv) (sp:val) (st: sistate_local) (rs0: regset) (m0: mem): Prop :=
  (st.(si_pre) ge sp rs0 m0)
  /\ seval_smem ge sp st.(si_smem) rs0 m0 <> None
  /\ forall (r: reg), seval_sval ge sp (si_sreg st r) rs0 m0 <> None.

Definition hsok_local ge sp (hst: hsistate_local) rs0 m0: Prop :=
     (forall sv, List.In sv (hsi_ok_lsval hst) -> seval_sval ge sp sv rs0 m0 <> None)
  /\ (forall sm, List.In sm (hsi_lsmem hst) -> seval_smem ge sp sm rs0 m0 <> None). *)

(* refinement link between a (st: sistate_local) and (hst: hsistate_local) *)
Definition hsistate_local_refines (hst: hsistate_local) (st: sistate_local) := forall ge sp rs0 m0,
(*      (sok_local ge sp st rs0 m0 <-> hsok_local ge sp hst rs0 m0) *)
     ((* hsok_local ge sp hst rs0 m0 -> *) hsi_smem_eval ge sp hst rs0 m0 = seval_smem ge sp st.(si_smem) rs0 m0)
  /\ ((* hsok_local ge sp hst rs0 m0 -> *) forall r, hsi_sreg_eval ge sp hst r rs0 m0 = seval_sval ge sp (si_sreg st r) rs0 m0).

(* Syntax and semantics of symbolic exit states *)
(* TODO: add hash-consing *)
Record hsistate_exit := mk_hsistate_exit
  { hsi_cond: condition; hsi_scondargs: list_sval; hsi_elocal: hsistate_local; hsi_ifso: node }.

Definition hsistate_exit_refines (hext: hsistate_exit) (ext: sistate_exit): Prop :=
  hsi_cond hext = si_cond ext
  /\ hsi_scondargs hext = si_scondargs ext
  /\ hsistate_local_refines (hsi_elocal hext) (si_elocal ext)
  /\ hsi_ifso hext = si_ifso ext.

(** * Syntax and Semantics of symbolic internal state *)
Record hsistate := { hsi_pc: node; hsi_exits: list hsistate_exit; hsi_local: hsistate_local }.

Definition hsistate_refines (hst: hsistate) (st:sistate): Prop :=
  hsi_pc hst = si_pc st
  /\ list_forall2 hsistate_exit_refines (hsi_exits hst) (si_exits st)
  /\ hsistate_local_refines (hsi_local hst) (si_local st).

Lemma hsistate_refines_pceq st hst:
  hsistate_refines hst st ->
  (hsi_pc hst) = (si_pc st).
Proof.
  unfold hsistate_refines; intuition.
Qed.

Lemma hsistate_refines_imp_local_refines hst st:
   hsistate_refines hst st ->
   hsistate_local_refines (hsi_local hst) (si_local st).
Proof.
  unfold hsistate_refines; intuition.
Qed.

(** * Symbolic execution of one internal step 
  TODO: to refine symbolic values/symbolic memories with hash-consed symbolic values
*)

(** ** Assignment of memory *)
Definition hslocal_set_smem (hst:hsistate_local) (sm:smem) :=
  {| hsi_lsmem := sm::hsi_lsmem hst;
     hsi_ok_lsval := hsi_ok_lsval hst;
     hsi_sreg:= hsi_sreg hst
  |}.

(* Lemma sok_local_set_mem st sm ge sp rs0 m0:
  sok_local ge sp (slocal_set_smem st sm) rs0 m0 
  <-> (sok_local ge sp st rs0 m0 /\ seval_smem ge sp sm rs0 m0 <> None).
Proof.
  unfold slocal_set_smem, sok_local; simpl; intuition (subst; eauto).
Qed.

Lemma hsok_local_set_mem hst sm ge sp rs0 m0:
  hsok_local ge sp (hslocal_set_smem hst sm) rs0 m0 
  <-> (hsok_local ge sp hst rs0 m0 /\ seval_smem ge sp sm rs0 m0 <> None).
Proof.
  unfold hslocal_set_smem, hsok_local; simpl; intuition (subst; eauto).
Qed. *)

Lemma hslocal_set_mem_correct hst st hsm sm:
  hsistate_local_refines hst st ->
  (forall ge sp rs0 m0, (* hsok_local ge sp hst rs0 m0 -> *) seval_smem ge sp hsm rs0 m0 = seval_smem ge sp sm rs0 m0) ->
  hsistate_local_refines (hslocal_set_smem hst hsm) (slocal_set_smem st sm).
Proof.
  intros LOCREF. intros SMEMEQ.
  intros ge sp rs0 m0. edestruct LOCREF as ((* OKEQ & *) SMEMEQ' & REGEQ). constructor.
(*   - rewrite hsok_local_set_mem.
    rewrite sok_local_set_mem.
    constructor.
    + intros (OKL & SMEMN). constructor. 2: rewrite SMEMEQ; auto.
      all: rewrite <- OKEQ; assumption.
    + intros (HOKL & HSMEM). rewrite OKEQ. constructor; auto.
      rewrite <- SMEMEQ; auto. *)
  - (* rewrite hsok_local_set_mem. intros (HOKL & HSMEM). *)
    simpl. apply SMEMEQ; assumption.
  - (* rewrite hsok_local_set_mem. intros (HOKL & HSMEM). *)
    simpl. eassumption. (*  intuition congruence. *)
Qed.

(** ** Assignment of local state *)

Definition hsist_set_local (hst: hsistate) (pc: node) (hnxt: hsistate_local): hsistate :=
   {| hsi_pc := pc; hsi_exits := hst.(hsi_exits); hsi_local:= hnxt |}.

Lemma hsist_set_local_correct hst st pc hnxt nxt:
  hsistate_refines hst st ->
  hsistate_local_refines hnxt nxt ->
  hsistate_refines (hsist_set_local hst pc hnxt) (sist_set_local st pc nxt).
Proof.
  unfold hsistate_refines; simpl; intuition.
Qed.

(** ** Assignment of registers *)

(* locally new symbolic values during symbolic execution *)
Inductive root_sval: Type :=
| Rop (op:operation)
| Rload (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing)
.

Definition root_apply (rsv: root_sval) (lsv: list sval) (sm: smem): sval :=
  match rsv with
  | Rop op => Sop op (list_sval_inj lsv) sm
  | Rload trap chunk addr => Sload sm trap chunk addr (list_sval_inj lsv)
  end.
Coercion root_apply: root_sval >-> Funclass.

Local Open Scope lazy_bool_scope.

(* NB: return [false] if the rsv cannot fail *)
Definition may_trap (rsv: root_sval) (lsv: list sval) (sm: smem): bool :=
  match rsv with 
  | Rop op => is_trapping_op op ||| negb (Nat.eqb (length lsv) (args_of_operation op))  (* cf. lemma is_trapping_op_sound *)
  | Rload TRAP _ _  => true
  | _ => false
  end.

Lemma lazy_orb_negb_false (b1 b2:bool):
  (b1 ||| negb b2) = false <-> (b1 = false /\ b2 = true).
Proof.
  unfold negb; explore; simpl; intuition (try congruence).
Qed.

(* not used yet *)
Lemma may_trap_correct (ge: RTL.genv) (sp:val) (rsv: root_sval) (rs0: regset) (m0: mem) (lsv: list sval) (sm: smem):
  may_trap rsv lsv sm = false -> 
  seval_list_sval ge sp (list_sval_inj lsv) rs0 m0 <> None ->
  seval_smem ge sp sm rs0 m0 <> None ->
  seval_sval ge sp (rsv lsv sm) rs0 m0 <> None.
Proof.
  destruct rsv; simpl; try congruence.
  - rewrite lazy_orb_negb_false. intros (TRAP1 & TRAP2) OK1 OK2.
    explore; try congruence.
    eapply is_trapping_op_sound; eauto.
    admit. (* TODO *)
  - intros X OK1 OK2.
    explore; try congruence.
Admitted.

(* simplify a symbolic value before assignment to a register *)
Definition simplify (rsv: root_sval) lsv sm: sval :=
  match rsv with
  | Rload TRAP chunk addr => Sload sm NOTRAP chunk addr (list_sval_inj lsv)
  | Rop op =>
     match is_move_operation op lsv with
     | Some arg => arg  (* optimization of Omove *)
     | None => 
       if op_depends_on_memory op then
          rsv lsv sm
       else
          Sop op (list_sval_inj lsv) Sinit (* magically remove the dependency on sm ! *)
     end
  | _ => rsv lsv sm
  end.

Lemma simplify_correct (rsv: root_sval) lsv sm (ge: RTL.genv) (sp:val) (rs0: regset) (m0: mem) v:
  seval_sval ge sp (rsv lsv sm) rs0 m0 = Some v -> seval_sval ge sp (simplify rsv lsv sm) rs0 m0 = Some v.
Proof.
  destruct rsv; simpl; auto.
  - (* Rop *)
    destruct (seval_list_sval _ _ _ _) as [args|] eqn: Hargs; try congruence.
    destruct (seval_smem _ _ _ _) as [m|] eqn: Hm; try congruence.
    intros Hv.
    destruct (is_move_operation _ _) eqn: Hmove.
    + exploit is_move_operation_correct; eauto.
      intros (Hop & Hlsv); subst; simpl in *.
      explore. auto.
    + clear Hmove; destruct (op_depends_on_memory op) eqn: Hop; simpl; explore; try congruence.
      inversion Hargs; subst.
      erewrite op_depends_on_memory_correct; eauto.
  - (* Rload *)
    destruct trap; simpl; auto.
    destruct (seval_list_sval _ _ _ _) as [args|] eqn: Hargs; try congruence.
    destruct (eval_addressing _ _ _ _) as [a|] eqn: Ha; try congruence.
    destruct (seval_smem _ _ _ _) as [m|] eqn: Hm; try congruence.
    intros H; rewrite H; auto.
Qed.

Definition red_PTree_set (r:reg) (sv: sval) (hst: PTree.t sval): PTree.t sval :=
  match sv with
  | Sinput r' =>
     if Pos.eq_dec r r' 
     then PTree.remove r' hst
     else PTree.set r sv hst
  | _ => PTree.set r sv hst
  end.

Lemma red_PTree_set_correct (r:reg) (sv: sval) (hst: PTree.t sval) ge sp rs0 m0:
  hsi_sreg_eval ge sp (red_PTree_set r sv hst) r rs0 m0 = hsi_sreg_eval ge sp (PTree.set r sv hst) r rs0 m0.
Proof.
  destruct sv; simpl; auto.
  destruct (Pos.eq_dec r r0); auto.
  subst; unfold hsi_sreg_eval.
  rewrite PTree.grs, PTree.gss; simpl; auto.
Qed.

(* naive version:
@Cyril: éventuellement, tu peux utiliser la version naive dans un premier temps pour simplifier les preuves...

Definition naive_hslocal_set_sreg (hst:hsistate_local) (r:reg) (rsv:root_sval) lsv sm :=
  let sv := rsv lsv sm in
  {| hsi_lsmem := hsi_lsmem hst;
     hsi_ok_lsval := sv::(hsi_ok_lsval hst);
     hsi_sreg:= PTree.set r sv (hsi_sreg hst) |}.
*)

Definition hslocal_set_sreg (hst:hsistate_local) (r:reg) (rsv:root_sval) lsv sm :=
  {| hsi_lsmem := hsi_lsmem hst;
     hsi_ok_lsval := if may_trap rsv lsv sm then (rsv lsv sm)::(hsi_ok_lsval hst) else hsi_ok_lsval hst;
     hsi_sreg := red_PTree_set r (simplify rsv lsv sm) (hsi_sreg hst) |}.

Definition ok_args ge sp rs0 m0 lsv sm :=
  (* hsok_local ge sp hst rs0 m0 ->  *) 
  (seval_list_sval ge sp (list_sval_inj lsv) rs0 m0 <> None /\ seval_smem ge sp sm rs0 m0 <> None).

Lemma hslocal_set_sreg_correct hst st r (rsv:root_sval) lsv sm sv':
  hsistate_local_refines hst st ->
  (forall ge sp rs0 m0,
  ok_args (* hst *) ge sp rs0 m0 lsv sm ->
  ((* hsok_local ge sp hst rs0 m0 -> *) seval_sval ge sp sv' rs0 m0 = seval_sval ge sp (rsv lsv sm) rs0 m0) ) ->
  hsistate_local_refines (hslocal_set_sreg hst r rsv lsv sm) (slocal_set_sreg st r sv').
Admitted.

(** ** Execution of one instruction *)

Definition hsiexec_inst (i: instruction) (hst: hsistate): option hsistate := 
  match i with
  | Inop pc' => 
      Some (hsist_set_local hst pc' hst.(hsi_local))
  | Iop op args dst pc' =>
      let prev := hst.(hsi_local) in
      let vargs := List.map (hsi_sreg_get prev) args in
      let next := hslocal_set_sreg prev dst (Rop op) vargs (hsi_smem_get prev) in
      Some (hsist_set_local hst pc' next)
  | Iload trap chunk addr args dst pc' =>
      let prev := hst.(hsi_local) in
      let vargs := List.map (hsi_sreg_get prev) args in
      let next := hslocal_set_sreg prev dst (Rload trap chunk addr) vargs (hsi_smem_get prev) in
      Some (hsist_set_local hst pc' next)
  | Istore chunk addr args src pc' =>
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let next := hslocal_set_smem prev (Sstore (hsi_smem_get prev) chunk addr vargs (hsi_sreg_get prev src)) in
      Some (hsist_set_local hst pc' next)
   | Icond cond args ifso ifnot _ =>
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let ex := {| hsi_cond:=cond; hsi_scondargs:=vargs; hsi_elocal := prev; hsi_ifso := ifso |} in
      Some {| hsi_pc := ifnot; hsi_exits := ex::hst.(hsi_exits); hsi_local := prev |}
  | _ => None (* TODO jumptable ? *)
  end.

Local Hint Resolve hsist_set_local_correct hsistate_refines_imp_local_refines hslocal_set_mem_correct: core.

Lemma seval_sval_refines hst st ge sp rs0 m0 p:
(*   sok_local ge sp st rs0 m0 -> *)
  hsistate_local_refines hst st ->
  seval_sval ge sp (hsi_sreg_get hst p) rs0 m0 = seval_sval ge sp (si_sreg st p) rs0 m0.
Proof.
  intros (* OKL *) HREF. destruct (HREF ge sp rs0 m0) as ((* OKEQ & *) _ & RSEQ).
  (* apply OKEQ in OKL. rewrite <- (RSEQ OKL p). *)
  rewrite <- (RSEQ p).
  unfold hsi_sreg_get, hsi_sreg_eval. destruct (hst ! p); auto.
Qed.

Lemma seval_list_sval_refines hsl sl ge sp rs0 m0 l:
(*   sok_local ge sp sl rs0 m0 -> *)
  hsistate_local_refines hsl sl ->
  seval_list_sval ge sp (list_sval_inj (map (hsi_sreg_get hsl) l)) rs0 m0 =
  seval_list_sval ge sp (list_sval_inj (map (si_sreg sl) l)) rs0 m0.
Proof.
  intros (* OKL *) HLREF. destruct (HLREF ge sp rs0 m0) as ((* OKEQ & *) _ & RSEQ).
  induction l; simpl; auto.
  erewrite seval_sval_refines; eauto. rewrite IHl. destruct (seval_sval ge sp _ _ _); reflexivity.
Qed.

Lemma seval_smem_refines hst st rs0 m0 ge sp:
  hsistate_local_refines hst st ->
  seval_smem ge sp (hsi_smem_get hst) rs0 m0 = seval_smem ge sp (si_smem st) rs0 m0.
Proof.
Admitted.

Lemma hsiexec_inst_correct i hst hst' st:
  hsiexec_inst i hst = Some hst' ->
  hsistate_refines hst st ->
  exists st',
     siexec_inst i st = Some st'
  /\ hsistate_refines hst' st'.
Proof.
  destruct i; simpl; intros STEPI; inversion_clear STEPI; try (discriminate).
  - (* Inop *) intros REF; eexists; split; eauto.
  - (* Iop *) intros REF; eexists; split; eauto.
    eapply hsist_set_local_correct; eauto.
    eapply hslocal_set_sreg_correct; eauto. admit.
(*     + admit. (* TODO *)
    + simpl. admit. (* TODO *) *)
  - (* Iload *) intros REF; eexists; split; eauto.
    eapply hsist_set_local_correct; eauto.
    eapply hslocal_set_sreg_correct; eauto. admit.
(*     + admit. (* TODO *)
    + simpl. admit. (* TODO *) *)
  - (* Istore *) intros REF; eexists; split; eauto.
    eapply hsist_set_local_correct; eauto.
    eapply hslocal_set_mem_correct; eauto.
    intros. simpl. destruct REF as (_ & _ & LREF).
    erewrite seval_list_sval_refines; eauto.
    erewrite seval_smem_refines; eauto.
    erewrite seval_sval_refines; eauto.
  - (* Icond *) intros REF; eexists; split; eauto.
    admit. (* TODO *)
Admitted.


Lemma hsiexec_inst_error i hst st:
  hsiexec_inst i hst = None ->
  hsistate_refines hst st ->
  siexec_inst i st = None.
Proof.
Admitted.

Fixpoint hsiexec_path (path:nat) (f: function) (hst: hsistate): option hsistate :=
  match path with
  | O => Some hst
  | S p =>
    SOME i <- (fn_code f)!(hst.(hsi_pc)) IN
    SOME hst1 <- hsiexec_inst i hst IN
    hsiexec_path p f hst1
  end.

(* On ne devrait pas avoir besoin de ça !
Lemma hsiexec_path_complete ps f st st' hst:
  siexec_path ps f st = Some st' ->
  hsistate_refines hst st ->
  exists hst',
     hsiexec_path ps f hst = Some hst'
  /\ hsistate_refines hst' st'.
Proof.
Admitted.
*)

Lemma hsiexec_path_correct ps f hst hst' st:
  hsiexec_path ps f hst = Some hst' ->
  hsistate_refines hst st ->
  exists st',
     siexec_path ps f st = Some st'
  /\ hsistate_refines hst' st'.
Proof.
Admitted.

(* Definition hfinal_refines hfv fv := forall pge ge sp npc stk f rs0 m0 rs' m' t s',
  ssem_final pge ge sp npc stk f rs0 m0 hfv rs' m' t s' <-> ssem_final pge ge sp npc stk f rs0 m0 fv rs' m' t s'. *)

(* FIXME - too strong, let's change it later.. *)
Definition hfinal_refines (hfv fv: sfval) := hfv = fv.

Remark hfinal_refines_snone: hfinal_refines Snone Snone.
Proof.
Admitted.

Record hsstate := { hinternal:> hsistate; hfinal: sfval }.

Definition hsstate_refines (hst: hsstate) (st:sstate): Prop :=
  hsistate_refines (hinternal hst) (internal st)
  /\ hfinal_refines (hfinal hst) (final st).

Definition hsexec_final (i: instruction) (prev: hsistate_local): sfval := 
  match i with
  | Icall sig ros args res pc => 
    let svos := sum_left_map (hsi_sreg_get prev) ros in
    let sargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
    Scall sig svos sargs res pc
  | Itailcall sig ros args =>
    let svos := sum_left_map (hsi_sreg_get prev) ros in
    let sargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
    Stailcall sig svos sargs
  | Ibuiltin ef args res pc =>
    let sargs := List.map (builtin_arg_inj (hsi_sreg_get prev)) args in
    Sbuiltin ef sargs res pc
  | Ireturn or => 
    let sor := SOME r <- or IN Some (hsi_sreg_get prev r) in
    Sreturn sor
  | Ijumptable reg tbl =>
    let sv := hsi_sreg_get prev reg in
    Sjumptable sv tbl
  | _ => Snone
  end.

(* Lemma local_refines_sreg_get hsl sl ge sp rs0 m0:
  hsistate_local_refines hsl sl ->
  sok_local ge sp sl rs0 m0 ->
  hsi_sreg_get hsl = si_sreg sl.
Proof.
  intros HREF SOKL. apply functional_extensionality. intro r.
  destruct (HREF ge sp rs0 m0) as (OKEQ & MEMEQ & RSEQ).
  apply OKEQ in SOKL. pose (RSEQ SOKL r) as EQ.
  unfold hsi_sreg_get. 
Admitted. *)

Lemma sfind_function_conserves hsl sl pge ge sp s rs0 m0:
  hsistate_local_refines hsl sl ->
  sfind_function pge ge sp (sum_left_map (hsi_sreg_get hsl) s) rs0 m0 =
  sfind_function pge ge sp (sum_left_map (si_sreg sl) s) rs0 m0.
Admitted.

Lemma hsexec_final_correct hsl sl i:
  hsistate_local_refines hsl sl ->
  hfinal_refines (hsexec_final i hsl) (sexec_final i sl).
Proof.
(*   destruct i; simpl; intros HLREF; try (apply hfinal_refines_snone).
  (* Scall *)
  - constructor.
    + intro. inv H. constructor; auto.
      ++ erewrite <- sfind_function_conserves; eauto.
      ++ erewrite <- seval_list_sval_refines; eauto.
    + intro. inv H. constructor; auto.
      ++ erewrite sfind_function_conserves; eauto.
      ++ erewrite seval_list_sval_refines; eauto.
  (* Stailcall *)
  - admit.
  (* Sbuiltin *)
  - admit.
  (* Sjumptable *)
  - admit.
  (* Sreturn *)
  - admit. *)
Admitted.



Definition init_hsistate_local := {| hsi_lsmem := Sinit::nil; hsi_ok_lsval := nil; hsi_sreg := PTree.empty sval |}.

Remark init_hsistate_local_correct:
  hsistate_local_refines init_hsistate_local init_sistate_local.
Proof.
  constructor.
(*   - intro. destruct H as (_ & SMEM & SVAL). constructor; simpl in *; [contradiction|].
    intros. destruct H; [|contradiction]. subst. discriminate. *)
(*   - intro. destruct H as (SVAL & SMEM). constructor; [simpl; auto|].
    constructor; simpl; discriminate. *)
  - reflexivity.
  - intros. simpl. unfold hsi_sreg_eval. rewrite PTree.gempty. reflexivity.
Qed.

Definition init_hsistate pc := {| hsi_pc := pc; hsi_exits := nil; hsi_local := init_hsistate_local |}.

Remark init_hsistate_correct pc:
  hsistate_refines (init_hsistate pc) (init_sistate pc).
Proof.
  constructor; constructor; simpl; auto.
  - apply list_forall2_nil.
  - apply init_hsistate_local_correct.
Qed.

Definition hsexec (f: function) (pc:node): option hsstate :=
  SOME path <- (fn_path f)!pc IN
  SOME hst <- hsiexec_path path.(psize) f (init_hsistate pc) IN
  SOME i <- (fn_code f)!(hst.(hsi_pc)) IN
  Some (match hsiexec_inst i hst with
       | Some hst' => {| hinternal := hst'; hfinal := Snone |}
       | None => {| hinternal := hst; hfinal := hsexec_final i hst.(hsi_local) |}
       end).

Lemma hsexec_correct f pc hst:
  hsexec f pc = Some hst ->
  exists st, sexec f pc = Some st /\
    hsstate_refines hst st.
Proof.
  unfold hsexec. intro. explore_hyp.
  unfold sexec. rewrite EQ.
  eapply hsiexec_path_correct in EQ0; [| apply init_hsistate_correct].
  destruct EQ0 as (st0 & SPATH & REF0). rewrite SPATH.
  erewrite <- hsistate_refines_pceq; eauto. rewrite EQ1.
  destruct (hsiexec_inst i h) eqn:HINST.
  - destruct (siexec_inst i st0) eqn:SINST.
    + eexists. constructor; [reflexivity|]. constructor; auto; simpl; [|apply hfinal_refines_snone].
      eapply hsiexec_inst_correct in HINST; eauto. destruct HINST as (st' & SINST' & HREF').
      assert (s = st') by congruence. subst. assumption.
    + (* absurd case *)
      eapply hsiexec_inst_correct in HINST; eauto. destruct HINST as (st' & SINST' & _).
      rewrite SINST in SINST'. discriminate.
  - destruct (siexec_inst i st0) eqn:SINST.
    + (* absurd *)
      eapply hsiexec_inst_error in HINST; eauto. rewrite SINST in HINST. discriminate.
    + eexists. constructor; [reflexivity|]. constructor; auto. simpl.
      apply hsexec_final_correct; auto.
Qed.

(** TODO: all this needs to be adapted

Definition hsilocal_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsistate_local) := OK tt.

Definition hsilocal_simu dm f (hst1 hst2: hsistate_local): Prop := forall st1 st2,
  hsistate_local_refines hst1 st1 ->
  hsistate_local_refines hst2 st2 ->
  silocal_simu dm f st1 st2.

Lemma hsilocal_simub_correct dm f hst1 hst2:
  hsilocal_simub dm f hst1 hst2 = OK tt ->
  hsilocal_simu dm f hst1 hst2.
Proof.
Admitted.

Lemma hsilocal_simub_eq dm f hsl1 hsl2:
  hsilocal_simub dm f hsl1 hsl2 = OK tt ->
     hsi_sreg_get (hsi_sreg hsl1) = hsi_sreg_get (hsi_sreg hsl2)
  /\ hsi_smem_get (hsi_lsmem hsl1) = hsi_smem_get (hsi_lsmem hsl2).
Proof.
Admitted.

Definition hsiexit_simub (dm: PTree.t node) (f: RTLpath.function) (hse1 hse2: hsistate_exit) :=
  if (eq_condition (hsi_cond hse1) (hsi_cond hse2)) then
    do _ <- list_sval_simub (hsi_scondargs hse1) (hsi_scondargs hse2);
    do _ <- hsilocal_simub dm f (hsi_elocal hse1) (hsi_elocal hse2);
    revmap_check_single dm (hsi_ifso hse1) (hsi_ifso hse2)
  else Error (msg "siexit_simub: conditions do not match")
.

Definition hsiexit_simu dm f hse1 hse2: Prop := forall se1 se2,
  hsistate_exit_refines hse1 se1 ->
  hsistate_exit_refines hse2 se2 ->
  siexit_simu dm f se1 se2.

(* Lemma seval_condition_refines hst hst' ge sp cond args rs m:
  hsi_smem_get hst = hsi_smem_get hst' ->
  seval_condition ge sp cond args (si_smem hst) rs m = seval_condition ge sp cond args (si_smem hst') rs m. *)


Lemma seval_condition_refines hst st ge sp cond args rs m:
  hsistate_local_refines hst st ->
  seval_condition ge sp cond args (hsi_smem_get hst) rs m = seval_condition ge sp cond args (si_smem st) rs m.
Proof.
Admitted.

Lemma hsiexit_simub_correct dm f hse1 hse2:
  hsiexit_simub dm f hse1 hse2 = OK tt ->
  hsiexit_simu dm f hse1 hse2.
Proof.
  unfold hsiexit_simub. intro. explore.
  apply list_sval_simub_correct in EQ0. exploit hsilocal_simub_eq; eauto.
  intros (SREGEQ & SMEMEQ).
  apply hsilocal_simub_correct in EQ2.
  apply revmap_check_single_correct in EQ3.
  intros se1 se2 HEREF1 HEREF2.
  destruct HEREF1 as (HCOND1 & HARGS1 & HLREF1 & HIFSO1).
  destruct HEREF2 as (HCOND2 & HARGS2 & HLREF2 & HIFSO2).
  constructor.
  - unfold siexit_simu_ssem. intros sp ge ge' GFS LOK rs m is SEMEXIT.
    destruct SEMEXIT as (SCOND & SLOCAL & SIFSO).
    let H0 := fresh "SLOCAL" in assert (H0 := SLOCAL).
    eapply EQ2 in SLOCAL0; eauto. destruct SLOCAL0 as (is2 & SLOCAL' & ISIMU).
    destruct is2 as [icont ipc irs imem]. simpl in *.
    exists (mk_istate icont (si_ifso se2) irs imem). simpl.
    constructor; auto.
    + repeat (constructor; auto).
      rewrite <- HARGS2. rewrite <- EQ0.
      rewrite <- HCOND2. rewrite <- e.
      erewrite <- seval_condition_refines; eauto. rewrite <- SMEMEQ.
      rewrite HARGS1. rewrite HCOND1. erewrite seval_condition_refines; eauto.
      erewrite seval_condition_preserved; eauto.
    + unfold istate_simu in *. destruct (icontinue is) eqn:ICONT.
      * destruct ISIMU as (A & B & C). constructor; auto.
      * destruct ISIMU as (path & PATHEQ & ISIMU & REVEQ). exists path.
        repeat (constructor; auto). simpl in *. congruence.
  - unfold siexit_simu_cond. intros sp ge ge' GFS rs m. erewrite seval_condition_preserved; eauto.
    rewrite <- HARGS2. rewrite <- HCOND2. erewrite <- seval_condition_refines; eauto.
    rewrite <- HARGS1. rewrite <- HCOND1. erewrite <- seval_condition_refines; eauto.
    congruence.
Qed.

Fixpoint hsiexits_simub (dm: PTree.t node) (f: RTLpath.function) (lhse1 lhse2: list hsistate_exit) :=
  match lhse1 with
  | nil =>
      match lhse2 with
      | nil => OK tt
      | _ => Error (msg "siexists_simub: sle1 and sle2 lengths do not match")
      end
  | hse1 :: lhse1 =>
      match lhse2 with
      | nil => Error (msg "siexits_simub: sle1 and sle2 lengths do not match")
      | hse2 :: lhse2 =>
          do _ <- hsiexit_simub dm f hse1 hse2;
          do _ <- hsiexits_simub dm f lhse1 lhse2;
          OK tt
      end
  end.

Definition hsiexits_simu dm f (hse1 hse2: list hsistate_exit): Prop := forall se1 se2,
  list_forall2 hsistate_exit_refines hse1 se1 ->
  list_forall2 hsistate_exit_refines hse2 se2 ->
  siexits_simu dm f se1 se2.

Lemma hsiexits_simub_correct dm f lhse1: forall lhse2,
  hsiexits_simub dm f lhse1 lhse2 = OK tt ->
  hsiexits_simu dm f lhse1 lhse2.
Proof.
  induction lhse1.
  - simpl. intros. destruct lhse2; try discriminate. intros se1 se2 HEREF1 HEREF2.
    inv HEREF1. inv HEREF2. constructor.
  - (* simpl. *) unfold hsiexits_simub. intros. destruct lhse2; try discriminate. explore.
    fold hsiexits_simub in EQ1.
    apply hsiexit_simub_correct in EQ. apply IHlhse1 in EQ1.
    intros se1 se2 HEREF1 HEREF2. inv HEREF1. inv HEREF2. constructor; auto.
    apply EQ1; assumption.
Qed.

Definition hsistate_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsistate) :=
  do _ <- hsilocal_simub dm f (hsi_local hst1) (hsi_local hst2);
  do _ <- hsiexits_simub dm f (hsi_exits hst1) (hsi_exits hst2);
  OK tt.

Definition hsistate_simu dm f (hst1 hst2: hsistate): Prop := forall st1 st2,
  hsistate_refines hst1 st1 ->
  hsistate_refines hst2 st2 ->
  sistate_simu dm f st1 st2.

(* Very adapted from sistate_simub_correct ---> should delete sistate_simub_correct after *)
Lemma hsistate_simub_correct dm f hst1 hst2:
  hsistate_simub dm f hst1 hst2 = OK tt ->
  hsistate_simu f dm hst1 hst2.
Proof.
  unfold hsistate_simub. intro. explore. unfold hsistate_simu.
  intros st1 st2 HREF1 HREF2 sp ge1 ge2 GFS LOK rs m is1 SEMI.
  destruct HREF1 as (PCEQ1 & HEREF1 & HLREF1). destruct HREF2 as (PCEQ2 & HEREF2 & HLREF2).
  exploit hsiexits_simub_correct; eauto. intro ESIMU.
  unfold ssem_internal in SEMI. destruct (icontinue _) eqn:ICONT.
  - destruct SEMI as (SSEML & PCEQ & ALLFU).
    exploit silocal_simub_correct; eauto. intros (is2 & SSEML' & ISIMU).
    destruct is2 as [icont2 ipc2 irs2 imem2]. simpl in *.
    exists (mk_istate icont2 (si_pc st2) irs2 imem2). constructor; auto.
    + unfold ssem_internal. simpl.
      unfold istate_simu in ISIMU. rewrite ICONT in ISIMU.
      destruct ISIMU as (CONTEQ & RSEQ & MEMEQ). simpl in *.
      rewrite <- CONTEQ. rewrite ICONT.
      constructor; [|constructor]; [eassumption | auto | eapply siexits_simu_all_fallthrough; eauto].
    + unfold istate_simu in *; simpl in *. rewrite ICONT in ISIMU. rewrite ICONT.
      destruct ISIMU as (A & B & C). simpl in *. constructor; auto.
  - destruct SEMI as (ext & lx & SSEME & ALLFU).
    exploit siexits_simu_all_fallthrough_upto; eauto. intros (ext2 & lx2 & ALLFU2 & LENEQ).
    assert (EXTSIMU: siexit_simu dm f ext ext2). {
      eapply list_forall2_nth_error; eauto.
      - destruct ALLFU as (ITAIL & _). eapply is_tail_nth_error; eauto.
      - destruct ALLFU2 as (ITAIL & _). eapply is_tail_nth_error in ITAIL.
        assert (LENEQ': length (si_exits st1) = length (si_exits st2)) by (eapply list_forall2_length; eauto).
        congruence. }
    destruct EXTSIMU as (SEMSIMU & _). eapply SEMSIMU in SSEME; eauto.
    destruct SSEME as (is2 & SSEME2 & ISIMU).
    unfold istate_simu in ISIMU. rewrite ICONT in ISIMU. destruct ISIMU as (path & PATHEQ & SIMULIVE & REVBIND).
    destruct SIMULIVE as (CONTEQ & REGLIVE & MEMEQ).
    unfold ssem_internal. exists is2.
    rewrite <- CONTEQ. rewrite ICONT. constructor; auto.
    + eexists; eexists; constructor; eauto.
    + unfold istate_simu. rewrite ICONT. eexists. repeat (constructor; eauto).
  Unshelve. apply dm. (* Very weird to have this *)
Qed.

Definition hsstate_simu dm f (hst1 hst2: hsstate): Prop :=
  forall st1 st2,
  (* CS: this hypothesis is not needed? *)
(*   (forall s : ident, Genv.find_symbol ge2 s = Genv.find_symbol ge1 s) -> *)
  hsstate_refines hst1 st1 ->
  hsstate_refines hst2 st2 -> sstate_simu f dm st1 st2.

Definition hsstate_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsstate) :=
  do u1 <- hsistate_simub dm f (hinternal hst1) (hinternal hst2);
  do u2 <- sfval_simub dm f (hsi_pc hst1) (hsi_pc hst2) (hfinal hst1) (hfinal hst2);
  OK tt.

Lemma hsstate_simub_correct dm f hst1 hst2:
  hsstate_simub dm f hst1 hst2 = OK tt ->
  hsstate_simu f dm hst1 hst2.
Proof.
  unfold hsstate_simub. intro. explore.
  apply sfval_simub_correct in EQ1. apply hsistate_simub_correct in EQ.
  intros st1 st2 (LREF & FREF) (LREF' & FREF').
  constructor; [auto|].
  destruct LREF as (PCEQ & _ & _). destruct LREF' as (PCEQ' & _ & _).
  rewrite <- PCEQ. rewrite <- PCEQ'. rewrite <- FREF. rewrite <- FREF'.
  assumption.
  (* FIXME - that proof will have to be changed once hfinal_refines is more complex *)
Qed.

Definition simu_check_single (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) (m: node * node) :=
  let (pc2, pc1) := m in
  match (hsexec f pc1) with
  | None => Error (msg "simu_check_single: hsexec f pc1 failed")
  | Some hst1 =>
      match (hsexec tf pc2) with
      | None => Error (msg "simu_check_single: hsexec tf pc2 failed")
      | Some hst2 => hsstate_simub dm f hst1 hst2
      end
  end.

Lemma simu_check_single_correct dm tf f pc1 pc2:
  simu_check_single dm f tf (pc2, pc1) = OK tt ->
  sexec_simu dm f tf pc1 pc2.
Proof.
  unfold simu_check_single. intro.
  unfold sexec_simu.
  intros st1 SEXEC.
  explore.
  exploit hsexec_correct; eauto.
  intros (st2 & SEXEC2 & REF2).
  clear EQ0. (* now, useless in principle and harmful for the next [exploit] *)
  exploit hsexec_correct; eauto.
  intros (st0 & SEXEC1 & REF1).
  rewrite SEXEC1 in SEXEC; inversion SEXEC; subst.
  eexists; split; eauto.
  eapply hsstate_simub_correct; eauto.
Qed.

Fixpoint simu_check_rec (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) lm :=
  match lm with
  | nil => OK tt
  | m :: lm => do u1 <- simu_check_single dm f tf m;
               do u2 <- simu_check_rec dm f tf lm;
               OK tt
  end.

Lemma simu_check_rec_correct dm f tf pc1 pc2: forall lm,
  simu_check_rec dm f tf lm = OK tt ->
  In (pc2, pc1) lm ->
  sexec_simu dm f tf pc1 pc2.
Proof.
  induction lm.
  - simpl. intuition.
  - simpl. intros. explore. destruct H0.
    + subst. eapply simu_check_single_correct; eauto.
    + eapply IHlm; assumption.
Qed.
*)

Definition simu_check (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) := 
   (* TODO: adapt this
   simu_check_rec dm f tf (PTree.elements dm)
   *)
   OK tt.

Lemma simu_check_correct dm f tf:
  simu_check dm f tf = OK tt ->
  forall pc1 pc2, dm ! pc2 = Some pc1 ->
  sexec_simu dm f tf pc1 pc2.
Admitted.
(* TODO: adapt this.
Proof.
  unfold simu_check. intros. eapply PTree.elements_correct in H0.
  eapply simu_check_rec_correct; eassumption.
Qed.*)