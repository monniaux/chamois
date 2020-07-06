(** Implementation and refinement of the symbolic execution
 *)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.
Require Import Errors Duplicate.
Require Import RTLpathSE_theory.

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

(* negation of sabort_local *)
Definition sok_local (ge: RTL.genv) (sp:val) (st: sistate_local) (rs0: regset) (m0: mem): Prop :=
  (st.(si_pre) ge sp rs0 m0)
  /\ seval_smem ge sp st.(si_smem) rs0 m0 <> None
  /\ forall (r: reg), seval_sval ge sp (si_sreg st r) rs0 m0 <> None.

Definition hsok_local ge sp (hst: hsistate_local) rs0 m0: Prop :=
     (forall sv, List.In sv (hsi_ok_lsval hst) -> seval_sval ge sp sv rs0 m0 <> None)
  /\ (forall sm, List.In sm (hsi_lsmem hst) -> seval_smem ge sp sm rs0 m0 <> None).

(* refinement link between a (st: sistate_local) and (hst: hsistate_local) *)
Definition hsistate_local_refines (hst: hsistate_local) (st: sistate_local) := forall ge sp rs0 m0,
     (sok_local ge sp st rs0 m0 <-> hsok_local ge sp hst rs0 m0)
  /\ (hsok_local ge sp hst rs0 m0 -> hsi_smem_eval ge sp hst rs0 m0 = seval_smem ge sp st.(si_smem) rs0 m0)
  /\ (hsok_local ge sp hst rs0 m0 -> forall r, hsi_sreg_eval ge sp hst r rs0 m0 = seval_sval ge sp (si_sreg st r) rs0 m0).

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

Lemma sok_local_set_mem st sm ge sp rs0 m0:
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
Qed.

Lemma hslocal_set_mem_correct hst st hsm sm:
  hsistate_local_refines hst st ->
  (forall ge sp rs0 m0, hsok_local ge sp hst rs0 m0 -> seval_smem ge sp hsm rs0 m0 = seval_smem ge sp sm rs0 m0) ->
  hsistate_local_refines (hslocal_set_smem hst hsm) (slocal_set_smem st sm).
Proof.
  intros LOCREF. intros SMEMEQ.
  intros ge sp rs0 m0. edestruct LOCREF as (OKEQ & SMEMEQ' & REGEQ). constructor; [|constructor].
  - rewrite hsok_local_set_mem.
    rewrite sok_local_set_mem.
    constructor.
    + intros (OKL & SMEMN). constructor. 2: rewrite SMEMEQ; auto.
      all: rewrite <- OKEQ; assumption.
    + intros (HOKL & HSMEM). rewrite OKEQ. constructor; auto.
      rewrite <- SMEMEQ; auto.
  - rewrite hsok_local_set_mem. intros (HOKL & HSMEM).
    simpl. apply SMEMEQ; assumption.
  - rewrite hsok_local_set_mem. intros (HOKL & HSMEM).
    simpl. intuition congruence.


(*   unfold hsistate_local_refines. 
  intros (OK & MEM & VAL) HSM; simpl. intros ge sp rs0 m0.
  rewrite hsok_local_set_mem.
  rewrite sok_local_set_mem.
  rewrite! OK.
  intuition congruence. *)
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

Definition ok_args hst ge sp rs0 m0 lsv sm :=
  hsok_local ge sp hst rs0 m0 ->  (seval_list_sval ge sp (list_sval_inj lsv) rs0 m0 <> None /\ seval_smem ge sp sm rs0 m0 <> None).

Lemma hslocal_set_sreg_correct hst st r (rsv:root_sval) lsv sm sv':
  hsistate_local_refines hst st ->
  (forall ge sp rs0 m0,
  ok_args hst ge sp rs0 m0 lsv sm ->
  (hsok_local ge sp hst rs0 m0 -> seval_sval ge sp sv' rs0 m0 = seval_sval ge sp (rsv lsv sm) rs0 m0) ) ->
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
    admit. (* TODO: the easiest case of all these TODO ? *)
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

Record hsstate := { hinternal:> hsistate; hfinal: sfval }.

(* CS: made hsstate_refines independent of ge, sp, rs0 and m0 *)
Definition hsstate_refines (hst: hsstate) (st:sstate): Prop :=
  hsistate_refines (hinternal hst) (internal st)
  /\ hfinal hst = final st. (* TODO *)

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

Lemma hsexec_final_correct hsl sl i:
  hsistate_local_refines hsl sl ->
  hsexec_final i hsl = sexec_final i sl.
Proof.
Admitted.

Definition init_hsistate_local := {| hsi_lsmem := Sinit::nil; hsi_ok_lsval := nil; hsi_sreg := PTree.empty sval |}.

Remark init_hsistate_local_correct:
  hsistate_local_refines init_hsistate_local init_sistate_local.
Proof.
  constructor; constructor.
  - intro. destruct H as (_ & SMEM & SVAL). constructor; simpl in *; [contradiction|].
    intros. destruct H; [|contradiction]. subst. discriminate.
  - intro. destruct H as (SVAL & SMEM). constructor; [simpl; auto|].
    constructor; simpl; discriminate.
  - intro. reflexivity.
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

(* FIXME - this lemma might be unprovable ?  SB: inutile en principe
Lemma hsistate_refines_determ hst st st':
  hsistate_refines hst st ->
  hsistate_refines hst st' ->
  st = st'.
Proof.
Admitted.
*)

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
    + eexists. constructor; [reflexivity|]. constructor; auto. simpl.
      eapply hsiexec_inst_correct in HINST; eauto. destruct HINST as (st' & SINST' & HREF').
      assert (s = st') by congruence. subst. assumption. (* admit. (* TODO - issue with scope ! *) *)
    + (* absurd case *)
      eapply hsiexec_inst_correct in HINST; eauto. destruct HINST as (st' & SINST' & _).
      rewrite SINST in SINST'. discriminate.
  - destruct (siexec_inst i st0) eqn:SINST.
    + (* absurd *)
      eapply hsiexec_inst_error in HINST; eauto. rewrite SINST in HINST. discriminate.
    + eexists. constructor; [reflexivity|]. constructor; auto. simpl.
      apply hsexec_final_correct; auto.
Qed.

(* NB: inutile en principe.
Lemma hsexec_complete f pc st:
  sexec f pc = Some st ->
  exists hst, hsexec f pc = Some hst /\ hsstate_refines hst st.
Proof.
  unfold sexec. intro. explore_hyp.
  eapply hsiexec_path_complete in EQ0; [| apply init_hsistate_correct].
  destruct EQ0 as (hst & HPATH & HREF).
  eexists. constructor.
  + unfold hsexec. rewrite EQ. rewrite HPATH.
    erewrite hsistate_refines_pceq; eauto. rewrite EQ1. reflexivity.
  + destruct (siexec_inst i s) eqn:EINST.
    - eapply hsiexec_inst_complete in EINST; eauto. destruct EINST as (hst' & HEINST & HREF').
      rewrite HEINST. constructor; auto.
    - eapply hsiexec_inst_none in EINST; eauto. rewrite EINST.
      constructor; auto. simpl.
      destruct HREF as (_ & _ & HLREF). apply hsexec_final_correct. assumption.
Qed.
*)

Definition hsstate_simu dm f (hst1 hst2: hsstate): Prop :=
  forall st1 st2,
  (* CS: this hypothesis is not needed? *)
(*   (forall s : ident, Genv.find_symbol ge2 s = Genv.find_symbol ge1 s) -> *)
  hsstate_refines hst1 st1 ->
  hsstate_refines hst2 st2 -> sstate_simu dm f st1 st2.

Definition hsstate_simub (dm: PTree.t node) (f: RTLpath.function) (hst1 hst2: hsstate) := OK tt. (* TODO *)

Lemma hsstate_simub_correct dm f hst1 hst2:
  hsstate_simub dm f hst1 hst2 = OK tt ->
  hsstate_simu dm f hst1 hst2.
Proof.
Admitted.

(* SB: Hum, le "exists st2" ne me plaît pas du tout ici...
Definition hsexec_simu dm (f1 f2: RTLpath.function) pc1 pc2: Prop :=
    forall hst1, hsexec f1 pc1 = Some hst1 -> 
    exists hst2, hsexec f2 pc2 = Some hst2 /\ hsstate_simu dm f1 hst1 hst2.


Lemma hsexec_sexec_simu dm f1 f2 pc1 pc2 hst1 hst2:
  hsexec f1 pc1 = Some hst1 ->
  hsexec f2 pc2 = Some hst2 ->
  hsstate_simu dm f1 hst1 hst2 -> sexec_simu dm f1 f2 pc1 pc2.
Proof.
  intros HSEXEC1 HSEXEC2 HESIMU.
  eapply HESIMU in HSEXEC. destruct HSEXEC as (hst' & HSEXEC' & HSSIMU).
  eapply HSSIMU in HREF. destruct HREF as (st' & HREF' & SSIMU).
  eapply hsexec_correct in HSEXEC'; eauto.
Qed.
*)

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

Definition simu_check (dm: PTree.t node) (f: RTLpath.function) (tf: RTLpath.function) := simu_check_rec dm f tf (PTree.elements dm).

Lemma simu_check_correct dm f tf:
  simu_check dm f tf = OK tt ->
  forall pc1 pc2, dm ! pc2 = Some pc1 ->
  sexec_simu dm f tf pc1 pc2.
Proof.
  unfold simu_check. intros. eapply PTree.elements_correct in H0.
  eapply simu_check_rec_correct; eassumption.
Qed.