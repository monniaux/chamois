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

(*
(* TODO: for the implementation of the symbolic execution. 
   It is important to remove dependency of Op on memory.
   Here is an way to formalize this *)

Parameter mem_irrel: operation -> bool. (* TODO: TO PROVIDE FOR EACH BACKEND ? *)
Hypothesis eval_operation_mem_irrel: forall (ge: RTL.genv) sp o args m1 m2, mem_irrel o = true -> eval_operation ge sp o args m1 = eval_operation ge sp o args m2.

*)

(** * TODO: refine symbolic values/symbolic memories with hash-consed symbolic values + non-trapping operations + non-memory dependent operations *)

(* Implementation of local symbolic internal states 
TODO: use refined symbolic values instead of those from RTLpathSE_theory.
*)

(** name : Hash-consed Symbolic Internal state local. Later on we will use the
    refinement to introduce hash consing *)
Record hsistate_local := 
  { 
    (** [hsi_lsmem] represents the list of smem symbolic evaluations.
        The first one of the list is the current smem *)
    hsi_lsmem: list smem;
    (** For the values in registers:
        1) we store a list of sval evaluations
        2) we encode the symbolic regset by a PTree *)
    hsi_ok_lsval: list sval;
    hsi_sreg: PTree.t sval
  }.

Definition hsi_sreg_get (hst: hsistate_local) r: sval :=
   match PTree.get r (hsi_sreg hst) with 
   | None => Sinput r
   | Some sv => sv
   end.

(* NB: short cut for (seval_sval ge sp (hsi_sreg_get hst r) rs0 m0) *)
Definition hsi_sreg_eval ge sp (hst: hsistate_local) r rs0 m0: option val :=
   match PTree.get r (hsi_sreg hst) with 
   | None => Some (Regmap.get r rs0)
   | Some sv => seval_sval ge sp sv rs0 m0
   end.

Definition hsi_smem_get (hst: hsistate_local): smem :=
   match hsi_lsmem hst with 
   | nil => Sinit
   | sm::_ => sm
   end.

(* NB: short cut for (seval_smem ge sp (hsi_smem_get hst) rs0 m0) *)
Definition hsi_smem_eval ge sp (hst: hsistate_local) rs0 m0 : option mem :=
   match hsi_lsmem hst with 
   | nil => Some m0
   | sm::_ => seval_smem ge sp sm rs0 m0
   end.

(* negation of sabort_local *)
Definition sok_local (ge: RTL.genv) (sp:val) (st: sistate_local) (rs0: regset) (m0: mem): Prop :=
  (st.(si_pre) ge sp rs0 m0)
  /\ seval_smem ge sp st.(si_smem) rs0 m0 <> None
  /\ forall (r: reg), seval_sval ge sp (si_sreg st r) rs0 m0 <> None.

Definition hsok_local ge sp (hst: hsistate_local) rs0 m0: Prop :=
     forall sv, List.In sv (hsi_ok_lsval hst) -> seval_sval ge sp sv rs0 m0 <> None
  /\ forall sm, List.In sm (hsi_lsmem hst) -> seval_smem ge sp sm rs0 m0 <> None.

(* refinement link between a (st: sistate_local) and (hst: hsistate_local) *)
Definition hsistate_local_refines ge sp (hst: hsistate_local) (st: sistate_local)  :=
     (forall rs0 m0, sok_local ge sp st rs0 m0 <-> hsok_local ge sp hst rs0 m0)
  /\ (forall rs0 m0, hsok_local ge sp hst rs0 m0 -> hsi_smem_eval ge sp hst rs0 m0 = seval_smem ge sp st.(si_smem) rs0 m0)
  /\ (forall rs0 m0 r, hsok_local ge sp hst rs0 m0 -> hsi_sreg_eval ge sp hst r rs0 m0 = seval_sval ge sp (si_sreg st r) rs0 m0).

(* Syntax and semantics of symbolic exit states *)
(* TODO: add hash-consing *)
Record hsistate_exit := mk_hsistate_exit
  { hsi_cond: condition; hsi_scondargs: list_sval; hsi_elocal: hsistate_local; hsi_ifso: node }.

Definition hsistate_exit_refines (ge: RTL.genv) (sp: val) (hext: hsistate_exit) (ext: sistate_exit): Prop :=
  hsi_cond hext = si_cond ext
  /\ hsi_scondargs hext = si_scondargs ext
  /\ hsistate_local_refines ge sp (hsi_elocal hext) (si_elocal ext)
  /\ hsi_ifso hext = si_ifso ext.

(** * Syntax and Semantics of symbolic internal state *)
Record hsistate := { hsi_pc: node; hsi_exits: list hsistate_exit; hsi_local: hsistate_local }.

Definition hsistate_refines (ge: RTL.genv) (sp: val) (hst: hsistate) (st:sistate): Prop :=
  hsi_pc hst = si_pc st
  /\ list_forall2 (hsistate_exit_refines ge sp) (hsi_exits hst) (si_exits st)
  /\ hsistate_local_refines ge sp (hsi_local hst) (si_local st).

(** * Symbolic execution of one internal step 
  TODO: to refine symbolic values/symbolic memories with hash-consed symbolic values + non-trapping operations + non-memory dependent operations 
*)

Definition hslocal_set_smem (hst:hsistate_local) (sm:smem) :=
  {| hsi_lsmem := sm::hsi_lsmem hst;
     hsi_ok_lsval := hsi_ok_lsval hst;
     hsi_sreg:= hsi_sreg hst
  |}.

(* NB: return [false] if the sv cannot fail *)
Definition may_trap (sv: sval): bool :=
  match sv with 
  (* | Sinput _ => false *) (* TODO: is it useful here ? *)
  | Sload _ NOTRAP _ _ _ => false
  | _ => true (* TODO: to refine for the refined operations *)
  end.

(* version without trapping of a may_trap operation. Identity if there is no such version *)
Definition try_untrap (sv: sval): sval :=
  match sv with
  | Sload sm TRAP chunk addr lsv => Sload sm NOTRAP chunk addr lsv
  | _ => sv
  end.
 
(* naive version 
Definition naive_hslocal_set_sreg (hst:hsistate_local) (r:reg) (sv:sval) :=
  {| hsi_lsmem := hsi_lsmem hst;
     hsi_ok_lsval := sv::(hsi_ok_lsval hst);
     hsi_sreg:= PTree.set r sv (hsi_sreg hst) |}. 
*)

Definition hslocal_set_sreg (hst:hsistate_local) (r:reg) (sv:sval) :=
  {| hsi_lsmem := hsi_lsmem hst;
     hsi_ok_lsval := if may_trap sv then sv::(hsi_ok_lsval hst) else hsi_ok_lsval hst;
     hsi_sreg := PTree.set r (try_untrap sv) (hsi_sreg hst) |}.

Definition hsist_set_local (hst: hsistate) (pc: node) (nxt: hsistate_local): option hsistate :=
   Some {| hsi_pc := pc; hsi_exits := hst.(hsi_exits); hsi_local:= nxt |}.

Definition hsiexec_inst (i: instruction) (hst: hsistate): option hsistate := 
  match i with
  | Inop pc' => 
      hsist_set_local hst pc' hst.(hsi_local)
  | Iop op args dst pc' => (* TODO: deal with non-trapping operations *)
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let next := hslocal_set_sreg prev dst (Sop op vargs (hsi_smem_get prev)) in
      hsist_set_local hst pc' next
  | Istore chunk addr args src pc' =>
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let next := hslocal_set_smem prev (Sstore (hsi_smem_get prev) chunk addr vargs (hsi_sreg_get prev src)) in
      hsist_set_local hst pc' next
  | Iload trap chunk addr args dst pc' =>
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let next := hslocal_set_sreg prev dst (Sload (hsi_smem_get prev) trap chunk addr vargs) in
      hsist_set_local hst pc' next
   | Icond cond args ifso ifnot _ =>
      let prev := hst.(hsi_local) in
      let vargs := list_sval_inj (List.map (hsi_sreg_get prev) args) in
      let ex := {| hsi_cond:=cond; hsi_scondargs:=vargs; hsi_elocal := prev; hsi_ifso := ifso |} in
      Some {| hsi_pc := ifnot; hsi_exits := ex::hst.(hsi_exits); hsi_local := prev |}
  | _ => None (* TODO jumptable ? *)
  end.

(** Our refinement is correct ; ie it simulates the (non refined) symbolic states *)
Lemma hsiexec_inst_correct i hst hst':
  hsiexec_inst i hst = Some hst' -> 
  forall ge sp st, hsistate_refines ge sp hst st ->
  exists st', siexec_inst i st = Some st' /\ hsistate_refines ge sp hst' st'.
Proof.
Admitted.

Lemma hsiexec_inst_none i hst ge sp st:
  hsiexec_inst i hst = None ->
  hsistate_refines ge sp hst st ->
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

Lemma hsiexec_path_correct path f hst hst':
  hsiexec_path path f hst = Some hst' -> 
  forall ge sp st, hsistate_refines ge sp hst st ->
  exists st', siexec_path path f st = Some st' /\ hsistate_refines ge sp hst' st'.
Proof.
Admitted.

Record hsstate := { hinternal:> hsistate; hfinal: sfval }.

Definition hsstate_refines (ge: RTL.genv) (sp: val) (hst: hsstate) (st:sstate): Prop :=
  hsistate_refines ge sp (hinternal hst) (internal st)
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

Lemma hsexec_final_correct ge sp hsl sl i:
  hsistate_local_refines ge sp hsl sl ->
  hsexec_final i hsl = sexec_final i sl.
Proof.
Admitted.

Definition init_hsistate_local := {| hsi_lsmem := Sinit::nil; hsi_ok_lsval := nil; hsi_sreg := PTree.empty sval |}.

Definition init_hsistate pc := {| hsi_pc := pc; hsi_exits := nil; hsi_local := init_hsistate_local |}.

Remark init_hsistate_correct ge sp pc:
  hsistate_refines ge sp (init_hsistate pc) (init_sistate pc).
Proof.
Admitted.

Definition hsexec (f: function) (pc:node): option hsstate :=
  SOME path <- (fn_path f)!pc IN
  SOME hst <- hsiexec_path path.(psize) f (init_hsistate pc) IN
  SOME i <- (fn_code f)!(hst.(hsi_pc)) IN
  Some (match hsiexec_inst i hst with
       | Some hst' => {| hinternal := hst'; hfinal := Snone |}
       | None => {| hinternal := hst; hfinal := hsexec_final i hst.(hsi_local) |}
       end).

Lemma hsexec_correct f pc hst:
  hsexec f pc = Some hst -> forall ge sp,
  exists st', sexec f pc = Some st' /\ hsstate_refines ge sp hst st'.
Proof.
  unfold hsexec. intros. explore_hyp.
  eapply hsiexec_path_correct in EQ0; [|eapply init_hsistate_correct].
  destruct EQ0 as (st & EPATH & SISREF).
  destruct (hsiexec_inst i h) eqn:HEINST.
  - eapply hsiexec_inst_correct in HEINST; eauto.
    destruct HEINST as (st' & EINST & SISREF').
    destruct SISREF as (PCEQ & EXREF & LOCREF).
    destruct SISREF' as (PCEQ' & EXREF' & LOCREF').
    eexists. constructor.
    + unfold sexec. rewrite EQ. rewrite EPATH. rewrite <- PCEQ. rewrite EQ1. reflexivity.
    + rewrite EINST. constructor; auto. constructor; [|constructor]; simpl; eauto.
  - eapply hsiexec_inst_none in HEINST; eauto. assert (SISREF' := SISREF).
    destruct SISREF' as (PCEQ & EXREF & LOCREF).
    eexists. constructor.
    + unfold sexec. rewrite EQ. rewrite EPATH. rewrite <- PCEQ. rewrite EQ1. reflexivity.
    + rewrite HEINST. erewrite hsexec_final_correct; eauto. constructor; simpl; auto.
Qed.

