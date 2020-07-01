(** Implementation and refinement of the symbolic execution
 *)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.
Require Import Errors Duplicate.
Require Import RTLpathSE_theory.

Local Open Scope error_monad_scope.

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
Definition si_local_refines ge sp (st: sistate_local) (hst: hsistate_local) :=
     (forall rs0 m0, sok_local ge sp st rs0 m0 <-> hsok_local ge sp hst rs0 m0)
  /\ (forall rs0 m0, hsok_local ge sp hst rs0 m0 -> hsi_smem_eval ge sp hst rs0 m0 = seval_smem ge sp st.(si_smem) rs0 m0)
  /\ (forall rs0 m0 r, hsok_local ge sp hst rs0 m0 -> hsi_sreg_eval ge sp hst r rs0 m0 = seval_sval ge sp (si_sreg st r) rs0 m0).

(* Syntax and semantics of symbolic exit states *)
(* TODO: add hash-consing *)
Record hsistate_exit := mk_hsistate_exit
  { hsi_cond: condition; hsi_scondargs: list_sval; hsi_elocal: hsistate_local; hsi_ifso: node }.

Definition si_exit_refines (ge: RTL.genv) (sp: val) (ext: sistate_exit) (hext: hsistate_exit) : Prop := True. (* TODO *)

(** * Syntax and Semantics of symbolic internal state *)
Record hsistate := { hsi_pc: node; hsi_exits: list hsistate_exit; hsi_local: hsistate_local }. 

Definition sistate_refines (ge: RTL.genv) (sp: val) (st:sistate) (hst: hsistate) : Prop := True. (* TODO *)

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
  forall ge sp st, sistate_refines ge sp st hst ->
  exists st', siexec_inst i st = Some st' /\ sistate_refines ge sp st' hst'.
Proof.
Admitted.

