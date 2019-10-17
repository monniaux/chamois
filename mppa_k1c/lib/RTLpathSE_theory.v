(* A theory of symbolic execution on RTLpath

NB: an efficient implementation with hash-consing will be defined in ...

*)

Require Import Coqlib Maps.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL RTLpath.

Record sgenv := { 
  the_ge: RTL.genv;
  the_sp: val
}.

(* symbolic value *)
Inductive sval :=
  | Sinput (r: reg)
  | Sop (op:operation) (lsv: list_sval) (* TODO: pb des fausses dependances sur la memoire, via comparaisons de pointeurs ? *)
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

Fixpoint sval_eval (sge: sgenv) (sv: sval) (rs: regset) (m0: mem): option val :=
  match sv with
  | Sinput r => Some (rs#r)
  | Sop op l =>
     SOME args <- list_sval_eval sge l rs m0 IN
     eval_operation sge.(the_ge) sge.(the_sp) op args m0
  | Sload sm chunk addr lsv =>
     SOME args <- list_sval_eval sge lsv rs m0 IN
     SOME a <- eval_addressing sge.(the_ge) sge.(the_sp) addr args IN
     SOME m <- smem_eval sge sm rs m0 IN
     Mem.loadv chunk m a 
  end
with list_sval_eval (sge: sgenv) (lsv: list_sval) (rs: regset) (m0: mem): option (list val) :=
  match lsv with
  | Snil => Some nil
  | Scons sv lsv' => 
    SOME v <- sval_eval sge sv rs m0 IN
    SOME lv <- list_sval_eval sge lsv' rs m0 IN
    Some (v::lv)
  end
with smem_eval (sge: sgenv) (sm: smem) (rs: regset) (m0: mem): option mem :=
  match sm with
  | Sinit => Some m0
  | Sstore sm chunk addr lsv srce =>
     SOME args <- list_sval_eval sge lsv rs m0 IN
     SOME a <- eval_addressing sge.(the_ge) sge.(the_sp) addr args IN
     SOME m <- smem_eval sge sm rs m0 IN
     SOME sv <- sval_eval sge srce rs m0 IN
     Mem.storev chunk m a sv
  end.

Record local_istate := { pre: sgenv -> regset -> mem -> Prop; the_sreg: reg -> sval; the_smem: smem }.

Record cond_istate := { the_cond: condition; cond_args: list_sval; cond_ist: local_istate; cond_ifso: node }.

(* symbolic internal state *)
Record s_istate := { the_pc: node; early_exit: list cond_istate; curr: local_istate + cond_istate }. 

Definition get_curr (st:s_istate): local_istate :=
  match st.(curr) with
  | inl x => x
  | inr x => x.(cond_ist)
  end.

Definition sist (st: s_istate) (pc: node) (nxt: local_istate + cond_istate) :=
   match st.(curr) with
   | inl _ => {| the_pc := pc; early_exit := st.(early_exit); curr:= nxt |}
   | inr cnd => {| the_pc := pc; early_exit := cnd::st.(early_exit); curr:=nxt |}
   end.

Definition sreg_set (st:local_istate) r (sv:sval) := 
  {| pre:=(fun _ _ _ => True ) ; (* TODO *)
     the_sreg:=fun y => if Pos.eq_dec r y then sv else st.(the_sreg) y;
     the_smem:= st.(the_smem)|}.

Definition smem_set (st:local_istate) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) := 
  {| pre:=(fun _ _ _ => True ) ; (* TODO *)
     the_sreg:= st.(the_sreg);
     the_smem:= Sstore st.(the_smem) chunk addr lsv srce |}.

(* one internal step of symbolic execution *)
Definition symb_istep (i: instruction) (st: s_istate) : option s_istate := 
  match i with
  | Inop pc' => Some (sist st pc' (inl (get_curr st)))
  | Iop op args dst pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := sreg_set prev dst (Sop op vargs) in
      Some (sist st pc' (inl next))
  | Iload chunk addr args dst pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := sreg_set prev dst (Sload prev.(the_smem) chunk addr vargs) in
      Some (sist st pc' (inl next))
  | Istore chunk addr args src pc' =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := smem_set prev chunk addr vargs (prev.(the_sreg) src) in
      Some (sist st pc' (inl next))
   | Icond cond args ifso ifnot =>
      let prev := get_curr st in
      let vargs := list_val_inj (List.map prev.(the_sreg) args) in
      let next := {| the_cond:=cond; cond_args:=vargs; cond_ist := prev; cond_ifso := ifso |} in
      Some (sist st ifnot (inr next)) 
  | _ => None (* TODO jumptable ? *)
  end.
