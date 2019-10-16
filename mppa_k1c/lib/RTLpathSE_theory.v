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

(*
Definition assign (rs: reg -> sval) (x:reg) (sv: sval): reg -> sval
  := fun y => if Pos.eq_dec x y then sv else rs y.
*)

Record cond_istate := { the_cond: condition; cond_args: list_sval; cond_ist: local_istate; cond_ifso: node }.

(* symbolic internal state *)
Record s_istate := Sist { the_pc: node; early_exit: list cond_istate; curr: local_istate }. 

Fixpoint list_val_inj (l: list sval): list_sval :=
  match l with
  | nil => Snil
  | v::l => Scons v (list_val_inj l)
  end.

Definition sreg_set (st:local_istate) r (sv:sval) := 
  {| pre:=(fun _ _ _ => False) ; (* TODO *)
     the_sreg:=fun y => if Pos.eq_dec r y then sv else st.(the_sreg) y;
     the_smem:= st.(the_smem)|}.

Definition symb_istep (i: instruction) (st: s_istate) : option s_istate := 
  match i with
  | Inop pc' => Some (Sist pc' st.(early_exit) st.(curr))
  | Iop op args res pc' =>
      let rs := st.(curr).(the_sreg) in
      let vargs := list_val_inj (List.map rs args) in
      let sv := Sop op vargs in
      Some (Sist pc' st.(early_exit) (sreg_set st.(curr) res sv))
(*  | Iload chunk addr args dst pc' =>
      SOME a <- eval_addressing ge sp addr rs##args IN
      SOME v <- Mem.loadv chunk m a IN
      Some (ist true pc' (rs#dst <- v) m)
  | Istore chunk addr args src pc' =>
      SOME a <- eval_addressing ge sp addr rs##args IN
      SOME m' <- Mem.storev chunk m a rs#src IN
      Some (ist true pc' rs m')
  | Icond cond args ifso ifnot =>
      SOME b <- eval_condition cond rs##args m IN
      Some (ist (negb b) (if b then ifso else ifnot) rs m)
*)
  | _ => None (* TODO jumptable ? *)
  end.
