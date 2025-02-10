(** A monad for expansion of BTL blocks with (sub)CFG of basic instructions.

WORK IN PROGRESS !!!

*)

Require Import Coqlib Maps.
Require Import AST Values Events Globalenvs Smallstep.
Require Import Registers BTL Op OptionMonad.
Require Import Program BPSet.

(** * [BTL_Expansion] (see below) is based on the following state monad 

TODO: encapsulate in [res] monad to allow expansions to fail !

*)

Record xp_state: Set := { (** type of states *)
  xp_ns: RTL.node;
  xp_rs: reg
}.

Definition K A := xp_state -> A * xp_state. (** type of computations *)

Definition ret {A} (a:A) : K A :=
  fun s => (a, s).
Extraction Inline ret.

Definition bind {A B} (k1: K A) (k2: A -> K B): K B := 
  fun s0 => let (a, s1) := k1 s0 in k2 a s1.
Extraction Inline bind.

Declare Scope xp_monad_scope.

Notation "'XPBIND' X <- A ';;' B" := (bind A (fun X => B))
         (at level 55, X name, A at level 53, right associativity)
         : xp_monad_scope.

Notation "A ';;' B" := (bind A (fun _ => B))
         (at level 55, right associativity)
         : xp_monad_scope.

(** returns a fresh pc *)
Definition fresh_pc: K RTL.node := 
 fun s => let ns := xp_ns s in (ns, {| xp_ns := Pos.succ ns; xp_rs := xp_rs s |}).
Extraction Inline fresh_pc.

(** returns a fresh register *)
Definition fresh_reg: K reg := 
 fun s => let rs := xp_rs s in (rs, {| xp_ns := xp_ns s; xp_rs := Pos.succ rs|}).
Extraction Inline fresh_reg.


Module Type BTL_Expansion.

(* [expanse pc ib] expanses block [ib] at node [pc] into a computation that 
   will return [(ib', exp)] after having generated [n] fresh pcs with [fresh_pc]
   for some natural [n] (with fresh registers if needed).
   Then, [ib] at [pc] is translated into [ib'] (at [pc]),
   where [ib'] may branch to the [n] blocks [exp i] for [1 <= i <= n] at the fresh pcs, 
   by order of generation.
*)

Parameter expanse: RTL.node -> iblock_info -> K (iblock_info * (positive -> iblock_info)).

(* We expect to have only "local" properties to prove on expanse. But they remain to be found !
*)

End BTL_Expansion.


(** * Computing BPSet of nodes and registers *)
Local Open Scope bnd.

(** nodes of the function *)
Definition function_ns (f: function) : BPSet.t :=
 PTree_keys_mono f.(fn_code) 0.

Definition inl_rs {B} (sum: reg + B): mono :=
 match sum with
 | inl r =>  add (single r)
 | _ => id
 end.

Fixpoint ba_rs (arg: builtin_arg reg): mono :=
  match arg with
  | BA r => add (single r)
  | BA_splitlong hi lo => ba_rs hi +; ba_rs lo
  | BA_addptr ba1 ba2 => ba_rs ba1 +; ba_rs ba2
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction ba_rs.
*)

Fixpoint bargs_rs (args: list (builtin_arg reg)): mono :=
  match args with
  | a::l => ba_rs a +; bargs_rs l
  | nil => id
  end.

(* (* Test it: tail-recursive ! *)
Extraction bargs_rs.
*)

Fixpoint br_rs (res: builtin_res reg): mono :=
  match res with
  | BR r => add (single r)
  | BR_splitlong hi lo => br_rs hi +; br_rs lo
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction br_rs.
*)

Definition final_rs (fi: final): mono :=
  match fi with
  | Breturn (Some r) => add (single r)
  | Bcall _ fn args dst _ =>
     inl_rs fn +; list_mono args +; add (single dst)
  | Btailcall _ fn args => inl_rs fn +; list_mono args
  | Bbuiltin _ args dst _ => bargs_rs args +; br_rs dst
  | _ => id
  end.

Fixpoint iblock_rs (ib: iblock): mono :=
  match ib with
  | BF fi _ => final_rs fi +; id (* eta-expansion, necessary for tail-call extraction ! *)
  | Bnop _ => id
  | Bop _ args aux _ | Bload _ _ _ args aux _ | Bstore _ _ args aux _ => list_mono args +; add (single aux)
  | Bmemcpy _ _ args _ => bargs_rs (List.map from_sbarg args) +; id (* necessary for tail-call extraction ! *)
  | Bseq ib1 ib2 => iblock_rs ib1 +; iblock_rs ib2
  | Bcond _ args ifso ifnot _ => list_mono args +; iblock_rs ifso +; iblock_rs ifnot
  end.

(* (* Test it: tail-calls as expected ! *)
Extraction iblock_rs.
*)

Definition code_rs (c: code): mono :=
 PTree_map_mono (fun ib => iblock_rs (entry ib)) c.

(** registers of the function *)
Definition function_rs (f: function) : BPSet.t :=
  (list_mono f.(fn_params) +; code_rs f.(fn_code)) 0.


(** * Implementation of the expanser 

The expanser is itself built in a bigger state transformer of type "code -> K code"
*)

Definition cxp_state:= (code * xp_state)%type. (* state of the expanser *)

Definition init_cxp_state (f: function) : cxp_state :=
  (PTree.Empty ,{| xp_ns := nxt (function_ns f); xp_rs := nxt (function_rs f) |}).

Definition get {A} (f: xp_state -> A): K A := 
 fun s => (f s, s).
Extraction Inline get.

Fixpoint apply_exp (n: nat) (i pc: RTL.node) (exp: positive -> iblock_info) (c:code): code :=
 match n with
 | O => c
 | S n => apply_exp n (Pos.succ i) (Pos.succ pc) exp (PTree.set pc (exp i) c)
 end.

Local Open Scope xp_monad_scope.

Definition set_exp (pc: RTL.node) (exp: positive -> iblock_info) (c: code): K code :=
  XPBIND ns <- get xp_ns ;;
  ret (apply_exp (Pos.to_nat (ns - pc)) xH pc exp c).

Module BTL_Expanser (XP: BTL_Expansion).

Definition apply_expanse pc (ib: iblock_info) (c: code): K code :=
  XPBIND ns <- get xp_ns;;
  XPBIND r <- XP.expanse pc ib;;
  let (ib', exp) := r in
  set_exp ns exp (PTree.set pc ib' c).

Definition transf_code (f: function) : code :=
  fst (PTree.fold (fun (cs:cxp_state) pc ib => let (c,s) := cs in apply_expanse pc ib c s) (fn_code f) (init_cxp_state f)).

Definition transf_function (f: function): function :=
 mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) 
            (transf_code f) (fn_entrypoint f) 
            (fn_gm f) (fn_info f).

Definition transf_fundef (f: fundef) : fundef :=
  transf_fundef transf_function f.

Definition transf_program (p: program) : program :=
  transform_program transf_fundef p.

End BTL_Expanser.

