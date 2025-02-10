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


Local Open Scope positive.

Record xp_state: Set := { (** type of states *)
  xp_ns: RTL.node; (** next allocatable node *)
  xp_rs: reg;     (** next allocatable registers *)
}.

Record K A := { (** type of computations *)
  krun :> xp_state -> A * xp_state;
  kmono_ns: forall x, xp_ns x <= xp_ns (snd (krun x));
  kmono_rs: forall x, xp_rs x <= xp_rs (snd (krun x))
}.

Program Definition ret {A} (a:A) : K A := 
 {| krun := fun s => (a, s) |}.
Next Obligation.
  lia.
Qed.
Next Obligation.
  lia.
Qed.
Extraction Inline ret.

Local Hint Resolve kmono_ns kmono_rs: core.

Program Definition bind {A B} (k1: K A) (k2: A -> K B): K B := 
 {| krun := fun s0 => let r1 := k1 s0 in k2 (fst r1) (snd r1) |}.
Next Obligation.
  eapply Pos.le_trans. 2: eauto.
  eapply Pos.le_trans. 2: eauto.
  lia.
Qed.
Next Obligation.
  eapply Pos.le_trans. 2: eauto.
  eapply Pos.le_trans. 2: eauto.
  lia.
Qed.
Extraction Inline bind.

Declare Scope xp_monad_scope.

Notation "'XPBIND' X <- A ';;' B" := (bind A (fun X => B))
         (at level 55, X name, A at level 53, right associativity)
         : xp_monad_scope.

Notation "A ';;' B" := (bind A (fun _ => B))
         (at level 55, right associativity)
         : xp_monad_scope.


(** returns a fresh pc *)
Program Definition fresh_pc: K RTL.node :=
 {| krun := fun s => let ns := xp_ns s in (ns, {| xp_ns := Pos.succ ns; xp_rs := xp_rs s |}) |}.
Next Obligation.
  lia.
Qed.
Next Obligation.
  lia.
Qed.
Extraction Inline fresh_pc.

(** returns a fresh register *)
Program Definition fresh_reg: K RTL.node := 
 {| krun := fun s => let rs := xp_rs s in (rs, {| xp_ns := xp_ns s; xp_rs := Pos.succ rs |}) |}.
Next Obligation.
  lia.
Qed.
Next Obligation.
  lia.
Qed.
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
Definition code_ns (c: code): BPSet.t :=
  PTree_keys_smono c 0.

Definition function_ns (f: function) : BPSet.t :=
  code_ns f.(fn_code).

Definition inl_rs {B} (sum: reg + B): smono :=
 match sum with
 | inl r =>  add (single r)
 | _ => id
 end.

Fixpoint ba_rs (arg: builtin_arg reg): smono :=
  match arg with
  | BA r => add (single r)
  | BA_splitlong hi lo => ba_rs hi +; ba_rs lo
  | BA_addptr ba1 ba2 => ba_rs ba1 +; ba_rs ba2
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction ba_rs.
*)

Fixpoint bargs_rs (args: list (builtin_arg reg)): smono :=
  match args with
  | a::l => ba_rs a +; bargs_rs l
  | nil => id
  end.

(* (* Test it: tail-recursive ! *)
Extraction bargs_rs.
*)

Fixpoint br_rs (res: builtin_res reg): smono :=
  match res with
  | BR r => add (single r)
  | BR_splitlong hi lo => br_rs hi +; br_rs lo
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction br_rs.
*)

Definition final_rs (fi: final): smono :=
  match fi with
  | Breturn (Some r) => add (single r)
  | Bcall _ fn args dst _ =>
     inl_rs fn +; list_smono args +; add (single dst)
  | Btailcall _ fn args => inl_rs fn +; list_smono args
  | Bbuiltin _ args dst _ => bargs_rs args +; br_rs dst
  | _ => id
  end.

Fixpoint iblock_rs (ib: iblock): smono :=
  match ib with
  | BF fi _ => final_rs fi +; id (* eta-expansion, necessary for tail-call extraction ! *)
  | Bnop _ => id
  | Bop _ args aux _ | Bload _ _ _ args aux _ | Bstore _ _ args aux _ => list_smono args +; add (single aux)
  | Bmemcpy _ _ args _ => bargs_rs (List.map from_sbarg args) +; id (* necessary for tail-call extraction ! *)
  | Bseq ib1 ib2 => iblock_rs ib1 +; iblock_rs ib2
  | Bcond _ args ifso ifnot _ => list_smono args +; iblock_rs ifso +; iblock_rs ifnot
  end.

(* (* Test it: tail-calls as expected ! *)
Extraction iblock_rs.
*)

Definition code_rs (c: code): smono :=
 PTree_map_smono (fun ib => iblock_rs (entry ib)) c.

(** registers of the function *)
Definition function_rs (f: function) : BPSet.t :=
  (code_rs f.(fn_code) +; list_smono f.(fn_params)) 0.

Local Close Scope bnd.

(** * Implementation of the expanser 
*)


Fixpoint apply_exp (exp: positive -> iblock_info) (fuel: nat) (i pc: RTL.node) (c:code): code :=
 match fuel with
 | O => c
 | S n => apply_exp exp n (Pos.succ i) (Pos.succ pc) (PTree.set pc (exp i) c)
 end.

Definition nat_sub (p1 p2: positive): nat := Z.to_nat ((Z.pos p1) - (Z.pos p2))%Z.

Definition add_nat (p: positive) (n: nat): positive :=
  match n with
  | O => p
  | _ => p + Pos.of_nat n
  end.

Lemma add_nat_succ n p: add_nat p (S n) = add_nat (Pos.succ p) n.
Proof.
 simpl. autodestruct.
 - simpl. lia.
 - unfold add_nat. lia.
Qed.

Record apply_exp_spec (exp: positive -> iblock_info) (i pc: RTL.node) (cin cout: code): Prop := {
  apply_exp_gs_in: forall j, j <= pc - i -> cout!j = cin!j;
  apply_exp_gs_exp: forall j, pc - i < j < pc -> cout!j = Some (exp (j - (pc - i)));
  apply_exp_gs_out: forall j, pc <= j -> cout!j = None
}.

Lemma apply_exp_correct (exp: positive -> iblock_info) (n: nat): forall i pc c0 c
  (Hipc: i < pc)
  (Hc: apply_exp_spec exp i pc c0 c),
  apply_exp_spec exp (add_nat i n) (add_nat pc n) c0 (apply_exp exp n i pc c).
Proof.
  induction n; auto.
  intros. rewrite !add_nat_succ; simpl. eapply IHn; try lia. clear IHn.
  destruct Hc as [In Exp Out]. split.
  - intros; rewrite PTree.gso by lia.
    apply In. lia.
  - intros. case (Pos.eq_dec pc j).
    + intros ->. rewrite PTree.gss.
      do 2 f_equal. lia.
    + intros; rewrite PTree.gso by lia.
      rewrite Exp by lia.
      do 2 f_equal. lia.
  - intros; rewrite PTree.gso by lia.
    apply Out. lia.
Qed.

(** The expanser is itself built in a bigger state transformer of type "code -> K code" *)

Local Open Scope xp_monad_scope.

Definition cxp_state:= (code * xp_state)%type. (* state of the expanser *)

Definition init_cxp_state (f: function) : cxp_state :=
  (PTree.Empty ,{| xp_ns := nxt (function_ns f); xp_rs := nxt (function_rs f) |}).

Program Definition get {A} (f: xp_state -> A): K A := {| krun := fun s => (f s, s) |}.
Next Obligation.
  lia.
Qed.
Next Obligation.
  lia.
Qed.

Extraction Inline get.

Definition set_exp (pc: RTL.node) (exp: positive -> iblock_info) (c: code): K code :=
  XPBIND ns <- get xp_ns ;;
  ret (apply_exp exp (nat_sub ns pc) xH pc c).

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

