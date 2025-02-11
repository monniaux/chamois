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

(* Technical lemma to fix an issue with [exploit kmono_ns]
   use [eapply inject_kmono_ns] instead of [exploit kmono_ns].
*)
Lemma inject_kmono_ns (P: Prop) A (k: K A) s r:
 k s = r ->
 (forall (MON_ns: xp_ns s <= xp_ns (snd r)), P) -> P.
Proof.
  intros RUN H; generalize (kmono_ns _ k s). rewrite RUN. auto.
Qed.

Lemma inject_kmono_rs (P: Prop) A (k: K A) s r:
 k s = r ->
 (forall (MON_ns: xp_rs s <= xp_rs (snd r)), P) -> P.
Proof.
  intros RUN H; generalize (kmono_rs _ k s). rewrite RUN. auto.
Qed.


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

Lemma code_ns_ntx pc c
  (Hnxtpc : nxt (code_ns c) <= pc):
   c ! pc = None.
Proof.
  unfold code_ns in *.
  generalize (nxt_ok (PTree_keys_smono c 0) pc).
  rewrite PTree_keys_smono0_get_equiv.
  destruct (c ! pc); auto.
  intros X; lapply X; try discriminate.
  lia.
Qed.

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

(** Auxiliary arithmetic on positive *)

Definition nat_sub (p1 p2: positive):nat := Z.to_nat (Z.pos p1 - Z.pos p2).

Definition add_nat (p: positive) (n: nat): positive := Z.to_pos (Z.pos p + Z.of_nat n).

Local Ltac xp_lia := unfold add_nat, nat_sub in *; lia.

Lemma stutter_succ p1 p2: (Pos.succ (Pos.succ p1)) - (Pos.succ p2) = Pos.succ p1 - p2.
Proof.
 xp_lia.
Qed.

Lemma add_nat_succ n p: add_nat p (S n) = add_nat (Pos.succ p) n.
Proof.
 xp_lia.
Qed.

Lemma add_nat_sub_id p1 p2: p2 <= p1 -> add_nat p2 (nat_sub p1 p2) = p1.
Proof.
  xp_lia.
Qed.

(** * Implementation of the expanser 
*)

Definition unchanged_on (P: positive -> Prop) (cin cout: code): Prop := 
  forall i, P i -> cout!i = cin!i.

Definition exp_spec (exp: positive -> iblock_info) (ns ns': positive) (c: code): Prop :=
  forall i, ns <= i < ns' -> c!i = Some (exp (Pos.succ i - ns)).

Record apply_exp_spec (exp: positive -> iblock_info) (ns ns': positive) (cin cout: code): Prop := {
  apply_exp_assigns: unchanged_on (fun i => ~(ns <= i < ns')) cin cout;
  apply_exp_effect: exp_spec exp ns ns' cout
}.

Fixpoint apply_exp (exp: positive -> iblock_info) (fuel: nat) (i pc: RTL.node) (c:code): code :=
 match fuel with
 | O => c
 | S n => apply_exp exp n (Pos.succ i) (Pos.succ pc) (PTree.set pc (exp i) c)
 end.

Lemma apply_exp_correct (exp: positive -> iblock_info) (n: nat): forall i pc c0 c
  (Hipc: i < pc)
  (Hc: apply_exp_spec exp (Pos.succ pc - i) pc c0 c),
  apply_exp_spec exp (Pos.succ pc - i) (add_nat pc n) c0 (apply_exp exp n i pc c).
Proof.
  induction n; auto.
  intros; simpl. rewrite add_nat_succ, <- stutter_succ. eapply IHn; try lia. clear IHn.
    destruct Hc as [In Exp]. split; try intros i0 ?.
    - rewrite PTree.gso by lia. apply In. lia.
    - case (Pos.eq_dec pc i0).
      + intros ->. rewrite PTree.gss.
        do 2 f_equal. lia.
      + intros; rewrite PTree.gso by lia.
        rewrite Exp by lia.
        do 2 f_equal. lia.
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

Lemma set_exp_correct pc exp c s c' s' ns
  (RUN: set_exp pc exp c s = (c', s'))
  (Hpc: 1 < pc)
  (Hns: ns = xp_ns s)
  (Hnxt: pc <= ns):
  apply_exp_spec exp pc ns c c' /\ s=s'.
Proof.
  revert RUN; unfold set_exp.
  intros X; inv X. split; auto.
  exploit (apply_exp_correct exp (nat_sub (xp_ns s') pc) 1 pc c c); eauto.
  + split; intros i ?; auto. lia.
  + rewrite add_nat_sub_id by lia.
    replace (Pos.succ pc - 1) with pc by lia.
    auto.
Qed.
Opaque set_exp.

Module BTL_Expanser (XP: BTL_Expansion).

Definition apply_expanse pc (ib: iblock_info) (c: code): K code :=
  XPBIND ns <- get xp_ns;;
  XPBIND r <- XP.expanse pc ib;;
  let (ib', exp) := r in
  set_exp ns exp (PTree.set pc ib' c).

Lemma apply_expanse_correct pc ib c s c' s'
  (RUN: apply_expanse pc ib c s = (c', s'))
  (Hpc: pc < xp_ns s):
  exists ib' exp,
     XP.expanse pc ib s = ((ib', exp), s')
  /\ unchanged_on (fun i => i<>pc /\ ~(xp_ns s <= i < xp_ns s')) c c'
  /\ c'!pc = Some ib'
  /\ exp_spec exp (xp_ns s) (xp_ns s') c'.
Proof.
  revert RUN; cbn; destruct (XP.expanse _ _ _) as ((ib'&exp)&sf) eqn:Hexpanse; cbn.
  eapply inject_kmono_ns; eauto. cbn. intros MONO. 
  intros SET; exploit set_exp_correct; eauto; try lia.
  intros ([In Exp] & ?). subst. do 2 eexists; repeat (split; auto); unfold unchanged_on in *.
  - intros i (? & ?). rewrite In by lia.
    rewrite PTree.gso by lia. auto.
  - rewrite In by lia.
    apply PTree.gss.
Qed.
Opaque apply_expanse.

Inductive has_expansed pc ib c : Prop :=
 Build_has_expansed
  (hsi: xp_state)
  (hsf: xp_state)
  (hbnd_si: pc < xp_ns hsi)
  (hib: iblock_info)
  (hexp: positive -> iblock_info)
  (hrun: XP.expanse pc ib hsi = ((hib, hexp), hsf))
  (hpc: c!pc = Some hib)
  (hexp_spec: exp_spec hexp (xp_ns hsi) (xp_ns hsf) c).

Definition is_included (c c': code): Prop :=
  forall pc ib, c!pc = Some ib -> c'!pc = Some ib.

Lemma is_included_exp_spec c c' exp n n':
  is_included c c' ->
  exp_spec exp n n' c ->
  exp_spec exp n n' c'.
Proof.
  unfold exp_spec, is_included.
  intros; eauto.
Qed.

Lemma exp_decide (pc pc0 n n': positive): { pc=pc0 \/ n <= pc0 < n' } + { pc <> pc0 /\ ~(n <= pc0 < n') }.
Proof.
  destruct (Pos.eq_dec pc pc0); auto.
  destruct (n <=? pc0) eqn: C1.
  + eapply Pos.leb_le in C1.
    destruct (pc0 <? n') eqn: C2.
    - eapply Pos.ltb_lt in C2; auto.
    - eapply Pos.ltb_ge in C2.
      intuition lia.
  + eapply Pos.leb_gt in C1.
    intuition lia.
Qed.

Definition match_code_folding (l: list (positive * iblock_info)) c : Prop :=
  forall pc ib, List.In (pc, ib) l -> has_expansed pc ib c.

Lemma fold_left_exp_correct l: forall c s c' s'
  (RUN: List.fold_left (fun (cs:cxp_state) p => let (c0, s0) := cs in apply_expanse (fst p) (snd p) c0 s0) l (c, s) = (c', s'))
  (Hls: forall pc ib, List.In (pc, ib) l -> pc < xp_ns s /\ c!pc = None)
  (Hc: nxt (code_ns c) < xp_ns s)
  (NOREP: list_norepet (map fst l)),
     match_code_folding l c'
  /\ is_included c c'.
Proof.
  induction l as [|(pc&ib) l]; simpl; intros until s'.
  - intros; inv RUN. split; intros pc ib; simpl; tauto.
  - destruct (apply_expanse pc ib c s) as (c0&s0) eqn:EXP. intros.
    eapply inject_kmono_ns; eauto. cbn. intros MONO.
    exploit (Hls pc ib); eauto.
    intros (Hpc1 & Hpc2).
    exploit apply_expanse_correct; eauto.
    intros (ib' & exp & Hexpanse & UNCH & Hpc & EXPc0).
    inv NOREP.
    exploit IHl; eauto.
    { (* proving Hls hypothesis *)
      intros pc0 ib0 In. exploit Hls; eauto.
      intros (? & ?); split; try lia.
      case (Pos.eq_dec pc pc0).
      + intros ->. eapply in_map with (f:=fst) in In.
        cbn; tauto.
      + intros; rewrite (UNCH pc0); auto. lia.
    }
    { (* proving Hc hypothesis *)
       admit. 
       (* idée: on doit pouvoir prouver que
          par Hc&MONO, pour tout pc >= xp_ns s0, c!pc = None
          puis par UNCH, c0!pc = None...
        *) 
    }
    intros (MATCH&INCL).
    split; intros pc0 ib0; simpl.
    + destruct 1 as [EQ|In].
      * inv EQ. econstructor; eauto.
        eapply is_included_exp_spec; eauto.
      * destruct (MATCH pc0 ib0); eauto.
    + unfold exp_spec, is_included, unchanged_on in *.
      case (exp_decide pc pc0 (xp_ns s) (xp_ns s0)); eauto.
      * intros BND Hpc0; generalize Hpc0; rewrite code_ns_ntx; try congruence.
        destruct BND; try lia.
        subst. exploit Hls; eauto.
        intros (_ & ?); try congruence.
      * intros. eapply INCL. rewrite UNCH; auto. lia.
Admitted.

Definition transf_code (f: function) : code :=
  fst (PTree.fold (fun (cs:cxp_state) pc ib => let (c,s) := cs in apply_expanse pc ib c s) (fn_code f) (init_cxp_state f)).

Definition transf_function (f: function): function :=
 mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) 
            (transf_code f) (fn_entrypoint f) 
            (fn_gm f) (fn_info f).

Definition match_function (f f': function) : Prop := 
  forall pc ib, (fn_code f)!pc = Some ib -> has_expansed pc ib (fn_code f').

Lemma transf_function_match (f: function):
  match_function f (transf_function f).
Proof.
  unfold transf_function, transf_code; rewrite PTree.fold_spec.
  intros pc ib H; simpl.
  set (l:=(fold_left _ _ _)).
  destruct l as (c & s) eqn: Hl; simpl.
  exploit fold_left_exp_correct; eauto.
  + simpl.
    intros pc0 ib0 In; unfold function_ns, code_ns.
    eapply in_map with (f:=fst), PTree_keys0_In_elements in In.
    eauto.
  + simpl.
    admit. (* se déduit de H *)
  + apply PTree.elements_keys_norepet.
  + intros (X & ?).
    unfold match_code_folding in X.
    exploit PTree.elements_correct; eauto.
Admitted.

Definition transf_fundef (f: fundef) : fundef :=
  transf_fundef transf_function f.

Definition transf_program (p: program) : program :=
  transform_program transf_fundef p.

End BTL_Expanser.

