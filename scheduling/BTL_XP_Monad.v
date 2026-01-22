(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Alexandre Bérard   Framatome, UGA, VERIMAG        *)
(*           Sylvain Boulmé     UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** A monad for expansion of BTL blocks with (sub)CFG of basic instructions.

This file only specifies and proves the syntactic structure of the CFG produced by such expansions.
Indeed, several simulation schemes may be defined for such a syntactic transformation

However, in practice (e.g. for inter-procedural transformations a la Basile Pesin), the syntactic 
transformation may actually need to be generalized for enabling the expansion to tune stackframe sizes, 
have a special treatment of block entries, etc.

NB: We leave this for future works! We may remain backward compatible through appropriate functors.


*)

Require Import Coqlib Maps.
Require Import AST Values Events Globalenvs Smallstep.
Require Import Registers BTL Op OptionMonad Errors.
Require Import Program BPSet Linking.


(** * [BTL_Expansion] (see below) is based on the following state monad *)


Local Open Scope positive.

Record xp_state: Set := xps { (** type of states in the expansion *)
  xpn: RTL.node; (** next allocatable node *)
  xpr: reg;      (** next allocatable register *)
}.

Record K A := { (** type of computations *)
  krun :> xp_state -> res (A * xp_state);
  kmono_n: forall x x', krun x = OK x' -> xpn x <= xpn (snd x');
  kmono_r: forall x x', krun x = OK x' -> xpr x <= xpr (snd x')
}.

(* Technical lemma to fix the weird behavior with [exploit kmono_n].
   Use [eapply inject_kmono_n] instead of [exploit kmono_n].
*)
Lemma inject_kmono_n (P: Prop) A (k: K A) s r:
 k s = OK r ->
 (forall (MON: xpn s <= xpn (snd r)), P) -> P.
Proof.
  intros RUN H; generalize (kmono_n _ k s). rewrite RUN. auto.
Qed.

(* Idem for [kmono_r] *)
Lemma inject_kmono_r (P: Prop) A (k: K A) s r:
 k s = OK r ->
 (forall (MON: xpr s <= xpr (snd r)), P) -> P.
Proof.
  intros RUN H; generalize (kmono_r _ k s). rewrite RUN. auto.
Qed.

Local Hint Resolve kmono_n kmono_r: core.

Program Definition ret {A} (a:A) : K A := 
 {| krun := fun s => OK (a, s) |}.
Next Obligation.
  simpl. lia.
Qed.
Next Obligation.
  simpl. lia.
Qed.
Extraction Inline ret.

Program Definition ret_err {A} (m: errmsg) : K A :=
 {| krun := fun s => Error m |}.
Extraction Inline ret_err.

Program Definition bind {A B} (k1: K A) (k2: A -> K B): K B := 
  {| krun := fun s0 => do (r1, r2) <- k1 s0; k2 r1 r2 |}.
Next Obligation.
  monadInv H.
  destruct (k1 x) eqn:K1; try congruence. inversion EQ.
  assert (x2 = snd p) by (rewrite H0; auto).
  eapply Pos.le_trans. 2: eauto.
  eapply Pos.le_trans. 2: rewrite H; eauto.
  reflexivity.
Qed.
Next Obligation.
  monadInv H.
  destruct (k1 x) eqn:K1; try congruence. inversion EQ.
  assert (x2 = snd p) by (rewrite H0; auto).
  eapply Pos.le_trans. 2: eauto.
  eapply Pos.le_trans. 2: rewrite H; eauto.
  reflexivity.
Qed.
Extraction Inline bind.

Declare Scope xp_monad_scope.

Notation "'XPBIND' X <- A ';;' B" := (bind A (fun X => B))
         (at level 55, X name, A at level 53, right associativity)
         : xp_monad_scope.

Notation "'XPBIND' '(' X ',' Y ')' <- A ';;' B" := (bind A (fun Z => let (X, Y) := Z in B))
         (at level 55, X name, Y name, A at level 53, right associativity)
         : xp_monad_scope.

Notation "A ';;' B" := (bind A (fun _ => B))
         (at level 55, right associativity)
         : xp_monad_scope.

(** returns a fresh pc *)
Program Definition fresh_pc: K RTL.node :=
 {| krun := fun s => let ns := xpn s in OK (ns, {| xpn := Pos.succ ns; xpr := xpr s |}) |}.
Next Obligation.
  simpl. lia.
Qed.
Next Obligation.
  simpl. lia.
Qed.
Extraction Inline fresh_pc.

(** returns a fresh register *)
Program Definition fresh_reg: K RTL.node := 
 {| krun := fun s => let rs := xpr s in OK (rs, {| xpn := xpn s; xpr := Pos.succ rs |}) |}.
Next Obligation.
  simpl. lia.
Qed.
Next Obligation.
  simpl. lia.
Qed.
Extraction Inline fresh_reg.


(** * [BTL_Expansion] interface for the [BTL_Expanser] 

Below is the minimal interface for the syntactic generation of the whole program and its associated proof.

Several extensions of this interface for more-or-less complicated simulation scheme could be provided.
See example in file [BTL_XP_Monadproof].

*)


Module Type BTL_Expansion.

(** [expanse pc ib] expanses block [ib] at node [pc] thanks to a computation that 
   will return a sub-cfg [xp] after having generated [n] fresh pcs with [fresh_pc]
   for some natural [n] (with fresh registers if needed).
   Then, [ib] at [pc] is translated into [xp 1] (at [pc]),
   where [xp 1] may branch to any of the [n] blocks 
      [xp (i+1)] for [1 <= i < n] at the fresh pcs by order of generation.

   Predicate [xp_spec] below formalizes this idea.
*)

Parameter expanse: RTL.node -> iblock_info -> K (positive -> iblock_info).

(** No extra property required for [transf_program_match] lemma ! *)

End BTL_Expansion.

(** * Syntactic specification of [xp] returned by the expanser

Notations:
- [pc] is the node name of the source block under expansion
- [n] is the node name obtained by the first [fresh_pc]
- [n'] is the successor of the node name after the last [fresh_pc]
- [c] is the generated whole CFG
*)

Definition xp_aux_spec (xp: positive -> iblock_info) (n n': positive) (c: code): Prop :=
  forall i, n <= i < n' -> c!i = Some (xp (i+2 - n)).

Record xp_spec (xp: positive -> iblock_info) pc (n n': positive) (c: code): Prop := {
  xp_first: c!pc = Some (xp 1);
  xp_aux: xp_aux_spec xp n n' c
}.

(* we can decide whether we are in the sub-CFG [xp] of not *)
Lemma xp_decide (pc pc0 n n': positive): { pc=pc0 \/ n <= pc0 < n' } + { pc <> pc0 /\ ~(n <= pc0 < n') }.
Proof.
  destruct (Pos.eq_dec pc pc0); auto.
  case (ple n pc0); intros Hn.
  + case (ple n' pc0); auto.
    intuition lia.
  + intuition lia.
Qed.


(** * Computing BPSet of nodes and registers, through definitions in [BPSet.transfo]

NB: a demo on "how to reason about these transformers" is given at the beginning of file [BTL_XP_Monadproof].

*)
Local Open Scope bnd.

(** nodes of the function *)
Definition code_bns (c: code): transfo :=
  PTree_keys_bps c.

(* TODO: generalize the two following lemma in BPSet ? *)
Lemma code_bns_nxt pc c:
  [code_bns c] <= pc <-> forall i, pc <= i -> c ! i = None.
Proof.
  unfold code_bns in *. rewrite nxt_caract; split.
  - intros H i Hi. destruct (c ! i) eqn: X; auto.
    lapply (H i). lia.
    rewrite PTree_keys_bps_get_equiv.
    congruence.
  - intros H i. rewrite PTree_keys_bps_get_equiv.
    intros X. case (ple pc i); auto.
    intros; lapply (H i); auto.
    congruence.
Qed.

Lemma code_bns_nxt_pc pc c
  (H : [code_bns c] <= pc): c ! pc = None.
Proof.
  rewrite code_bns_nxt in H. apply H; lia.
Qed.

Definition fn_bns (f: function) : transfo :=
  code_bns f.(fn_code).

Definition inl_brs {B} (sum: reg + B): transfo :=
 match sum with
 | inl r =>  add (single r)
 | _ => id
 end.

Fixpoint ba_brs (arg: builtin_arg reg): transfo :=
  match arg with
  | BA r => add (single r)
  | BA_splitlong hi lo => ba_brs hi +; ba_brs lo
  | BA_addptr ba1 ba2 => ba_brs ba1 +; ba_brs ba2
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction ba_brs.
*)

Fixpoint bargs_brs (args: list (builtin_arg reg)): transfo :=
  match args with
  | a::l => ba_brs a +; bargs_brs l
  | nil => id
  end.

(* (* Test it: tail-recursive ! *)
Extraction bargs_brs.
*)

Fixpoint br_brs (res: builtin_res reg): transfo :=
  match res with
  | BR r => add (single r)
  | BR_splitlong hi lo => br_brs hi +; br_brs lo
  | _ => id
  end.
(* (* Test it: tail-recursive ! *)
Extraction br_brs.
*)

Definition final_brs (fi: final): transfo :=
  match fi with
  | Breturn (Some r) => add (single r)
  | Bcall _ fn args dst _ =>
     inl_brs fn +; list_bps args +; add (single dst)
  | Btailcall _ fn args => inl_brs fn +; list_bps args
  | Bbuiltin _ args dst _ => bargs_brs args +; br_brs dst
  | Bjumptable r _ => add (single r)
  | Breturn None | Bgoto _=> id
  end.

Fixpoint iblock_brs (ib: iblock): transfo :=
  match ib with
  | BF fi _ => final_brs fi +; id (* eta-expansion, necessary for tail-call extraction ! *)
  | Bnop _ => id
  | Bop _ args aux _ | Bload _ _ _ args aux _ | Bstore _ _ args aux _ => list_bps args +; add (single aux)
  | Bmemcpy _ args _ => bargs_brs (List.map from_abarg args) +; id (* necessary for tail-call extraction ! *)
  | Bseq ib1 ib2 => iblock_brs ib1 +; iblock_brs ib2
  | Bcond _ args ifso ifnot _ => list_bps args +; iblock_brs ifso +; iblock_brs ifnot
  end.

(* (* Test it: tail-calls as expected ! *)
Extraction iblock_brs.
*)

Definition code_brs (c: code): transfo :=
 PTree_map_bps (fun ib => iblock_brs (entry ib)) c.

Lemma code_brs_elements_incl pc ib c:
  List.In (pc, ib) (PTree.elements c) -> iblock_brs (entry ib) E =< code_brs c E.
Proof.
  intros H; eapply in_map, PTree_map_bps_In_elements_incl with (F:=fun ib => iblock_brs (entry ib)) in H.
  simpl in H. apply H.
Qed.

(** registers of the function *)
Definition fn_brs (f: function) : transfo :=
  code_brs f.(fn_code) +; list_bps f.(fn_params).

Lemma nxt_brs_elements_incl pc ib f:
  List.In (pc, ib) (PTree.elements (fn_code f)) -> [iblock_brs (entry ib)] <= [fn_brs f].
Proof.
  intros; eapply incl_nxt, incl_trans.
  eapply code_brs_elements_incl; eauto.
  unfold fn_brs. simpl.
  eapply transfo_init.
Qed.

(* Local Close Scope bnd. *)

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
  unfold add_nat. f_equal. lia.
Qed.

Lemma add_nat_sub_id p1 p2: p2 <= p1 -> add_nat p2 (nat_sub p1 p2) = p1.
Proof.
  unfold add_nat, nat_sub. intros.
  rewrite Z2Nat.id by lia.
  replace (Z.pos p2 + (Z.pos p1 - Z.pos p2))%Z with (Z.pos p1) by ring.
  apply Pos2Z.id.
Qed.

(* does not work with Coq 8.14
Lemma add_nat_succ n p: add_nat p (S n) = add_nat (Pos.succ p) n.
Proof.
 xp_lia.
>>>>>>> memcpy_BTL
Qed.

Lemma add_nat_sub_id p1 p2: p2 <= p1 -> add_nat p2 (nat_sub p1 p2) = p1.
Proof.
  unfold add_nat, nat_sub. intros.
  rewrite Z2Nat.id by lia.
  replace (Z.pos p2 + (Z.pos p1 - Z.pos p2))%Z with (Z.pos p1) by ring.
  apply Pos2Z.id.
Qed.
 *)

(** * Implementation of the expanser 
*)

Definition unchanged_on (P: positive -> Prop) (cin cout: code): Prop := 
  forall i, P i -> cout!i = cin!i.

Record setrec_xp_spec (xp: positive -> iblock_info) (n n': positive) (cin cout: code): Prop := {
  setrec_xp_assigns: unchanged_on (fun i => ~(n <= i < n')) cin cout;
  setrec_xp_effect: xp_aux_spec xp n n' cout
}.

Fixpoint setrec_xp (xp: positive -> iblock_info) (fuel: nat) (i pc: RTL.node) (c:code): code :=
 match fuel with
 | O => c
 | S fuel => 
   let i := Pos.succ i in
   setrec_xp xp fuel i (Pos.succ pc) (PTree.set pc (xp i) c)
 end.

Lemma setrec_xp_correct (xp: positive -> iblock_info) (fuel: nat): forall i pc c0 c
  (Hipc: i < pc)
  (Hc: setrec_xp_spec xp (Pos.succ pc - i) pc c0 c),
  setrec_xp_spec xp (Pos.succ pc - i) (add_nat pc fuel) c0 (setrec_xp xp fuel i pc c).
Proof.
  induction fuel; auto.
  intros; simpl. rewrite add_nat_succ, <- stutter_succ. eapply IHfuel; try lia. clear IHfuel.
    destruct Hc as [In Exp]. split; intros i0 ?.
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

Definition cxp_state:= res (code * xp_state)%type. (* state of the expanser *)

Definition init_cxp_state (f: function) : cxp_state :=
  OK (PTree.Empty ,{| xpn := [fn_bns f]; xpr := [fn_brs f] |}).

Program Definition get {A} (f: xp_state -> A): K A := {| krun := fun s => OK (f s, s) |}.
Next Obligation.
  simpl. lia.
Qed.
Next Obligation.
  simpl. lia.
Qed.

Extraction Inline get.

Definition set_xp (pc: RTL.node) (xp: positive -> iblock_info) (c: code): K code :=
  XPBIND ns <- get xpn ;;
  ret (setrec_xp xp (nat_sub ns pc) xH pc c).

Lemma set_xp_correct pc xp c s c' s'
  (RUN: set_xp pc xp c s = OK (c', s'))
  (Hpc: 1 < pc)
  (Hnxt: pc <= xpn s):
  setrec_xp_spec xp pc (xpn s) c c' /\ s=s'.
Proof.
  revert RUN; unfold set_xp.
  intros X; inv X. split; auto.
  exploit (setrec_xp_correct xp (nat_sub (xpn s') pc) 1 pc c c); eauto.
  + split; intros i ?; auto. lia.
  + rewrite add_nat_sub_id by lia.
    replace (Pos.succ pc - 1) with pc by lia.
    auto.
Qed.
Opaque set_xp.


(** The functor ! *)
Module BTL_Expanser (XP: BTL_Expansion).

Definition apply_expanse pc (ib: iblock_info) (c: code): K code :=
  XPBIND ns <- get xpn;;
  XPBIND xp <- XP.expanse pc ib;;
  set_xp ns xp (PTree.set pc (xp 1) c).

Lemma apply_expanse_correct pc ib c s c' s'
  (RUN: apply_expanse pc ib c s = OK (c', s'))
  (Hpc: pc < xpn s):
  exists xp,
     XP.expanse pc ib s = OK (xp, s')
  /\ unchanged_on (fun i => i<>pc /\ ~(xpn s <= i < xpn s')) c c'
  /\ xp_spec xp pc (xpn s) (xpn s') c'.
Proof.
  revert RUN; cbn; destruct (XP.expanse _ _ _) eqn:Hexpanse; cbn;
  try congruence. destruct p.
  eapply inject_kmono_n; eauto. intros MONO.
  intros SET; exploit set_xp_correct; eauto; try lia.
  intros ([In Exp] & ?). subst. do 2 eexists; repeat (split; auto); unfold unchanged_on in *.
  - intros i0 (? & ?). rewrite In by lia.
    rewrite PTree.gso by lia. auto.
  - rewrite In by lia.
    apply PTree.gss.
Qed.
Opaque apply_expanse.


(** Describes how an original [ib] block at label [pc] has been expansed 
    in the CFG [code].

    Here, [fbrs] is [[fn_brs f]] where [f] is the source function.
*)
Inductive has_expansed fbrs pc ib c : Prop :=
 Build_has_expansed
  (hsi: xp_state)
  (hsf: xp_state)
  (hbnd: [iblock_brs (entry ib)] <= fbrs <= xpr hsi)
  (hxp: positive -> iblock_info)
  (hrun: XP.expanse pc ib hsi = OK (hxp, hsf))
  (hxp_spec: xp_spec hxp pc (xpn hsi) (xpn hsf) c).

Definition is_included (c c': code): Prop :=
  forall pc ib, c!pc = Some ib -> c'!pc = Some ib.

Lemma is_included_xp_spec c c' xp pc n n':
  is_included c c' ->
  xp_spec xp pc n n' c ->
  xp_spec xp pc n n' c'.
Proof.
  unfold is_included.
  destruct 2; constructor; unfold xp_aux_spec in *;  eauto.
Qed.

Definition match_code_folding fbrs (l: list (positive * iblock_info)) c : Prop :=
  forall pc ib, List.In (pc, ib) l -> has_expansed fbrs pc ib c.

Definition expanse (cs:cxp_state) pc ib: cxp_state :=
  do cs' <- cs;
  let (c,s) := cs' in
  apply_expanse pc ib c s.

Lemma fold_left_expanse_error e l:
  fold_left
    (fun (cs : cxp_state) (p : RTL.node * iblock_info) =>
      expanse cs (fst p) (snd p)) l (Error e) = Error e.
Proof.
  induction l.
  - auto.
  - simpl. apply IHl.
Qed.

(** Invariant preservation of the folding loop *)
Lemma fold_left_expanse_correct fbrs l: forall c s c' s'
  (RUN: List.fold_left (fun (cs:cxp_state) p => expanse cs (fst p) (snd p)) l (OK (c, s)) = OK (c', s'))
  (Hlsc: forall pc ib, List.In (pc, ib) l -> pc < xpn s /\ c!pc = None /\ [iblock_brs (entry ib)] <= fbrs)
  (Hc: [code_bns c] <= xpn s)
  (Hfbrs: fbrs <= xpr s)
  (NOREP: list_norepet (map fst l)),
     match_code_folding fbrs l c'
  /\ is_included c c'.
Proof.
  induction l as [|(pc&ib) l]; simpl; intros until s'.
  - intros; inv RUN. split; intros pc ib; simpl; tauto.
  - destruct (apply_expanse pc ib c s) eqn:EXP;
    try (rewrite fold_left_expanse_error; congruence).
    intros. destruct p as (c0&s0).
    eapply inject_kmono_n; eauto. cbn. intros MONOn.
    eapply inject_kmono_r; eauto. cbn. intros MONOr.
    exploit (Hlsc pc ib); eauto.
    intros (Hpc1 & Hpc2).
    exploit apply_expanse_correct; eauto.
    intros (xp & Hexpanse & UNCH & Hpc & EXPc0).
    inv NOREP.
    exploit IHl; eauto; try lia.
    { (* proving Hlsc hypothesis *)
      intros pc0 ib0 In. exploit Hlsc; eauto.
      intros (? & ?); split; try lia.
      case (Pos.eq_dec pc pc0).
      + intros ->. eapply in_map with (f:=fst) in In.
        cbn; tauto.
      + intros; rewrite (UNCH pc0); auto. lia.
    }
    { (* proving Hc hypothesis *)
       rewrite code_bns_nxt.
       intros i Hi. rewrite UNCH by lia.
       rewrite code_bns_nxt in Hc.
       apply Hc. lia.
    }
    intros (MATCH&INCL).
    split; intros pc0 ib0; simpl.
    + destruct 1 as [EQ|In].
      * inv EQ. econstructor; eauto. lia.
        eapply is_included_xp_spec; eauto.
        constructor; eauto.
      * destruct (MATCH pc0 ib0); eauto.
    + unfold is_included, unchanged_on in *.
      case (xp_decide pc pc0 (xpn s) (xpn s0)); eauto.
      * intros BND Hpc0; generalize Hpc0; rewrite code_bns_nxt_pc; try congruence.
        destruct BND; try lia.
        subst. exploit Hlsc; eauto.
        intros (_ & ? & ?); try congruence.
      * intros. eapply INCL. rewrite UNCH; auto. lia.
Qed.

Definition transf_code (f: function) : res code :=
  do c <- (PTree.fold expanse (fn_code f) (init_cxp_state f));
  OK (fst c).

Definition transf_function (f: function): res function :=
  do c <- (transf_code f);
  OK (mkfunction (fn_sig f) (fn_params f) (fn_stacksize f)
        c (fn_entrypoint f)
        (fn_attr f)
                 (fn_gm f) (fn_info f)).

Record match_function (f f': function) : Prop := {
  preserv_fnsig: fn_sig f = fn_sig f';
  preserv_fnparams: fn_params f = fn_params f';
  preserv_fnstacksize: fn_stacksize f = fn_stacksize f';
  preserv_entrypoint: fn_entrypoint f = fn_entrypoint f';
  expanse_correct: forall pc ib, (fn_code f)!pc = Some ib -> has_expansed [fn_brs f] pc ib (fn_code f')
}.

(** Invariant initialization of the folding loop + postcondition *)
Lemma transf_function_correct (f: function):
  forall f', transf_function f = OK f' ->
  match_function f f'.
Proof.
  unfold transf_function, transf_code; constructor; auto;
  monadInv H; rewrite PTree.fold_spec in EQ; simpl; auto.
  intros pc ib H; simpl.
  monadInv EQ.
  set (l:=(fold_left _ _ _)) in EQ0.
  destruct l eqn:Hl; try congruence. destruct p as (c & s); simpl.
  inv EQ0. simpl.
  exploit (fold_left_expanse_correct [fn_brs f]); eauto.
  + intros pc0 ib0 In. simpl. (* unfold fn_bns, code_bns. *)
    generalize In.
    eapply in_map with (f:=fst), PTree_keys_In_elements in In.
    intros FullIn.
    (repeat split); eauto.
    lapply (nxt_brs_elements_incl pc0 ib0 f); eauto.
  + simpl. lia.
  + simpl. reflexivity.
  + apply PTree.elements_keys_norepet.
  + intros (X & ?).
    unfold match_code_folding in X.
    exploit PTree.elements_correct; eauto.
Qed.
#[global] Opaque fn_brs.


Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef transf_function f.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_Internal f f': match_function f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Lemma transf_fundef_correct f f':
  transf_fundef f = OK f' ->
  match_fundef f f'.
Proof.
  intros. destruct f; simpl; monadInv H.
  + eapply match_Internal, transf_function_correct. auto.
  + eapply match_External.
Qed.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.

Definition match_prog (p: program) (tp: program) :=
  match_program (fun _ f tf => transf_fundef f = OK tf) eq p tp.

Lemma transf_program_match:
  forall prog tprog, transf_program prog = OK tprog ->
  match_prog prog tprog.
Proof.
  intros; subst. eapply match_transform_partial_program_contextual; eauto.
Qed.

End BTL_Expanser.
