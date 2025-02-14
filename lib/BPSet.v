(* *************************************************************)
(*                                                             *)
(*        The Chamois Compcert verified compiler               *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Yet another representation of finite positive sets, called [BPSet.t].

NB: [BPSet] stands for Bounded Positive Set.

With this representation, each set is extracted to the single positive [nxt] representing
the minimal strict upper bound of the set. Other fields are thus simply ghost fields.

And it reduces the property that "a set of positives [a] is strictly bounded by a positive [p]"
to the simple comparison of positives [nxt a <= p]. See [nxt_caract] theorem.

This library then provides a set of monotonic BPSet.t transformers through type [BPSet.transfo]
for programming over type BPSet.t. It notably simplifies the development of tail-recursive transformers.

Set inclusions and equivalences over BPSet.t can be proved by rewriting (thanks to setoid rewriting).

NB: For abstract interpretation theory, abstracting of set of positives by the "successor" of their minimum 
defines a Galois connection. (The "successor" is here crucial for emptyset).

*)

Require Import Coqlib OptionMonad Program.

Require Export Setoid Relation_Definitions.

Local Open Scope positive_scope.

Record t: Type := {
  nxt: positive;
  mem:> positive -> Prop; (* member predicate *)
  nxt_ok: forall p, mem p -> p < nxt;
  nxt_minimal: 1 < nxt -> mem (Pos.pred nxt);
  mem_dec: forall p, mem p \/ ~(mem p) (* this decidability property comes for free ! *)
}.

(* (* Test this ! *) 
Extraction t.
*)

Lemma ple (p1 p2: positive): { p1 <= p2 } + { p2 < p1 }.
Proof.
  destruct (p1 <=? p2) eqn: C.
  + eapply Pos.leb_le in C; auto.
  + eapply Pos.leb_gt in C; auto.
Qed.

(* [nxt] is the smallest positive to satisfy [nxt_ok] relation *)
Lemma nxt_minimality (a:BPSet.t) p
  (NXT_OK: forall i, a i -> i < p):
    nxt a <= p.
Proof.
  destruct (ple (nxt a) p); auto.
  lapply (NXT_OK (Pos.pred (nxt a))).
  - lia.
  - apply nxt_minimal.
    lia.
Qed.

Theorem nxt_caract (a: BPSet.t) p:
  nxt a <= p <-> (forall i, a i -> i < p).
Proof.
  split; intros X.
  - intros i H; eapply nxt_ok in H. lia.
  - apply nxt_minimality; auto.
Qed.

Declare Scope bnd.
Delimit Scope bnd with bnd.
Bind Scope bnd with BPSet.t.
Local Open Scope bnd.

Record equiv (a b: BPSet.t): Prop :=
  { eqnxt: nxt a = nxt b;
    eqmem: forall p, a p <-> b p }.

Notation "a <=> b" := (equiv a b) (at level 70) : bnd.

Lemma equiv_refl a: a <=> a.
Proof.
  constructor; auto. reflexivity.
Qed.
#[global] Hint Resolve equiv_refl nxt_ok nxt_minimal: core.

Lemma equiv_sym a b: a <=> b -> b <=> a.
Proof.
  intros (? & ?).
  constructor; auto. symmetry; auto.
Qed.

Lemma equiv_trans a b c: a <=> b -> b <=> c -> a <=> c.
Proof.
  intros (? & MEM) (? & ?).
  constructor. congruence. intros p; rewrite MEM; auto.
Qed.

#[global] Instance equiv_ps_equiv: Equivalence equiv 
 := Build_Equivalence _ equiv_refl equiv_sym equiv_trans.

#[global] Add Morphism nxt with signature equiv ==> eq as nxt_morph.
Proof.
  destruct 1; intuition eauto.
Qed.

#[global] Add Morphism mem with signature equiv ==> eq ==> iff as mem_morph.
Proof.
  destruct 1; intuition eauto.
Qed.

Program Definition empty : t := {| nxt := 1; mem := fun _ => False |}.
Next Obligation.
  tauto.
Qed.
Extraction Inline empty.

Notation "0" := empty : bnd.

Program Definition single (p: positive): t := {| nxt := Pos.succ p; mem := fun p0 => p=p0 |}.
Next Obligation.
  lia.
Qed.
Next Obligation.
  lia.
Qed.
Next Obligation.
  case (Pos.eq_dec p p0); auto.
Qed.
Extraction Inline single.

Program Definition union (a b: t): t := 
  {| nxt := Pos.max (nxt a) (nxt b);
     mem := fun p => a p \/ b p |}.
Next Obligation.
  destruct H.
  - feapply (nxt_ok a p). lia.
  - feapply (nxt_ok b p). lia.
Qed.
Next Obligation.
  revert H.
  apply Pos.max_case; auto.
Qed.
Next Obligation.
  case (mem_dec a p). auto. intros.
  case (mem_dec b p). auto. intros.
  right. intros [? | ?]; auto.
Qed.
Extraction Inline union.

#[global] Add Morphism union with signature equiv ==> equiv ==> equiv as union_morph.
Proof.
  intros a1 b1 (NXT1&MEM1) a2 b2 (NXT2&MEM2); constructor; cbn.
  - lia.
  - intros; rewrite MEM1, MEM2; reflexivity.
Qed.

Notation "a + b" := (union a b): bnd.

Lemma union_comm b a: a+b <=> b+a.
Proof.
  constructor; cbn.
  - lia.
  - intros; tauto.
Qed.

Lemma union_idem a: a+a <=> a.
Proof.
  constructor; cbn.
  - lia.
  - intros; tauto.
Qed.

Lemma union_empty_l a: 0 + a <=> a.
Proof.
  constructor; cbn.
  - lia.
  - intros; tauto.
Qed.

Lemma union_empty_r a: a + 0 <=> a.
Proof.
  rewrite union_comm, union_empty_l; auto.
Qed.

Lemma union_assoc a b c: a + (b + c) <=> (a + b) + c.
Proof.
  constructor; cbn.
  - lia.
  - intros; tauto.
Qed.

Lemma union_idem_r a b: (b + a) + a <=> b + a.
Proof.
  rewrite <- union_assoc, union_idem; auto.
Qed.

(** * Inclusion and monotony *)

Notation "a =< b" := (b <=> a+b) (at level 70) : bnd.

Lemma ext_incl_nxt (a b: BPSet.t): (forall p, a p -> b p) -> nxt a <= nxt b.
Proof.
  intros H. rewrite nxt_caract; eauto.
Qed.

Lemma incl_iff a b: a =< b <-> forall p, a p -> b p.
Proof.
  split.
  + intros INCL p H; rewrite INCL; simpl; intuition.
  + split; simpl. 
    - lapply (ext_incl_nxt a b); auto. lia.
    - intuition.
Qed.

Lemma incl_nxt a b: a =< b -> nxt a <= nxt b.
Proof.
  intros ->. simpl in *. lia.
Qed.

Lemma nxt_incl_nxt a b p: nxt b <= p -> a =< b ->  nxt a <= p.
Proof.
  intros H1 H2; rewrite H2 in H1. simpl in *. lia.
Qed.

(** [equiv_simpl] normalizes for the non-commutative idempotent monoid theory. *)
Ltac equiv_simpl := rewrite ?union_assoc, ?union_empty_r, ?union_empty_l, ?union_idem_r, ?union_idem; auto.

Lemma incl_refl a: a =< a.
Proof.
  equiv_simpl.
Qed.

Lemma incl_trans a b c: a =< b -> b =< c -> a =< c.
Proof.
  intros H1 H2. rewrite H2, H1. equiv_simpl.
Qed.

Lemma union_switch_l a c b: b + c + a <=> b + a + c.
Proof.
  rewrite <- union_assoc, (union_comm a c), union_assoc; auto.
Qed.

(** [equiv_switch a] extends [equiv_simpl] by eliminating duplicate of [a] in the sum, and switching [a] to the left. *)
Ltac equiv_switch a := equiv_simpl; repeat (rewrite (union_switch_l a), ?union_idem_r); rewrite ?union_idem, ?(union_comm a); auto.

Lemma incl_antisym a b: a =< b -> b =< a -> a <=> b.
Proof.
  intros -> ->. equiv_switch b.
Qed.

Lemma equiv_iff a b: a <=> b <-> (forall p, a p <-> b p).
Proof.
  split.
  - intros EQ p; rewrite EQ. intuition.
  - intros EQ; apply incl_antisym; rewrite incl_iff; apply EQ.
Qed.

(** A tactic to finish prove of inclusion or equiv on BPSet.t *)
Ltac bpset_tauto :=
  rewrite ?incl_iff, ?equiv_iff in *; simpl in *; (intuition (solve auto)) || idtac "WARNING: intuition fails to achieve the proof !".

(** not really useful to have such a record ? *)
Definition mono (f: t -> t) := forall a b, a =< b -> f a =< f b.

Lemma mono_equiv {f} (F:mono f): forall a b, a <=> b -> f a <=> f b.
Proof.
  intros a b EQ. rewrite (F a b), (F b a) at 1 by (rewrite EQ; equiv_simpl).
  equiv_switch (f b).
Qed.

(** * A [transfo] is a "strong" monomorphic function on BPSet.t *)
Record transfo: Type := {
  run:> t -> t;
  run0 := run 0;  (* NB: storing this value enables to use tactic [rewrite ?run_ok] without loop *)
  run_ok: forall a, run a <=> a + run0  (* a very strong form of monotony *)
}.

Ltac transfo_simpl := rewrite ?run_ok; try unfold run0; equiv_simpl.

Lemma transfo_mono (f: transfo): mono f.
Proof.
  intros a b EQ; transfo_simpl. rewrite EQ at 1. equiv_switch (f 0).
Qed.

#[global] Instance transfo_morph (f:@transfo): Morphisms.Proper (equiv ==> equiv) f := (mono_equiv (transfo_mono f)).

Lemma transfo_init (f: transfo) a: a =< f a.
Proof.
  transfo_simpl.
Qed.

#[global] Hint Resolve incl_refl incl_nxt: core.

(* (* Test this ! *) 
Extraction transfo.
*)


Program Definition id: transfo := {| run := fun a => a |}.
Next Obligation.
  transfo_simpl.
Qed.
Extraction Inline id.

Program Definition add (a: t): transfo := {| run := fun b => b+a |}.
Next Obligation.
  transfo_simpl.
Qed.
Extraction Inline add.

Program Definition seq (f: transfo) (g: transfo): transfo := {| run := fun a => g (f a) |}.
Next Obligation.
  transfo_simpl.
Qed.
Extraction Inline seq.

Notation "f +; g" := (seq f g) (at level 50) : bnd.

Fixpoint list_transfo (l: list positive): transfo :=
 match l with
 | p::l => add (single p) +; list_transfo l  (* tail-recursive ! *)
 | nil => id
 end.

Lemma list_transfo_In_equiv l: forall (a:t) p, list_transfo l a p <-> a p \/ List.In p l.
Proof.
  induction l; simpl.
  - tauto.
  - intros; erewrite IHl. cbn. intuition eauto.
Qed.


(* (* Test this: it is tail-recursive ! *)
Extraction list_transfo.
*)

Section ListMap.

Context {A: Type} (f: A -> positive).

Fixpoint list_map_transfo (l: list A): transfo :=
 match l with
 | x::l => add (single (f x)) +; list_map_transfo l  (* tail-recursive ! *)
 | nil => id
 end.

Lemma list_map_transfo_In_equiv l: forall (a:t) p, list_map_transfo l a p <-> a p \/ List.In p (List.map f l).
Proof.
  induction l; simpl.
  - tauto.
  - intros; erewrite IHl. cbn. intuition eauto.
Qed.

End ListMap.

(*
(* Test this: it is tail-recursive ! *)
Extraction list_map_transfo.
*)

(** * A transformer over an arbitrary [fold] operator ! *)

Section Fold.

Context {A: Type} (F: A -> transfo).

Lemma fold_left_transfo l: 
 forall (a : t) f p,
  fold_left (fun (r : transfo) (x : A) => r +; F x) l f a p <->
  f a p \/ (exists x : A, In x l /\ F x 0 p).
Proof.
  induction l; simpl.
  - split. tauto. intros [? | (? & ? & ?)]; tauto.
  - intros; erewrite IHl. cbn. clear IHl.
    transfo_simpl. unfold run0; cbn. split.
    + intros [? | (? & ? & ?)]; intuition eauto.
    + intros [? | (? & ? & ?)]; intuition (subst; eauto).
Qed.

Variable fold: (transfo -> A -> transfo) -> transfo -> transfo.

Definition fold_transfo: transfo :=
  fold (fun r x => r +; (F x)) id.

Variable l: list A.
Hypothesis fold_spec: forall f, fold f id = List.fold_left f l id.

Lemma fold_transfo_In_equiv:
  forall (a: t) p, fold_transfo a p <-> a p \/ exists x, List.In x l /\ F x 0 p.
Proof.
  intros; unfold fold_transfo; rewrite fold_spec.
  apply fold_left_transfo.
Qed.

End Fold.
Extraction Inline fold_transfo.

(** * Compute transfo on PTrees *)

Require Import Maps.

Definition PTree_keys_transfo {A} (m: PTree.t A): transfo
 := fold_transfo (fun p => add (single p)) (fun f x => PTree.fold (fun b p _ => f b p) m x).

Lemma PTree_keys_In_elements:
  forall {A} (m: PTree.t A) a p, PTree_keys_transfo m a p <-> a p \/ List.In p (map fst (PTree.elements m)).
Proof.
 intros; unfold PTree_keys_transfo. rewrite fold_transfo_In_equiv; cbn.
  2 : { intros; rewrite PTree.fold_spec, <- fold_left_map. eauto. }
  split.
  + intros [? | (? & ? & ?)]; intuition (subst; eauto).
  + intros [? | ?]; intuition eauto.
Qed.

Lemma PTree_keys0_In_elements:
  forall {A} (m: PTree.t A) p, PTree_keys_transfo m 0 p <-> List.In p (map fst (PTree.elements m)).
Proof.
  intros; rewrite PTree_keys_In_elements; simpl. intuition.
Qed.

Lemma PTree_keys_transfo_get_equiv:
  forall {A} (m: PTree.t A) a p, PTree_keys_transfo m a p <-> a p \/ m!p <> None.
Proof.
  intros; rewrite PTree_keys_In_elements; simpl.
  split.
  + intros [? | ?]; intuition eauto.
    exploit list_in_map_inv; eauto.
    intros ((k & y) & -> & X). cbn in *.
    feapply PTree.elements_complete.
    intros ->; right; discriminate.
  + intros [? | ?]; intuition eauto.
    destruct (m ! p) as [x|] eqn: X; try congruence.
    right; replace p with (fst (p, x)) by auto.
    apply in_map, PTree.elements_correct; auto.
Qed.

Lemma PTree_keys_transfo0_get_equiv:
  forall {A} (m: PTree.t A) p, PTree_keys_transfo m 0 p <-> m!p <> None.
Proof.
  intros; rewrite PTree_keys_transfo_get_equiv. simpl. intuition.
Qed.

(*
  (* the extraction is not so good, because of remaining higher-order computations *)
Extraction Inline PTree.fold PTree.fold'.
Extraction PTree_keys_transfo.
*)


Definition PTree_map_transfo {A} (F: A -> transfo) (m: PTree.t A): transfo
 := fold_transfo F (fun f x => PTree.fold1 f m x).

(*
  (* the extraction is not so good, because of remaining higher-order computations *)
Extraction Inline PTree.fold1 PTree.fold1'.
Extraction PTree_map_transfo.
*)

Lemma PTree_map_transfo_In_elements:
  forall {A} (F: A -> transfo) m a p, PTree_map_transfo F m a p <-> a p \/ exists x, In x (map snd (PTree.elements m)) /\ F x 0 p.
Proof.
  intros; unfold PTree_map_transfo. rewrite fold_transfo_In_equiv.
  2 : { intros; rewrite PTree.fold1_spec, <- fold_left_map. eauto. }
  split.
  + intros [? | (? & ? & ?)]; intuition eauto.
  + intros [? | (? & ? & ?)]; intuition eauto.
Qed.

Lemma PTree_map_transfo0_In_elements:
  forall {A} (F: A -> transfo) m p, PTree_map_transfo F m 0 p <-> exists x, In x (map snd (PTree.elements m)) /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_transfo_In_elements. simpl. intuition.
Qed.

Lemma PTree_map_transfo0_In_elements_incl:
  forall {A} (F: A -> transfo) x m, In x (map snd (PTree.elements m))
   -> (F x 0) =< PTree_map_transfo F m 0.
Proof.
  intros; rewrite incl_iff.
  intros p X. rewrite PTree_map_transfo0_In_elements.
  eexists; split; eauto.
Qed.

Lemma PTree_map_transfo_get_equiv:
  forall {A} (F: A -> transfo) m a p, PTree_map_transfo F m a p <-> a p \/ exists x k, m!k = Some x /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_transfo_In_elements.
  split.
  + intros [? | (? & ? & ?)]; intuition eauto.
    exploit list_in_map_inv; eauto.
    intros ((k & y) & -> & X). cbn in *.
    feapply PTree.elements_complete.
  + intros [? | (x & k & ? & ?)]; intuition eauto.
    right; econstructor; split; eauto.
    replace x with (snd (k, x)) by auto.
    apply in_map, PTree.elements_correct; auto.
Qed.

Lemma PTree_map_transfo0_get_equiv:
  forall {A} (F: A -> transfo) m p, PTree_map_transfo F m 0 p <-> exists x k, m!k = Some x /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_transfo_get_equiv. simpl. intuition.
Qed.
