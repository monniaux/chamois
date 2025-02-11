(** Yet another representation of finite positive sets [BPSet.t].

 [BPSet] for Bounded Positive Set.

In this representation, the set is extracted as a single positive [nxt] representing 
a strict upper bound of the set. Other fields are thus simply ghost fields.

*)

Require Import Coqlib OptionMonad Program.

Require Export Setoid Relation_Definitions.

Local Open Scope positive_scope.

Record t: Type := {
  nxt: positive;
  mem:> positive -> Prop; (* member predicate *)
  nxt_ok: forall p, mem p -> p < nxt
}.

(* (* Test this ! *) 
Extraction t.
*)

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
#[global] Hint Resolve equiv_refl nxt_ok: core.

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
Extraction Inline single.

Program Definition union (a b: t): t := 
  {| nxt := Pos.max (nxt a) (nxt b);
     mem := fun p => a p \/ b p |}.
Next Obligation.
  destruct H.
  - feapply (nxt_ok a p). lia.
  - feapply (nxt_ok b p). lia.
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

Definition incl (s: positive -> Prop) (a: t): Prop := forall p, s p -> a p.

Lemma incl_bnd s a : incl s a -> forall p, s p -> p < nxt a.
Proof.
  unfold incl. eauto.
Qed.

Notation "a =< b" := (b <=> a+b) (at level 70) : bnd.

Lemma incl_trans s a b: incl s a -> a =< b -> incl s b.
Proof.
  unfold incl. intros INCL EQ p H. rewrite EQ; cbn. eauto.
Qed.

(** Inclusion being reduce to equivalence and union, we only provide tactics to prove equivalences *)
Ltac equiv_simpl := rewrite ?union_assoc, ?union_empty_r, ?union_empty_l, ?union_idem_r, ?union_idem; auto.

Lemma union_switch_l a c b: b + c + a <=> b + a + c.
Proof.
  rewrite <- union_assoc, (union_comm a c), union_assoc; auto.
Qed.

Ltac equiv_switch a := repeat (rewrite (union_switch_l a), ?union_idem_r); rewrite ?union_idem, ?(union_comm a); auto.


(** not really useful ? just for understanding ? *)
Record mono {f: t -> t} : Prop := {
  mono_def: forall a b, a =< b -> f a =< f b;
  mono_init: forall a, a =< f a
}.

Lemma mono_equiv {f} (F:@mono f): forall a b, a <=> b -> f a <=> f b.
Proof.
  intros a b EQ. rewrite (mono_def F a b), (mono_def F b a) at 1 by (rewrite EQ; equiv_simpl).
  equiv_switch (f b).
Qed.

(** * A [smono] is a "strong" monomorphic function on BPSet.t *)
Record smono: Type := {
  run:> t -> t;
  run0 := run 0;  (* NB: storing this value enables to use tactic [rewrite ?run_ok] without loop *)
  run_ok: forall a, run a <=> a + run0  (* a strong form of strict monotony *)
}.

Ltac smono_simpl := rewrite ?run_ok; try unfold run0; equiv_simpl.

Lemma smono_mono (f: smono): @mono f.
Proof.
  split.
  - intros a b EQ; smono_simpl. rewrite EQ at 1. equiv_switch (f 0).
  - intros a; smono_simpl.
Qed.

#[global] Instance smono_morph (f:@smono): Morphisms.Proper (equiv ==> equiv) f := (mono_equiv (smono_mono f)).


(* (* Test this ! *) 
Extraction smono.
*)


Program Definition id: smono := {| run := fun a => a |}.
Next Obligation.
  smono_simpl.
Qed.
Extraction Inline id.

Program Definition add (a: t): smono := {| run := fun b => b+a |}.
Next Obligation.
  smono_simpl.
Qed.
Extraction Inline add.

Program Definition seq (f: smono) (g: smono): smono := {| run := fun a => g (f a) |}.
Next Obligation.
  smono_simpl.
Qed.
Extraction Inline seq.

Notation "f +; g" := (seq f g) (at level 50) : bnd.

Fixpoint list_smono (l: list positive): smono :=
 match l with
 | p::l => add (single p) +; list_smono l  (* tail-recursive ! *)
 | nil => id
 end.

Lemma list_smono_In_equiv l: forall (a:t) p, list_smono l a p <-> a p \/ List.In p l.
Proof.
  induction l; simpl.
  - tauto.
  - intros; erewrite IHl. cbn. intuition eauto.
Qed.


(* (* Test this: it is tail-recursive ! *)
Extraction list_smono.
*)

Section ListMap.

Context {A: Type} (f: A -> positive).

Fixpoint list_map_smono (l: list A): smono :=
 match l with
 | x::l => add (single (f x)) +; list_map_smono l  (* tail-recursive ! *)
 | nil => id
 end.

Lemma list_map_smono_In_equiv l: forall (a:t) p, list_map_smono l a p <-> a p \/ List.In p (List.map f l).
Proof.
  induction l; simpl.
  - tauto.
  - intros; erewrite IHl. cbn. intuition eauto.
Qed.

End ListMap.

(* (* Test this: it is tail-recursive ! *)
Extraction list_map_smono.
*)

Section Fold.

Context {A: Type} (F: A -> smono).

Lemma fold_left_smono l: 
 forall (a : t) f p,
  fold_left (fun (r : smono) (x : A) => r +; F x) l f a p <->
  f a p \/ (exists x : A, In x l /\ F x 0 p).
Proof.
  induction l; simpl.
  - split. tauto. intros [? | (? & ? & ?)]; tauto.
  - intros; erewrite IHl. cbn. clear IHl.
    smono_simpl. unfold run0; cbn. split.
    + intros [? | (? & ? & ?)]; intuition eauto.
    + intros [? | (? & ? & ?)]; intuition (subst; eauto).
Qed.

Variable fold: (smono -> A -> smono) -> smono -> smono.

Definition fold_smono: smono :=
  fold (fun r x => r +; (F x)) id.

Variable l: list A.
Hypothesis fold_spec: forall f, fold f id = List.fold_left f l id.

Lemma fold_smono_In_equiv:
  forall (a: t) p, fold_smono a p <-> a p \/ exists x, List.In x l /\ F x 0 p.
Proof.
  intros; unfold fold_smono; rewrite fold_spec.
  apply fold_left_smono.
Qed.

End Fold.
Extraction Inline fold_smono.

(** * Compute smono on PTrees *)

Require Import Maps.

Definition PTree_keys_smono {A} (m: PTree.t A): smono
 := fold_smono (fun p => add (single p)) (fun f x => PTree.fold (fun b p _ => f b p) m x).

Lemma PTree_keys_In_elements:
  forall {A} (m: PTree.t A) a p, PTree_keys_smono m a p <-> a p \/ List.In p (map fst (PTree.elements m)).
Proof.
 intros; unfold PTree_keys_smono. rewrite fold_smono_In_equiv; cbn.
  2 : { intros; rewrite PTree.fold_spec, <- fold_left_map. eauto. }
  split.
  + intros [? | (? & ? & ?)]; intuition (subst; eauto).
  + intros [? | ?]; intuition eauto.
Qed.

Lemma PTree_keys0_In_elements:
  forall {A} (m: PTree.t A) p, PTree_keys_smono m 0 p <-> List.In p (map fst (PTree.elements m)).
Proof.
  intros; rewrite PTree_keys_In_elements; simpl. intuition.
Qed.

Lemma PTree_keys_smono_get_equiv:
  forall {A} (m: PTree.t A) a p, PTree_keys_smono m a p <-> a p \/ m!p <> None.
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

Lemma PTree_keys_smono0_get_equiv:
  forall {A} (m: PTree.t A) p, PTree_keys_smono m 0 p <-> m!p <> None.
Proof.
  intros; rewrite PTree_keys_smono_get_equiv. simpl. intuition.
Qed.

(*
  (* the extraction is not so good, because of remaining higher-order computations *)
Extraction Inline PTree.fold PTree.fold'.
Extraction PTree_keys_smono.
*)


Definition PTree_map_smono {A} (F: A -> smono) (m: PTree.t A): smono
 := fold_smono F (fun f x => PTree.fold1 f m x).

(*
  (* the extraction is not so good, because of remaining higher-order computations *)
Extraction Inline PTree.fold1 PTree.fold1'.
Extraction PTree_map_smono.
*)

Lemma PTree_map_smono_In_elements:
  forall {A} (F: A -> smono) m a p, PTree_map_smono F m a p <-> a p \/ exists x, In x (map snd (PTree.elements m)) /\ F x 0 p.
Proof.
  intros; unfold PTree_map_smono. rewrite fold_smono_In_equiv.
  2 : { intros; rewrite PTree.fold1_spec, <- fold_left_map. eauto. }
  split.
  + intros [? | (? & ? & ?)]; intuition eauto.
  + intros [? | (? & ? & ?)]; intuition eauto.
Qed.

Lemma PTree_map_smono0_In_elements:
  forall {A} (F: A -> smono) m p, PTree_map_smono F m 0 p <-> exists x, In x (map snd (PTree.elements m)) /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_smono_In_elements. simpl. intuition.
Qed.

Lemma PTree_map_smono_get_equiv:
  forall {A} (F: A -> smono) m a p, PTree_map_smono F m a p <-> a p \/ exists x k, m!k = Some x /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_smono_In_elements.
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

Lemma PTree_map_smono0_get_equiv:
  forall {A} (F: A -> smono) m p, PTree_map_smono F m 0 p <-> exists x k, m!k = Some x /\ F x 0 p.
Proof.
  intros; rewrite PTree_map_smono_get_equiv. simpl. intuition.
Qed.
