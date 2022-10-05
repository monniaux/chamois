Require Import ZArith List Coqlib.

Inductive binary_tree (A : Type) :=
| binary_tree_leaf : A -> binary_tree A
| binary_tree_split : binary_tree A -> binary_tree A -> binary_tree A.
Arguments binary_tree_leaf {A}.
Arguments binary_tree_split {A}.

Fixpoint binary_tree_fold {A B : Type} (f : A -> B -> B)
         (tr : binary_tree A) (b0 : B) :=
  match tr with
  | binary_tree_leaf a => f a b0
  | binary_tree_split l r =>
      binary_tree_fold f l (binary_tree_fold f r b0)
  end.

Fixpoint apply_at_leaves {A B : Type} (f : A -> binary_tree B)
         (tree : binary_tree A) :=
  match tree with
  | binary_tree_leaf a => f a
  | binary_tree_split l r =>
    binary_tree_split (apply_at_leaves f l) (apply_at_leaves f r)
  end.

Fixpoint match_tree {A : Type} (P : A -> Prop) (tr : binary_tree A) :=
  match tr with
  | binary_tree_leaf l => P l
  | binary_tree_split l r =>
      match_tree P l \/ match_tree P r
  end.

Fixpoint mapi_rec (x : Z.t) {A B : Type} (f : Z.t -> A -> B) (l:list A) : list B :=
    match l with
      | nil => nil
      | a :: t => (f x a) :: (mapi_rec (Z.succ x) f t)
    end.

Definition mapi := @mapi_rec 0%Z.
Arguments mapi {A} {B}.

Lemma list_nth_z_mapi_rec:
  forall {A B : Type} l (f : Z -> A -> B) z z0 (x : A)
         (NTH : (list_nth_z l z) = Some x),
    list_nth_z (mapi_rec z0 f l) z = Some (f (z0 + z)%Z x).
Proof.
  induction l; cbn; intros.
  discriminate.
  destruct (zeq z 0) as [ZERO | OTHER].
  { subst z.
    rewrite Z.add_0_r.
    congruence.
  }
  rewrite IHl with (x := x) by assumption.
  f_equal. f_equal.
  lia.
Qed.

Lemma list_nth_z_mapi:
  forall {A B : Type} l (f : Z -> A -> B) z (x : A)
         (NTH : (list_nth_z l z) = Some x),
    list_nth_z (mapi f l) z = Some (f z x).
Proof.
  unfold mapi.
  intros.
  erewrite list_nth_z_mapi_rec by eassumption.
  rewrite Z.add_0_l.
  reflexivity.
Qed.

Fixpoint flatten_outcomes_rec
           { T : Type} (t : binary_tree (list T)) (already : list T) : list T :=
  match t with
  | binary_tree_leaf l => List.rev_append l already
  | binary_tree_split l r =>
      flatten_outcomes_rec l (flatten_outcomes_rec r already)
  end.

Lemma In_rev_append:
  forall {T} l1 l2 x, In (x : T) (List.rev_append l1 l2) <-> In x l1 \/ In x l2.
Proof.
  induction l1; intros; cbn.
  tauto.
  split; intro IN.
  { apply IHl1 in IN.
    cbn in IN.
    tauto.
  }
  pose proof (IHl1 (a :: l2) x) as Z.
  cbn in Z.
  tauto.
Qed.

Lemma apply_match_tree:
  forall {A B : Type} (P : A -> Prop) (Q : B -> Prop) (f : A -> binary_tree B)
         (MAP : forall x, P x -> match_tree Q (f x))
         tr
         (EX : match_tree P tr),
    match_tree Q (apply_at_leaves f tr).
Proof.
  induction tr; cbn; intros; intuition.
Qed.
    
Lemma In_binary_tree_flatten_outcomes_rec :
  forall { T : Type } 
         (t : binary_tree (list T))
         (already : list T)
         (x : T),
      In x (flatten_outcomes_rec t already) <->
         match_tree (In x) t \/ In x already.
Proof.
  induction t; cbn; intros.
  { apply In_rev_append. }
  rewrite IHt1.
  rewrite IHt2.
  tauto.
Qed.

Definition flatten_outcomes
           { T : Type} (t : binary_tree (list T)) :=
  flatten_outcomes_rec t nil.

Lemma In_binary_tree_flatten_outcomes :
  forall { T : Type }
         (t : binary_tree (list T))
         (x : T),
      In x (flatten_outcomes t) <->
         match_tree (In x) t.
Proof.
  intros.
  unfold flatten_outcomes.
  rewrite In_binary_tree_flatten_outcomes_rec.
  cbn.
  tauto.
Qed.

Definition In_tree {T : Type} (l0 : T) : binary_tree T -> Prop :=
  match_tree (fun l => l = l0).
