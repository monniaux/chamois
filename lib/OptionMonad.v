Require Import List.

Declare Scope option_monad_scope.

Notation "'SOME' X <- A 'IN' B" := (match A with Some X => B | None => None end)
         (at level 200, X name, A at level 100, B at level 200)
         : option_monad_scope.

Notation "'ASSERT' A 'IN' B" := (if A then B else None)
         (at level 200, A at level 100, B at level 200)
         : option_monad_scope.

Local Open Scope option_monad_scope.


(** Simple tactics for option-monad *)

Ltac deepest_match exp := 
  match exp with
  | context f [match ?expr with | _ => _ end] => ltac: (deepest_match expr)
  | _ => exp
  end.

Ltac autodestruct :=
  let EQ := fresh "EQ" in 
  match goal with
  | |- context f [match ?expr with | _ => _ end] => 
    let t := ltac: (deepest_match expr) in
    destruct t eqn:EQ; generalize EQ; clear EQ; congruence || trivial
  end.

Ltac simplify_someHyp :=
  match goal with
  | H: None = Some _ |- _  => inversion H
  | H: Some _ = None |- _  => inversion H
  | H: false = true |- _  => inversion H
  | H: true = false |- _  => inversion H
  | H: ?t = ?t |- _ => clear H
  | H: Some _ = Some _ |- _  => inversion H; clear H; subst
  | H: Some _ <> None |- _ => clear H
  | H: None <> Some _ |- _ => clear H
  | H: true <> false |- _ => clear H
  | H: false <> true |- _ => clear H
  | H: _ = Some _ |- _ => (try rewrite !H in * |- *); generalize H; clear H
  | H: _ = None |- _ => (try rewrite !H in * |- *); generalize H; clear H
  | H: _ = true |- _ => (try rewrite !H in * |- *); generalize H; clear H
  | H: _ = false |- _ => (try rewrite !H in * |- *); generalize H; clear H
  end.

Ltac simplify_someHyps := 
  repeat (simplify_someHyp; simpl in * |- *).

Ltac try_simplify_someHyps := 
  try (intros; simplify_someHyps; eauto).

Ltac simplify_option := repeat (try_simplify_someHyps; autodestruct); try_simplify_someHyps.


Local Open Scope list_scope.

Section OFoldr.

Variable A B: Type.
Variable f: A -> B -> option B.
Variable b: B.

Fixpoint ofoldr (l: list A): option B :=
  match l with
  | nil => Some b
  | a::l' => 
    SOME aux <- ofoldr l' IN
    f a aux
  end.

End OFoldr.
Arguments ofoldr [A B].

Lemma ofoldr_ext A B (f1 f2: A -> B -> option B) b l:
   (forall x y, f1 x y = f2 x y) ->
   ofoldr f1 b l = ofoldr f2 b l.
Proof.
  intros EQ. induction l; simpl; auto.
  rewrite IHl; autodestruct.
Qed.
