Require Import Coqlib Values Zbits Integers Lattice.
Require Eqdep_dec.

Axiom lower_limit upper_limit : Z.t.

Record interval :=
  mkinterval { itv_lo : Z.t;
               itv_hi : Z.t }.

Definition ge (a b : interval) :=
  a.(itv_lo) <= b.(itv_lo) /\
  a.(itv_hi) >= b.(itv_hi).

Definition lub (a b : interval) :=
  {| itv_lo := Z.min a.(itv_lo) b.(itv_lo);
     itv_hi := Z.max a.(itv_hi) b.(itv_hi) |}.

Definition bge (a b : interval) :=
  (a.(itv_lo) <=? b.(itv_lo)) &&
  (a.(itv_hi) >=? b.(itv_hi)).

Lemma bge_correct:
  forall a b, bge a b = true <-> ge a b.
Proof.
  unfold bge, ge. intuition lia.
Qed.

Definition beq (a b : interval) :=
  (a.(itv_lo) =? b.(itv_lo)) &&
  (a.(itv_hi) =? b.(itv_hi)).

Lemma beq_correct:
  forall a b, beq a b = true <-> a=b.
Proof.
  destruct a. destruct b.
  unfold beq. intros. cbn. rewrite andb_true_iff.
  intuition.
  - f_equal; rewrite <- Z.eqb_eq; assumption.
  - rewrite Z.eqb_eq. congruence.
  - rewrite Z.eqb_eq. congruence.
Qed.

Lemma ge_refl: forall x, ge x x.
Proof.
  unfold ge. intuition lia.
Qed.

Lemma ge_trans: forall x y z, ge x y -> ge y z -> ge x z.
Proof.
  unfold ge. intuition lia.
Qed.

Lemma ge_antisym : forall x y, ge x y -> ge y x -> x = y.
Proof.
  unfold ge. destruct x. destruct y. cbn.
  intros (LO & HI) (LO' & HI'). f_equal; lia.
Qed.

Lemma ge_lub_left: forall x y, ge (lub x y) x.
Proof.
  unfold ge, lub. cbn.
  intuition lia.
Qed.

Lemma ge_lub_right: forall x y, ge (lub x y) y.
Proof.
  unfold ge, lub. cbn.
  intuition lia.
Qed.

Lemma lub_least:
  forall r p q, ge r p -> ge r q -> ge r (lub p q).
Proof.
  unfold ge. intros.
  destruct r. destruct p. destruct q.
  cbn in *. intuition lia.
Qed.

Definition glb (a b : interval) : option interval :=
    let lo := Z.max a.(itv_lo) b.(itv_lo) in
    let hi := Z.min a.(itv_hi) b.(itv_hi) in
    if zle lo hi
    then Some (mkinterval lo hi)
    else None.
