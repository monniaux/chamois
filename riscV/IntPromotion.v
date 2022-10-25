Require Import Coqlib.
Require Import Op.
Require Import Values Integers.
Import ListNotations.

(* NB: using an usigned extension, since the interval domain reason about the unsigned values. *)
Definition promote (n : int) : int64 :=
  Int64.repr (Int.unsigned n).

Definition in_int_range (x : Z) : Prop :=
  0 <= x <= Int.max_unsigned.

Definition in_int_pos_range (x : Z) : Prop :=
  0 <= x <= Int.max_signed.

Lemma promote_unsigned_eq i:
  Int64.unsigned (promote i) = Int.unsigned i.
Proof.
  unfold promote.
  rewrite Int64.unsigned_repr by apply Int64.int_unsigned_range.
  reflexivity.
Qed.

Lemma promote_signed_eq i:
  in_int_pos_range (Int.unsigned i) ->
  Int64.signed (promote i) = Int.signed i.
Proof.
  intros [_ Lt].
  unfold Int64.signed, Int.signed.
  rewrite !zlt_true; unfold promote.
  - rewrite Int64.unsigned_repr
      by apply Int64.int_unsigned_range.
    reflexivity.
  - revert Lt. unfold Int.max_signed. lia.
  - rewrite Int64.unsigned_repr
      by apply Int64.int_unsigned_range.
    assert (Int.max_signed < Int64.half_modulus)
      by (cbn; lia).
    lia.
Qed.

Inductive op_promotion : Set :=
  | OpProm (op' : operation) (args : list bool) (res : bool)
  | OpNoProm.

Definition promote_op (op : operation) : op_promotion :=
  match op with
  | Omove           => OpProm Omove [true] true
  | Oadd            => OpProm Oaddl [true; true] true
  | Oaddimm n       => OpProm (Oaddlimm (promote n)) [true] true
  | Osub            => OpProm Osubl [true; true] true
  | Oshl            => OpProm Oshll [true; false] true
  | Oshlimm n       => OpProm (Oshllimm n) [true] true
  | Ocast32signed   => OpProm Omove [true] false
  | Ocast32unsigned => OpProm Omove [true] false
  | _ => OpNoProm
  end.

Inductive promotable_op : operation -> list val -> Prop :=
  | promotable_move x:
      promotable_op Omove (x :: nil)
  (* We do not handle the pointer + integer case since it would return Vundef *)
  | promotable_add i1 i2:
      in_int_range (Int.unsigned i1 + Int.unsigned i2) ->
      promotable_op Oadd (Vint i1 :: Vint i2 :: nil)
  | promotable_addimm i1 n:
      in_int_range (Int.unsigned i1 + Int.unsigned n) ->
      promotable_op (Oaddimm n) (Vint i1 :: nil)
  | promotable_sub i1 i2:
      in_int_range (Int.unsigned i1 - Int.unsigned i2) ->
      promotable_op Osub (Vint i1 :: Vint i2 :: nil)
  | promotable_shl i1 i2:
      Int.ltu i2 Int.iwordsize = true ->
      in_int_range (Z.shiftl (Int.unsigned i1) (Int.unsigned i2)) ->
      promotable_op Oshl (Vint i1 :: Vint i2 :: nil)
  | promotable_shlimm i1 n:
      Int.ltu n Int.iwordsize = true ->
      in_int_range (Z.shiftl (Int.unsigned i1) (Int.unsigned n)) ->
      promotable_op (Oshlimm n) (Vint i1 :: nil)
  | promote_cast32s i1:
      in_int_pos_range (Int.unsigned i1) ->
      promotable_op Ocast32signed (Vint i1 :: nil)
  | promote_cast32u i1:
      promotable_op Ocast32unsigned (Vint i1 :: nil)
  .


Definition promote_condition (cond : condition) : option condition :=
  match cond with
  | Ccomp     c   => Some (Ccompl     c)
  | Ccompu    c   => Some (Ccomplu    c)
  | Ccompimm  c n => Some (Ccomplimm  c (promote n))
  | Ccompuimm c n => Some (Ccompluimm c (promote n))
  | _ => None
  end.

Inductive promotable_condition : condition -> list val -> Prop :=
  | promotable_comp c i1 i2:
      in_int_pos_range (Int.unsigned i1) ->
      in_int_pos_range (Int.unsigned i2) ->
      promotable_condition (Ccomp c) (Vint i1 :: Vint i2 :: nil)
  | promotable_compu c i1 i2:
      promotable_condition (Ccompu c) (Vint i1 :: Vint i2 :: nil)
  | promotable_compimm c i1 n:
      in_int_pos_range (Int.unsigned i1) ->
      in_int_pos_range (Int.unsigned n) ->
      promotable_condition (Ccompimm c n) (Vint i1 :: nil)
  | promotable_compuimm c i1 n:
      promotable_condition (Ccompuimm c n) (Vint i1 :: nil).


Definition promote_val (v : val) : val :=
  match v with
  | Vint i => Vlong (promote i)
  | _ => v
  end.

Definition promote_valb (a : bool * val) : val :=
  let (p, v) := a in
  if p then promote_val v else v.

Lemma ltu_wordsize_64 [i]
  (H : Int.ltu i Int.iwordsize = true):
  Int.ltu i Int64.iwordsize' = true.
Proof.
  apply zlt_true.
  apply Int.ltu_inv in H.
  assert (Int.unsigned Int.iwordsize <= Int.unsigned Int64.iwordsize'). {
    unfold Int.iwordsize, Int64.iwordsize'.
    rewrite !Int.unsigned_repr; cbn; lia.
  }
  lia.
Qed.

Lemma promote_op_sound F V ge sp (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) m v
  (PBL  : promotable_op op vl)
  (POP  : promote_op op = OpProm op' pargs pres)
  (EVAL : @eval_operation F V ge sp op vl m = Some v):
  eval_operation ge sp op' (map promote_valb (combine pargs vl)) m = Some (promote_valb (pres, v)).
Proof.
  destruct PBL; injection POP as <- <- <-; simpl;
    simpl in EVAL; try (injection EVAL as <-; simpl).
  - reflexivity.
  - unfold Int.add, Int64.add, promote.
    rewrite Int.unsigned_repr, !Int64.unsigned_repr
      by (auto using Int64.int_unsigned_range).
    reflexivity.
  - unfold Int.add, Int64.add, promote.
    rewrite Int.unsigned_repr, !Int64.unsigned_repr
      by (auto using Int64.int_unsigned_range).
    reflexivity.
  - unfold Int.sub, Int64.sub, promote.
    rewrite Int.unsigned_repr, !Int64.unsigned_repr
      by (auto using Int64.int_unsigned_range).
    reflexivity.
  - rewrite H, (ltu_wordsize_64 H); simpl.
    unfold Int.shl, Int64.shl', promote.
    rewrite Int.unsigned_repr, Int64.unsigned_repr
      by (auto using Int64.int_unsigned_range).
    reflexivity.
  - rewrite H, (ltu_wordsize_64 H); simpl.
    unfold Int.shl, Int64.shl', promote.
    rewrite Int.unsigned_repr, Int64.unsigned_repr
      by (auto using Int64.int_unsigned_range).
    reflexivity.
  - rewrite <- promote_signed_eq, Int64.repr_signed by assumption.
    reflexivity.
  - rewrite <- promote_unsigned_eq, Int64.repr_unsigned.
    reflexivity.
Qed.

Definition cmp_Z (c : comparison) (x y : Z) : bool :=
  match c with
  | Ceq => zeq x y
  | Cne => negb (zeq x y)
  | Clt => if zlt x y then true else false
  | Cle => negb (if zlt y x then true else false)
  | Cgt => if zlt y x then true else false
  | Cge => negb (if zlt x y then true else false)
  end.

Lemma int_cmp_Z c x y:
  Int.cmp c x y = cmp_Z c (Int.signed x) (Int.signed y).
Proof.
  case c; simpl; rewrite ?Int.signed_eq; reflexivity.
Qed.

Lemma int_cmpu_Z c x y:
  Int.cmpu c x y = cmp_Z c (Int.unsigned x) (Int.unsigned y).
Proof.
  reflexivity.
Qed.

Lemma int64_cmp_Z c x y:
  Int64.cmp c x y = cmp_Z c (Int64.signed x) (Int64.signed y).
Proof.
  case c; simpl; rewrite ?Int64.signed_eq; reflexivity.
Qed.

Lemma int64_cmpu_Z c x y:
  Int64.cmpu c x y = cmp_Z c (Int64.unsigned x) (Int64.unsigned y).
Proof.
  reflexivity.
Qed.

Lemma promote_condition_sound (cond cond' : condition) (vl : list val) m b
  (PBL  : promotable_condition cond vl)
  (PCD  : promote_condition cond = Some cond')
  (EVAL : @eval_condition cond vl m = Some b):
  eval_condition cond' (map promote_val vl) m = Some b.
Proof.
  destruct PBL; injection PCD as <-; simpl;
    simpl in EVAL; try (injection EVAL as <-; simpl).
  - rewrite int_cmp_Z, int64_cmp_Z.
    rewrite !promote_signed_eq by assumption.
    reflexivity.
  - rewrite int_cmpu_Z, int64_cmpu_Z.
    rewrite !promote_unsigned_eq by assumption.
    reflexivity.
  - rewrite int_cmp_Z, int64_cmp_Z.
    rewrite !promote_signed_eq by assumption.
    reflexivity.
  - rewrite int_cmpu_Z, int64_cmpu_Z.
    rewrite !promote_unsigned_eq by assumption.
    reflexivity.
Qed.
