Require Import Coqlib Values Integers Op.
Require Import ZIntervalDomain.

(* NB: using an usigned extension, since the interval domain reason about the unsigned values. *)
Definition promote (n : int) : int64 :=
  Int64.repr (Int.unsigned n).

(* = Val.longofintu *)
Definition promote_val (v : val) : val :=
  match v with
  | Vint i => Vlong (promote i)
  | _ => Vundef
  end.

Definition promote_valb (a : bool * val) : val :=
  let (p, v) := a in
  if p then promote_val v else v.

Definition in_int_range (x : Z) : Prop :=
  0 <= x <= Int.max_unsigned.

Definition in_int_pos_range (x : Z) : Prop :=
  0 <= x <= Int.max_signed.

Inductive op_promotion : Set :=
  | OpProm (op' : operation) (args : list bool) (res : bool)
  | OpNoProm.

Definition promotable_op [F V] ge sp m
    (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) : Prop :=
  if_Some (@eval_operation F V ge sp op vl m) (fun v =>
    eval_operation ge sp op' (map promote_valb (combine pargs vl)) m = Some (promote_valb (pres, v))).

Definition promotable_op_strong [F V] ge sp m
    (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) : Prop :=
  eval_operation ge sp op' (map promote_valb (combine pargs vl)) m =
  option_map (fun v => promote_valb (pres, v)) (@eval_operation F V ge sp op vl m).

Definition promotable_condition m (cond cond' : condition) (vl : list val) : Prop :=
  if_Some (eval_condition cond vl m) (fun b =>
    eval_condition cond' (map promote_val vl) m = Some b).

Definition promotable_condition_strong m (cond cond' : condition) (vl : list val) : Prop :=
  eval_condition cond' (map promote_val vl) m = eval_condition cond vl m.

(* Some lemmas and auxiliary definitions for IntPromotion.v *)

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

Module Itv   := Interval.
Module Itv32 := Int_Modulus_Interval.

Definition is_in_int_range (itv : Interval.t) : bool :=
  (0 <=? Itv.itv_lo itv) && (Itv.itv_hi itv <=? Int.max_unsigned).

Lemma is_in_int_range_sound i itv:
  Itv.zmatch i itv ->
  is_in_int_range itv = true ->
  in_int_range i.
Proof.
  intros [LO HI] H.
  apply andb_true_iff in H as (LO' & HI'); apply Zle_bool_imp_le in LO', HI'.
  split; etransitivity; eassumption.
Qed.

Definition is_int_pos (itv : Itv32.t) : bool :=
  itv.(Itv32.mod_itv).(Itv.itv_hi) <=? Int.max_signed.

Lemma is_int_pos_sound i itv:
  vmatch (Vint i) (Iint itv) ->
  is_int_pos itv = true ->
  in_int_pos_range (Int.unsigned i).
Proof.
  inversion 1; subst. case H2 as [LO HI].
  intro Le; apply Zle_bool_imp_le in Le.
  specialize (Itv32.mod_lo itv) as LO'.
  apply Zle_bool_imp_le in LO'.
  split; etransitivity; eassumption.
Qed.

Definition is_imm_pos (n : int) : bool :=
  let n := Int.unsigned n in
  n <=? Int.max_signed.

Lemma is_imm_pos_sound n:
  is_imm_pos n = true ->
  in_int_pos_range (Int.unsigned n).
Proof.
  split.
  - apply Int.unsigned_range.
  - apply Z.leb_le. assumption.
Qed.
