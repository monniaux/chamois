Require Import Coqlib Values Integers Op.
Require Import ZIntervalDomain.

Definition promote (sgn : bool) (n : int) : int64 :=
  Int64.repr (if sgn then Int.signed n else Int.unsigned n).

(* = if sgn then Val.longofint v else Val.longofintu v *)
Definition promote_val (sgn : bool) (v : val) : val :=
  match v with
  | Vint i => Vlong (promote sgn i)
  | _ => Vundef
  end.

Definition promote_valb (sgn : bool) (a : bool * val) : val :=
  let (p, v) := a in
  if p then promote_val sgn v else v.

Definition in_int_range (x : Z) : Prop :=
  0 <= x <= Int.max_unsigned.

Definition in_int_pos_range (x : Z) : Prop :=
  0 <= x <= Int.max_signed.

(* [mk_op_prom usg sgn args res] means when [usg = Some op'] (resp. [sgn = Some op']) that the operator
   can be promoted by:
   - replacing the operation by [op']
   - doing an unsigned (resp. signed) promotion of the arguments for wich [args] is true
   - the returned value is promoted as unsigned (resp signed) iff [res]. *)
Record op_promotion : Set := mk_op_prom {
  op_prom_usg  : option operation;
  op_prom_sgn  : option operation;
  op_prom_args : list bool;
  op_prom_res  : bool
}.

Definition op_prom_sgb (sgn : bool) (prom : op_promotion) : option operation :=
  if sgn then prom.(op_prom_sgn) else prom.(op_prom_usg).

Definition op_prom_None: op_promotion :=
  mk_op_prom None None nil false.

(* For the conditions, all arguments are promoted. *)
Record cond_promotion : Set := mk_cond_prom {
  cond_prom_usg : option condition;
  cond_prom_sgn : option condition;
}.

Definition cond_prom_sgb (sgn : bool) (prom : cond_promotion) : option condition :=
  if sgn then prom.(cond_prom_sgn) else prom.(cond_prom_usg).

Definition cond_prom_None: cond_promotion :=
  mk_cond_prom None None.

Definition promotable_op [F V] ge sp m (sgn : bool)
    (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) : Prop :=
  if_Some (@eval_operation F V ge sp op vl m) (fun v =>
    eval_operation ge sp op' (map (promote_valb sgn) (combine pargs vl)) m = Some (promote_valb sgn (pres, v))).

Definition promotable_op_strong [F V] ge sp m (sgn : bool)
    (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) : Prop :=
  eval_operation ge sp op' (map (promote_valb sgn) (combine pargs vl)) m =
  option_map (fun v => promote_valb sgn (pres, v)) (@eval_operation F V ge sp op vl m).

Definition sound_op_promotion
  (P : forall (sgn : bool) (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val), Prop)
  (op : operation) (prom : op_promotion) (vl : list val) : Prop :=
  forall sgn : bool,
    if_Some (op_prom_sgb sgn prom) (fun op' => P sgn op op' prom.(op_prom_args) prom.(op_prom_res) vl).

Lemma sound_op_promotion_None P op vl:
  sound_op_promotion P op op_prom_None vl.
Proof.
  intros [|]; constructor.
Qed.

Definition promotable_cond m (sgn : bool) (cond cond' : condition) (vl : list val) : Prop :=
  if_Some (eval_condition cond vl m) (fun b =>
    eval_condition cond' (map (promote_val sgn) vl) m = Some b).

Definition promotable_cond_strong m (sgn : bool) (cond cond' : condition) (vl : list val) : Prop :=
  eval_condition cond' (map (promote_val sgn) vl) m = eval_condition cond vl m.

Definition sound_cond_promotion
  (P : forall (sgn : bool) (con cond' : condition) (vl : list val), Prop)
  (cond : condition) (prom : cond_promotion) (vl : list val) : Prop :=
  forall sgn : bool,
    if_Some (cond_prom_sgb sgn prom) (fun cond' => P sgn cond cond' vl).

Lemma sound_cond_promotion_None P cond vl:
  sound_cond_promotion P cond cond_prom_None vl.
Proof.
  intros [|]; constructor.
Qed.

(* Some lemmas and auxiliary definitions for IntPromotion.v *)

Lemma int64_int_signed_range (i : int):
  Int64.min_signed <= Int.signed i <= Int64.max_signed.
Proof.
  specialize (Int.signed_range i).
  assert (Int64.min_signed <= Int.min_signed) by (cbn; lia).
  assert (Int64.max_signed >= Int.max_signed) by (cbn; lia).
  lia.
Qed.

Lemma promote_unsigned_eq i:
  Int64.unsigned (promote false i) = Int.unsigned i.
Proof.
  unfold promote.
  rewrite Int64.unsigned_repr by apply Int64.int_unsigned_range.
  reflexivity.
Qed.

Lemma promote_signed_eq i:
  Int64.signed (promote true i) = Int.signed i.
Proof.
  unfold promote.
  rewrite Int64.signed_repr by apply int64_int_signed_range.
  reflexivity.
Qed.

Lemma promote_pos_eq i:
  in_int_pos_range (Int.unsigned i) ->
  promote false i = promote true i.
Proof.
  intros [_ Lt].
  unfold promote; f_equal.
  symmetry. apply Int.signed_eq_unsigned. assumption.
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
