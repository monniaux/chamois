Require Import Coqlib.
Require Import Op.
Require Import Values Integers.
Require Import IntPromotionCommon.
Require Import ZIntervalDomain.
Require Import OptionMonad.
Import ListNotations.

Definition promote_op (op : operation) : op_promotion :=
  match op with
  | Omove           => OpProm Omove [true] true
  | Ointconst n     => OpProm (Olongconst (promote n)) [] true
  | Oadd            => OpProm Oaddl [true; true] true
  | Oaddimm n       => OpProm (Oaddlimm (promote n)) [true] true
  | Osub            => OpProm Osubl [true; true] true
  | Oshl            => OpProm Oshll [true; false] true
  | Oshlimm n       => OpProm (Oshllimm n) [true] true
  | Ocast32signed   => OpProm Omove [true] false
  | Ocast32unsigned => OpProm Omove [true] false
  | _ => OpNoProm
  end.

Inductive promotable_op0 : operation -> list val -> Prop :=
  | promotable_move x:
      promotable_op0 Omove [x]
  | promotable_intconst n:
      promotable_op0 (Ointconst n) []
  (* We do not handle the pointer + integer case since the promotion is only useful for a 64 bit architecture *)
  | promotable_add i1 i2:
      in_int_range (Int.unsigned i1 + Int.unsigned i2) ->
      promotable_op0 Oadd [Vint i1; Vint i2]
  | promotable_addimm i1 n:
      in_int_range (Int.unsigned i1 + Int.unsigned n) ->
      promotable_op0 (Oaddimm n) [Vint i1]
  | promotable_sub i1 i2:
      in_int_range (Int.unsigned i1 - Int.unsigned i2) ->
      promotable_op0 Osub [Vint i1; Vint i2]
  | promotable_shl i1 i2:
      Int.ltu i2 Int.iwordsize = true ->
      in_int_range (Z.shiftl (Int.unsigned i1) (Int.unsigned i2)) ->
      promotable_op0 Oshl [Vint i1; Vint i2]
  | promotable_shlimm i1 n:
      Int.ltu n Int.iwordsize = true ->
      in_int_range (Z.shiftl (Int.unsigned i1) (Int.unsigned n)) ->
      promotable_op0 (Oshlimm n) [Vint i1]
  | promote_cast32s i1:
      in_int_pos_range (Int.unsigned i1) ->
      promotable_op0 Ocast32signed [Vint i1]
  | promote_cast32u i1:
      promotable_op0 Ocast32unsigned [Vint i1]
  .

Lemma int_unsigned_pos n:
  0 <=? Int.unsigned n = true.
Proof.
  apply Z.leb_le; apply Int.unsigned_range.
Qed.

Definition is_promotable_op (op : operation) (args : list ival) : bool :=
  match op, args with
  | Omove,           [x]                => true
  | Ointconst n,     []                 => true
  | Oadd,            [Iint i1; Iint i2] => is_in_int_range (Itv.add (Itv32.mod_itv i1) (Itv32.mod_itv i2))
  | Oaddimm n,       [Iint i1]          => is_in_int_range (Itv.add (Itv32.mod_itv i1) (Itv.intconst (Int.unsigned n)))
  | Osub,            [Iint i1; Iint i2] => is_in_int_range (Itv.sub (Itv32.mod_itv i1) (Itv32.mod_itv i2))
  | Oshl,            [Iint i1; Iint i2] => zlt (Itv.itv_hi (Itv32.mod_itv i2)) Int.zwordsize &&
                                           is_in_int_range (Itv.shl (Itv32.mod_itv i1) (Itv32.mod_itv i2)
                                                                    (Itv32.mod_lo  i1) (Itv32.mod_lo  i2))
  | Oshlimm n,       [Iint i1]          => Int.ltu n Int.iwordsize &&
                                           is_in_int_range (Itv.shl (Itv32.mod_itv i1) (Itv.intconst (Int.unsigned n))
                                                                    (Itv32.mod_lo  i1) (int_unsigned_pos _))
  | Ocast32signed,   [Iint i1]          => is_int_pos i1
  | Ocast32unsigned, [Iint i1]          => true
  | _, _ => false
  end.


Definition promote_condition (cond : condition) : option condition :=
  match cond with
  | Ccomp     c   => Some (Ccompl     c)
  | Ccompu    c   => Some (Ccomplu    c)
  | Ccompimm  c n => Some (Ccomplimm  c (promote n))
  | Ccompuimm c n => Some (Ccompluimm c (promote n))
  | _ => None
  end.

Inductive promotable_condition0 : condition -> list val -> Prop :=
  | promotable_comp c i1 i2:
      in_int_pos_range (Int.unsigned i1) ->
      in_int_pos_range (Int.unsigned i2) ->
      promotable_condition0 (Ccomp c) [Vint i1; Vint i2]
  | promotable_compu c i1 i2:
      promotable_condition0 (Ccompu c) [Vint i1; Vint i2]
  (* On a 64bit architecture, compu returns Vundef if one of its arguments is not a Vint *)
  | promotable_compu_a64 c x1 x2
      (A64: Archi.ptr64 = true):
      promotable_condition0 (Ccompu c) [x1; x2]
  | promotable_compimm c i1 n:
      in_int_pos_range (Int.unsigned i1) ->
      in_int_pos_range (Int.unsigned n) ->
      promotable_condition0 (Ccompimm c n) [Vint i1]
  | promotable_compuimm c i1 n:
      promotable_condition0 (Ccompuimm c n) [Vint i1]
  | promotable_compuimm_a64 c x1 n
      (A64: Archi.ptr64 = true):
      promotable_condition0 (Ccompuimm c n) [x1].

Definition is_Iint (v : ival): bool :=
  match v with
  | Iint _ => true
  | _ => false
  end.

Lemma inv_is_Iint v:
  is_Iint v = true -> exists i, v = Iint i.
Proof.
  case v; try discriminate 1; eauto.
Qed.

Definition is_promotable_condition (cond : condition) (args : list ival) : bool :=
  match cond, args with
  | Ccomp     c,   [Iint i1; Iint i2] => is_int_pos i1 && is_int_pos i2
  | Ccompu    c,   [x1; x2]           =>
      Archi.ptr64 || (is_Iint x1 && is_Iint x2)
  | Ccompimm  c n, [Iint i1]          => is_int_pos i1 && is_imm_pos n
  | Ccompuimm c n, [x1]               =>
      Archi.ptr64 || is_Iint x1
  | _,_ => false
  end.

(** Soundness *)

Lemma promotable_op0_sound F V ge sp (op op' : operation) (pargs : list bool) (pres : bool) (vl : list val) m v
  (PBL  : promotable_op0 op vl)
  (POP  : promote_op op = OpProm op' pargs pres)
  (EVAL : @eval_operation F V ge sp op vl m = Some v):
  eval_operation ge sp op' (map promote_valb (combine pargs vl)) m = Some (promote_valb (pres, v)).
Proof.
  destruct PBL; injection POP as <- <- <-; simpl;
    simpl in EVAL; try (injection EVAL as <-; simpl).
  - reflexivity.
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

Local Ltac TAC_is_promotable PROM :=
  simpl in PROM; try discriminate PROM;
  repeat (match goal with
          | PROM : context f [match ?arg with |_ => _ end] |- _ =>
              destruct arg; try discriminate PROM
          end);
  repeat match goal with H : _ || _ = true |- _ => case (orb_true_elim _ _ H) as [|]; clear H end;
  InvBooleans;
  repeat (match goal with
          | H : is_Iint _ = true   |- _ => apply inv_is_Iint in H as (? & ?); subst
          | H : list_forall2 _ _ _ |- _ => inv H
          | H : vmatch _ (Iint _)  |- _ => inversion H; subst; revert H
          end).

Lemma is_promotable_op_sound op args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PROM  : is_promotable_op op iargs = true):
  promotable_op0 op args.
Proof.
  destruct op; TAC_is_promotable PROM;
    try solve [constructor; eauto using is_int_pos_sound].
  - constructor.
    eapply is_in_int_range_sound in PROM. exact PROM.
    apply Itv.zmatch_add; auto.
  - constructor.
    eapply is_in_int_range_sound in PROM. exact PROM.
    apply Itv.zmatch_add; auto using Itv.zmatch_intconst.
  - constructor.
    eapply is_in_int_range_sound in PROM. exact PROM.
    apply Itv.zmatch_sub; auto.
  - constructor.
    + unfold Int.ltu. rewrite zlt_true. reflexivity.
      unfold Int.iwordsize; rewrite Int.unsigned_repr by (cbn; lia).
      apply proj2 in H3.
      lia.
    + eapply is_in_int_range_sound; eauto.
      apply Itv.zmatch_shl; auto.
  - constructor; auto.
    eapply is_in_int_range_sound; eauto.
    apply Itv.zmatch_shl; auto using Itv.zmatch_intconst.
Qed.

Lemma promote_op_sound F V ge sp m op args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PBL   : is_promotable_op op iargs = true):
  exists op' pargs pres,
    promote_op op = OpProm op' pargs pres /\
    @promotable_op F V ge sp m op op' pargs pres args.
Proof.
  exploit is_promotable_op_sound; eauto.
  intro PBL0.
  assert (exists op' pargs pres, promote_op op = OpProm op' pargs pres) as (? & ? & ? & ?)
    by (inversion PBL0; repeat econstructor).
  eexists _, _, _; split. eassumption.
  unfold promotable_op; intros. apply if_Some_iff; intros.
  eapply promotable_op0_sound; eassumption.
Qed.

Lemma promotable_condition0_sound (cond cond' : condition) (vl : list val) m b
  (PBL  : promotable_condition0 cond vl)
  (PCD  : promote_condition cond = Some cond')
  (EVAL : eval_condition cond vl m = Some b):
  eval_condition cond' (map promote_val vl) m = Some b.
Proof.
  destruct PBL; injection PCD as <-; simpl;
    try (
      revert EVAL; simpl; unfold Val.cmpu_bool; rewrite A64;
      repeat (autodestruct; intros _); intro);
    simpl in EVAL; try (injection EVAL as <-; simpl);
    rewrite ?int_cmp_Z, ?int_cmpu_Z, ?int64_cmp_Z, ?int64_cmpu_Z;
    first [ rewrite !promote_signed_eq   by assumption
          | rewrite !promote_unsigned_eq by assumption ];
    reflexivity.
Qed.

Lemma is_promotable_condition_sound cond args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PROM  : is_promotable_condition cond iargs = true):
  promotable_condition0 cond args.
Proof.
  destruct cond; TAC_is_promotable PROM;
    constructor; solve [eauto using is_int_pos_sound, is_imm_pos_sound].
Qed.

Lemma promote_condition_sound m cond args iargs
  (MATCH : list_forall2 vmatch args iargs)
  (PBL   : is_promotable_condition cond iargs = true):
  exists cond',
    promote_condition cond = Some cond' /\
    promotable_condition m cond cond' args.
Proof.
  exploit is_promotable_condition_sound; eauto.
  intro PBL0.
  assert (exists cond', promote_condition cond = Some cond') as (? & ?)
    by (inversion PBL0; repeat econstructor).
  eexists; split. eassumption.
  unfold promotable_condition; intros. apply if_Some_iff; intros.
  eapply promotable_condition0_sound; eassumption.
Qed.


Global Opaque promote_op        is_promotable_op
              promote_condition is_promotable_condition.
