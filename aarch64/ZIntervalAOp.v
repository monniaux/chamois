Require Import Coqlib Compopts.
Require Import AST Integers Floats Values Memory Globalenvs.
Require Import Op RTL ZIntervalDomain.

Definition filter_static_condition (cond: condition) (vl: list ival): list ival :=
  match cond, vl with
  | (Ccomp cmp), v1 :: v2 :: nil =>
      let v' := filter_cmp cmp v1 v2 in
      (fst v') :: (snd v') :: nil
  | (Ccompimm cmp imm), v1 :: nil =>
      let v' := filter_cmp cmp v1 (intconst imm) in
      (fst v') :: nil
  | (Ccompu cmp), v1 :: v2 :: nil =>
      let v' := filter_cmpu cmp v1 v2 in
      (fst v') :: (snd v') :: nil
  | (Ccompuimm cmp imm), v1 :: nil =>
      let v' := filter_cmpu cmp v1 (intconst imm) in
      (fst v') :: nil
  | (Ccompl cmp), v1 :: v2 :: nil =>
      let v' := filter_cmpl cmp v1 v2 in
      (fst v') :: (snd v') :: nil
  | (Ccomplimm cmp imm), v1 :: nil =>
      let v' := filter_cmpl cmp v1 (longconst imm) in
      (fst v') :: nil
  | (Ccomplu cmp), v1 :: v2 :: nil =>
      let v' := filter_cmplu cmp v1 v2 in
      (fst v') :: (snd v') :: nil
  | (Ccompluimm cmp imm), v1 :: nil =>
      let v' := filter_cmplu cmp v1 (longconst imm) in
      (fst v') :: nil
  | _, _ => vl
  end.

Theorem filter_static_condition_sound:
  forall cond vargs m aargs
         (MATCH : list_forall2 vmatch vargs aargs)
         (COND : (eval_condition cond vargs m) = Some true),
     (list_forall2 vmatch vargs (filter_static_condition cond aargs)).
Proof.
  destruct cond; intros; cbn; trivial.
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. inv H5. cbn in COND.
    pose proof (filter_cmp_sound _ _ _ _ _ H2 H4 COND) as SOUND.
    destruct filter_cmp as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. inv H5. cbn in COND.
    pose proof (filter_cmpu_sound _ _ _ _ _ _ H2 H4 COND) as SOUND.
    destruct filter_cmpu as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. cbn in COND.
    pose proof (intconst_sound n) as CONST.
    pose proof (filter_cmp_sound _ _ _ _ _ H2 CONST COND) as SOUND.
    destruct filter_cmp as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. cbn in COND.
    pose proof (intconst_sound n) as CONST.
    pose proof (filter_cmpu_sound _ _ _ _ _ _ H2 CONST COND) as SOUND.
    destruct filter_cmpu as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. inv H5. cbn in COND.
    pose proof (filter_cmpl_sound _ _ _ _ _ H2 H4 COND) as SOUND.
    destruct filter_cmpl as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. inv H5. cbn in COND.
    pose proof (filter_cmplu_sound _ _ _ _ _ _ H2 H4 COND) as SOUND.
    destruct filter_cmplu as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. cbn in COND.
    pose proof (longconst_sound n) as CONST.
    pose proof (filter_cmpl_sound _ _ _ _ _ H2 CONST COND) as SOUND.
    destruct filter_cmpl as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
  - destruct aargs ; [assumption | idtac];
    destruct aargs ; [idtac | assumption].
    inv MATCH. inv H3. cbn in COND.
    pose proof (longconst_sound n) as CONST.
    pose proof (filter_cmplu_sound _ _ _ _ _ _ H2 CONST COND) as SOUND.
    destruct filter_cmplu as (a1' & a0').
    destruct SOUND as (SOUND1 & SOUND0).
    repeat (constructor; cbn; trivial).
Qed.

Definition eval_static_operation (op: operation) (vl: list ival): ival :=
  match op, vl with
  | Omove, v1::nil => v1
  | Ocopy _, v1::v2::nil => Itop
  | Ointconst n, nil => intconst n
  | Olongconst n, nil => longconst n
  | _, _ => Ibot
  end.
