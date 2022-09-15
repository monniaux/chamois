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
  | Ocopy ty, v1::v2::nil => any_int
  | Ointconst n, nil => intconst n
  | Olongconst n, nil => longconst n
  | Ofloatconst n, nil => any_int
  | Osingleconst n, nil => any_int
  | Oaddrsymbol id ofs, nil => any_int
  | Oaddrstack ofs, nil => any_int

  | Oshift s a, v1::nil => any_int  
  | Oadd, v1::v2::nil => add v1 v2
  | Oaddshift s a, v1::v2::nil => any_int (* TODO *)
  | Oaddimm n, v1::nil => add v1 (intconst n)
  | Oneg, v1::nil => sub (intconst Int.zero) v1
  | Onegshift s a, v1::nil => any_int (* TODO *)
  | Osub, v1::v2::nil => sub v1 v2
  | Osubshift s a, v1::v2::nil => any_int (* TODO *)
  | Omul, v1::v2::nil => mul v1 v2
  | Omuladd, v1::v2::v3::nil => add v1 (mul v2 v3)
  | Omulsub, v1::v2::v3::nil => sub v1 (mul v2 v3)
  | Odiv, v1::v2::nil => any_int
  | Odivu, v1::v2::nil => any_int
  | Oand, v1::v2::nil => any_int
  | Oandshift s a, v1::v2::nil => any_int
  | Oandimm n, v1::nil => any_int
  | Oor, v1::v2::nil => any_int
  | Oorshift s a, v1::v2::nil => any_int
  | Oorimm n, v1::nil => any_int
  | Oxor, v1::v2::nil => any_int
  | Oxorshift s a, v1::v2::nil => any_int
  | Oxorimm n, v1::nil => any_int
  | Onot, v1::nil => any_int
  | Onotshift s a, v1::nil => any_int
  | Obic, v1::v2::nil => any_int
  | Obicshift s a, v1::v2::nil => any_int
  | Oorn, v1::v2::nil => any_int
  | Oornshift s a, v1::v2::nil => any_int
  | Oeqv, v1::v2::nil => any_int
  | Oeqvshift s a, v1::v2::nil => any_int
  | Oshl, v1::v2::nil => any_int
  | Oshr, v1::v2::nil => any_int
  | Oshru, v1::v2::nil => any_int
  | Oshrximm n, v1::nil => any_int
  | Ozext s, v1::nil => any_int (* TODO *)
  | Osext s, v1::nil => any_int (* TODO *)
  | Oshlzext s a, v1::nil => any_int
  | Oshlsext s a, v1::nil => any_int
  | Ozextshr a s, v1::nil => any_int
  | Osextshr a s, v1::nil => any_int

  | Oshiftl s a, v1::nil => any_long
  | Oextend x a, v1::nil => any_long (* TODO *)
  | Omakelong, v1::v2::nil => any_long (* TODO *)
  | Olowlong, v1::nil => any_int
  | Ohighlong, v1::nil => any_int
  | Oaddl, v1::v2::nil => addl v1 v2
  | Oaddlshift s a, v1::v2::nil => any_long (* TODO *)
  | Oaddlext x a, v1::v2::nil => any_long (* TODO *)
  | Oaddlimm n, v1::nil => addl v1 (longconst n)
  | Onegl, v1::nil => subl (longconst Int64.zero) v1
  | Oneglshift s a, v1::nil => any_long (* TODO *)
  | Osubl, v1::v2::nil => subl v1 v2
  | Osublshift s a, v1::v2::nil => any_long (* TODO *)
  | Osublext x a, v1::v2::nil => any_long (* TODO *)
  | Omull, v1::v2::nil => mull v1 v2
  | Omulladd, v1::v2::v3::nil => addl v1 (mull v2 v3)
  | Omullsub, v1::v2::v3::nil => subl v1 (mull v2 v3)
  | Omullhs, v1::v2::nil => any_long
  | Omullhu, v1::v2::nil => any_long
  | Odivl, v1::v2::nil => any_long
  | Odivlu, v1::v2::nil => any_long
  | Oandl, v1::v2::nil => any_long
  | Oandlshift s a, v1::v2::nil => any_long
  | Oandlimm n, v1::nil => any_long
  | Oorl, v1::v2::nil => any_long
  | Oorlshift s a, v1::v2::nil => any_long
  | Oorlimm n, v1::nil => any_long
  | Oxorl, v1::v2::nil => any_long
  | Oxorlshift s a, v1::v2::nil => any_long
  | Oxorlimm n, v1::nil => any_long
  | Onotl, v1::nil => any_long
  | Onotlshift s a, v1::nil => any_long
  | Obicl, v1::v2::nil => any_long
  | Obiclshift s a, v1::v2::nil => any_long
  | Oornl, v1::v2::nil => any_long
  | Oornlshift s a, v1::v2::nil => any_long
  | Oeqvl, v1::v2::nil => any_long
  | Oeqvlshift s a, v1::v2::nil => any_long
  | Oshll, v1::v2::nil => any_long
  | Oshrl, v1::v2::nil => any_long
  | Oshrlu, v1::v2::nil => any_long
  | Oshrlximm n, v1::nil => any_long
  | Ozextl s, v1::nil => any_long
  | Osextl s, v1::nil => any_long
  | Oshllzext s a, v1::nil => any_long
  | Oshllsext s a, v1::nil => any_long
  | Ozextshrl a s, v1::nil => any_long
  | Osextshrl a s, v1::nil => any_long

  | Onegf, v1::nil => Itop
  | Oabsf, v1::nil => Itop
  | Oaddf, v1::v2::nil => Itop
  | Osubf, v1::v2::nil => Itop
  | Omulf, v1::v2::nil => Itop
  | Odivf, v1::v2::nil => Itop

  | Onegfs, v1::nil => Itop
  | Oabsfs, v1::nil => Itop
  | Oaddfs, v1::v2::nil => Itop
  | Osubfs, v1::v2::nil => Itop
  | Omulfs, v1::v2::nil => Itop
  | Odivfs, v1::v2::nil => Itop

  | Osingleoffloat, v1::nil => Itop
  | Ofloatofsingle, v1::nil => Itop
  | Ointoffloat, v1::nil => Itop
  | Ointuoffloat, v1::nil => Itop
  | Ofloatofint, v1::nil => Itop
  | Ofloatofintu, v1::nil => Itop
  | Ointofsingle, v1::nil => Itop
  | Ointuofsingle, v1::nil => Itop
  | Osingleofint, v1::nil => Itop
  | Osingleofintu, v1::nil => Itop
  | Olongoffloat, v1::nil => Itop
  | Olonguoffloat, v1::nil => Itop
  | Ofloatoflong, v1::nil => Itop
  | Ofloatoflongu, v1::nil => Itop
  | Olongofsingle, v1::nil => Itop
  | Olonguofsingle, v1::nil => Itop
  | Osingleoflong, v1::nil => Itop
  | Osingleoflongu, v1::nil => Itop

  | Ocmp c, _ => any_int (* TODO *)
  | Osel c ty, v1::v2::vl => Itop (* TODO *)

  | Obits_of_single, v1::nil => any_int
  | Obits_of_float, v1::nil => any_long
  | Osingle_of_bits, v1::nil => Itop
  | Ofloat_of_bits, v1::nil => Itop

  | _, _ => Ibot
  end.
