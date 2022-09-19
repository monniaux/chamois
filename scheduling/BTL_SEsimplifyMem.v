Require Import Coqlib AST Values Integers Memory.
Require Import RelationClasses.
Require Import OptionMonad.
Require Import Op.
Require Import BTL_SEtheory.
Require Import BTL_SEsimuref.

Import SvalNotations.
Local Open Scope lazy_bool_scope.


Ltac replace_by x y tc :=
  match goal with |- context G[x] =>
      let Gx := context G[x] in
      let Gy := context G[y] in
      replace Gx with Gy; [|tc]
  end.


(*** Semantic justification of the rules *)

Section LemmasMemory. (* -- Some additionnal properties of Mem *)

  Lemma store_success_iff chk m b ofs v:
    Mem.store chk m b ofs v <> None <-> Mem.valid_access m chk b ofs Writable.
  Proof.
    split; intro H.
    - case Mem.store as [|] eqn:STORE. 2:congruence.
      eapply Mem.store_valid_access_3. eauto.
    - eapply Mem.valid_access_store in H as [? ->].
      congruence.
  Qed.

  Lemma store_fail_iff chk m b ofs v:
    Mem.store chk m b ofs v = None <-> ~Mem.valid_access m chk b ofs Writable.
  Proof.
    rewrite <- (not_iff_compat (store_success_iff chk m b ofs v)).
    destruct Mem.store; split; intro H1; try congruence.
    exfalso. apply H1. intro. congruence.
  Qed.
  
  Lemma load_success_iff chk m b ofs:
    Mem.load chk m b ofs <> None <-> Mem.valid_access m chk b ofs Readable.
  Proof.
    split; intro H.
    - case Mem.load as [|] eqn:LOAD. 2:congruence.
      eapply Mem.load_valid_access. eauto.
    - eapply Mem.valid_access_load in H as [? ->].
      congruence.
  Qed.

  Lemma perm_store_iff [chunk m1 b ofs v m2]:
    Mem.store chunk m1 b ofs v = Some m2 ->
    forall (b' : Values.block) (ofs' : Z) (k : perm_kind) (p : permission),
    Mem.perm m1 b' ofs' k p <-> Mem.perm m2 b' ofs' k p.
  Proof.
    split; [eapply Mem.perm_store_1|eapply Mem.perm_store_2]; eassumption.
  Qed.

  Lemma store_valid_access_iff [chunk m1 b ofs v m2]:
    Mem.store chunk m1 b ofs v = Some m2 ->
    forall (chunk' : memory_chunk) (b' : Values.block) (ofs' : Z) (p : permission),
    Mem.valid_access m1 chunk' b' ofs' p <-> Mem.valid_access m2 chunk' b' ofs' p.
  Proof.
    split; [eapply Mem.store_valid_access_1|eapply Mem.store_valid_access_2]; eassumption.
  Qed.

  Section Equiv_on.
    Variable P : Values.block -> Z -> Prop.

    Record mem_equiv_on (m0 m1 : mem) : Prop :=
      mk_mem_equiv_on {
        EQ_PERM : forall b ofs k p, Mem.perm m0 b ofs k p <-> Mem.perm m1 b ofs k p;
        EQ_CTNT : forall b ofs, P b ofs ->
                  Maps.ZMap.get ofs (Maps.PMap.get b (Mem.mem_contents m0)) =
                  Maps.ZMap.get ofs (Maps.PMap.get b (Mem.mem_contents m1))
      }.

    Lemma mem_equiv_on_valid_access [m0 m1]:
      mem_equiv_on m0 m1 ->
      forall chk b ofs p,
      Mem.valid_access m0 chk b ofs p <-> Mem.valid_access m1 chk b ofs p.
    Proof.
      intros [PM _]. intros. unfold Mem.valid_access, Mem.range_perm.
      setoid_rewrite PM.
      reflexivity.
    Qed.

    Lemma ZMap_setN_preserve_eq_on ofs vl:
      forall ofs' c0 c1,
      Maps.ZMap.get ofs c0 = Maps.ZMap.get ofs c1 ->
      Maps.ZMap.get ofs (Mem.setN vl ofs' c0) = Maps.ZMap.get ofs (Mem.setN vl ofs' c1).
    Proof.
      induction vl; simpl; intros.
      - assumption.
      - apply IHvl.
        rewrite !Maps.ZMap.gsspec.
        case Maps.ZIndexed.eq as []; auto.
    Qed.

    Lemma store_morph_equiv_on chk m0 m1 b ofs v m0' m1':
      mem_equiv_on m0 m1 ->
      Mem.store chk m0 b ofs v = Some m0' ->
      Mem.store chk m1 b ofs v = Some m1' ->
      mem_equiv_on m0' m1'.
    Proof.
      intros [PM CT] S0 S1. constructor.
      - intros.
        rewrite <- (perm_store_iff S0), <- (perm_store_iff S1).
        apply PM.
      - intros b' ofs' HP.
        apply CT in HP as CT_EQ.
        apply Mem.store_mem_contents in S0 as ->, S1 as ->.
        rewrite !Maps.PMap.gsspec.
        case peq as [<-|]. 2:apply CT_EQ.
        apply ZMap_setN_preserve_eq_on. exact CT_EQ.
    Qed.

    Lemma store_equiv_on chk m b ofs v m':
      Mem.store chk m b ofs v = Some m' ->
      (forall i : Z, ofs <= i < ofs + size_chunk chk -> ~ P b i) ->
      mem_equiv_on m m'.
    Proof.
      intros HS HP. constructor.
      - eapply perm_store_iff. eassumption.
      - intros b' ofs' P'.
        apply Mem.store_mem_contents in HS. rewrite HS.
        rewrite Maps.PMap.gsspec.
        destruct peq. 2:reflexivity. subst b'.
        symmetry. apply Mem.setN_outside.
        rewrite encode_val_length, <- size_chunk_conv.
        destruct (zlt ofs' ofs); auto.
        destruct (zlt ofs' (ofs + size_chunk chk)); auto.
        elim (HP ofs'). lia. auto.
    Qed.

    Lemma load_equiv_on m0 m1 chk b ofs:
      mem_equiv_on m0 m1 ->
      (forall i, ofs <= i < ofs + size_chunk chk -> P b i) ->
      Mem.load chk m0 b ofs = Mem.load chk m1 b ofs.
    Proof.
      intros EQ HP.
      specialize (load_success_iff chk m0 b ofs).
        rewrite (mem_equiv_on_valid_access EQ).
        rewrite <- load_success_iff.
      case (Mem.load chk m0 b ofs) as [v0|] eqn:L0, (Mem.load chk m1 b ofs) as [v1|] eqn:L1; cycle 1;
        try solve [reflexivity | intros [F0 F1]; exfalso; (apply F0 + apply F1); congruence].
      intros _; apply Mem.load_result in L0 as ->, L1 as ->; do 2 f_equal.
      apply Mem.getN_exten; rewrite <- size_chunk_conv.
      intros; apply EQ; auto.
    Qed.
  End Equiv_on.

  Global Instance mem_equiv_on_Equivalence {P}:
    Equivalence (mem_equiv_on P).
  Proof.
    constructor.
    - constructor; reflexivity.
    - intros m0 m1 H. constructor; symmetry; apply H; auto.
    - intros m0 m1 m2 H0 H1. constructor; (etransitivity; [apply H0|apply H1]); auto.
  Qed.

End LemmasMemory.

Section DisjointnessCriteria.
  Let u := Ptrofs.unsigned.

  (* The syntactic criteria for the disjointness of two chunk relative to a same base.
     This should be the one used by -fprepass-alias-rel *)
  Definition offset_chunk_lt (ofs0 : ptrofs) (chk0 : memory_chunk)
                             (ofs1 : ptrofs) (chk1 : memory_chunk)
    := (u ofs0 + size_chunk chk0) <= u ofs1 /\
       (u ofs1 + size_chunk chk1) <= u ofs0 + Ptrofs.modulus.

  Definition offset_chunk_disjoint (ofs0 : ptrofs) (chk0 : memory_chunk)
                                   (ofs1 : ptrofs) (chk1 : memory_chunk)
    := offset_chunk_lt ofs0 chk0 ofs1 chk1 \/ offset_chunk_lt ofs1 chk1 ofs0 chk0.

  Lemma disjoint_interval_modulo (m : Z) (a b : Z) (al bl : Z) (c : Z):
    0 < m ->
    0 <= al -> 0 <= bl ->
    a + al <= b ->
    b + bl <= a + m ->
    (c + a) mod m + al <= (c + b) mod m \/ (c + b) mod m + bl <= (c + a) mod m.
  Proof.
    intros Hmpos Le0 Le1 Le2 Le3.
    rewrite !Z.mod_eq by lia.
    case (Z_le_lt_eq_dec ((c + a) / m) ((c + b) / m)) as [Wrap|NoWrap].
      { apply Z.div_le_mono; lia. }
    - right.
      assert (Le: (c + a) / m + 1 <= (c + b) / m) by lia.
      apply Zmult_le_compat_l with (p:=m) in Le; lia.
    - left. lia.
  Qed.

  Lemma computed_addr_disjoint (bo : Z) ofs0 chk0 ofs1 chk1:
    offset_chunk_disjoint ofs0 chk0 ofs1 chk1 ->
    (bo + u ofs0) mod Ptrofs.modulus + size_chunk chk0 <= (bo + u ofs1) mod Ptrofs.modulus \/
    (bo + u ofs1) mod Ptrofs.modulus + size_chunk chk1 <= (bo + u ofs0) mod Ptrofs.modulus.
  Proof.
    specialize Ptrofs.modulus_pos as ?.
    specialize (size_chunk_pos chk0) as ?. specialize (size_chunk_pos chk1) as ?.
    intros [Lt|Lt]; [|apply or_comm];
      apply disjoint_interval_modulo; solve [apply Lt|lia].
  Qed.
End DisjointnessCriteria.

Section RewritingRules.

(* This is a particular case of rewrite_load_equiv_on + disjoint_store_smem_equiv_on *)
Lemma rewrite_load_store ctx (sm : smem) (trap : trapping_mode) (chk0 chk1 : memory_chunk)
  (ofs0 ofs1 : ptrofs) (sbase : list_sval) (sv1 : sval)
  hc0 hc1
  (DJ : offset_chunk_disjoint ofs0 chk0 ofs1 chk1):
  let sm' := Sstore sm chk1 (Aindexed ofs1) sbase sv1 hc0 in
  alive (eval_smem ctx sm') ->
  sval_equiv ctx
    (Sload  sm' trap chk0 (Aindexed ofs0) sbase hc1)
    (fSload sm  trap chk0 (Aindexed ofs0) sbase).
Proof.
  simpl.
  case (eval_list_sval ctx sbase) as [[|b[|]]|]; try solve [reflexivity|congruence].
  case (eval_smem      ctx    sm) as [m0|].      2:reflexivity.
  case (eval_sval      ctx   sv1) as [v1|].      2:congruence.
  intros MALIVE.
  assert (b_eq: exists bb bo, b = Vptr bb bo).
    { revert MALIVE. case b as []; simpl; try congruence; eauto. }
  case b_eq as [bb [bo ->]].
  revert MALIVE. unfold Mem.storev. simpl.
  case (Mem.store _ _ _ _)  as [m1|] eqn:EQ_MEM. 2:congruence.
  intros _.
  set (bofs0 := Ptrofs.unsigned _).
  replace (Mem.load chk0 m1 bb bofs0) with (Mem.load chk0 m0 bb bofs0). reflexivity.

  symmetry. eapply Mem.load_store_other. eassumption.
  right.
  unfold bofs0, Ptrofs.add.
  rewrite !Ptrofs.unsigned_repr_eq.
  apply computed_addr_disjoint. assumption.
Qed.

Lemma rewrite_store_store ctx (sm : smem) (chk0 chk1 : memory_chunk)
  (ofs0 ofs1 : ptrofs) (sbase : list_sval) (sv0 sv1 : sval)
  hc0 hc1
  (DJ : offset_chunk_disjoint ofs0 chk0 ofs1 chk1):
  smem_equiv ctx
    (Sstore (Sstore sm chk1 (Aindexed ofs1) sbase sv1 hc1) chk0 (Aindexed ofs0) sbase sv0 hc0)
    (fSstore (fSstore sm chk0 (Aindexed ofs0) sbase sv0) chk1 (Aindexed ofs1) sbase sv1).
Proof.
  simpl; unfold Mem.storev, Val.offset_ptr.
  repeat autodestruct.
  2,3:
    repeat (let H := fresh "H" in intro H; try apply store_fail_iff in H);
    try ((idtac + symmetry); apply store_fail_iff);
    eauto using Mem.store_valid_access_2.
  intros.
  eapply Mem.store_store_other; try eassumption.
  right.
  unfold Ptrofs.add. rewrite !Ptrofs.unsigned_repr_eq.
  apply computed_addr_disjoint. assumption.
Qed.

(* Rules to rewrite the stores under a load, possibly under other stores *)

Inductive smem_equiv_on (P : Values.block -> Z -> Prop) (ctx : iblock_common_context) (sm0 sm1 : smem)
  : Prop
  := Smem_equiv_on m0 m1
      (EVAL_M0 : eval_smem ctx sm0 = Some m0)
      (EVAL_M1 : eval_smem ctx sm1 = Some m1)
      (EQ_ON : mem_equiv_on P m0 m1).

Lemma smem_equiv_on_refl P ctx sm:
  alive (eval_smem ctx sm) ->
  smem_equiv_on P ctx sm sm.
Proof.
  case eval_smem as [m|] eqn:M. 2:congruence.
  exists m m; auto. reflexivity.
Qed.

Lemma smem_equiv_on_sym P ctx sm0 sm1:
  smem_equiv_on P ctx sm0 sm1 ->
  smem_equiv_on P ctx sm1 sm0.
Proof.
  intros []. econstructor; eauto. symmetry; assumption.
Qed.

Lemma smem_equiv_on_trans P ctx sm0 sm1 sm2:
  smem_equiv_on P ctx sm0 sm1 ->
  smem_equiv_on P ctx sm1 sm2 ->
  smem_equiv_on P ctx sm0 sm2.
Proof.
  intros [m0 m1 E0 E1 EQ0] [m1' m2 E1' E2 EQ1].
  rewrite E1 in E1'. injection E1' as ?. subst m1'.
  exists m0 m2; eauto.
  etransitivity; eassumption.
Qed.

Lemma smem_equiv_on_morph_smem_equiv P ctx sm0 sm1 sm0' sm1':
  smem_equiv_on P ctx sm0 sm1 ->
  smem_equiv ctx sm0 sm0' ->
  smem_equiv ctx sm1 sm1' ->
  smem_equiv_on P ctx sm0' sm1'.
Proof.
  intros [] E0 E1.
  exists m0 m1.
  1:rewrite <- E0. 2:rewrite <- E1.
  all:assumption.
Qed.

Inductive load_range (ctx : iblock_common_context) (chunk : memory_chunk) (ofs : ptrofs) (sargs : list_sval)
                       (b : Values.block) (i : Z) : Prop
  := Load_range bo
      (EVAL_SARGS: eval_list_sval ctx sargs = Some (cons (Vptr b bo) nil))
      (RANGE: let bofs := (Ptrofs.unsigned bo + Ptrofs.unsigned ofs) mod Ptrofs.modulus in
              bofs <= i < bofs + size_chunk chunk).

Lemma rewrite_load_equiv_on ctx sm0 sm1 trap chk ofs sargs hc0 hc1:
  smem_equiv_on (load_range ctx chk ofs sargs) ctx sm0 sm1 ->
  sval_equiv ctx (Sload sm0 trap chk (Aindexed ofs) sargs hc0)
                 (Sload sm1 trap chk (Aindexed ofs) sargs hc1).
Proof.
  intros [].
  simpl. unfold Mem.loadv, Val.offset_ptr. rewrite EVAL_M0, EVAL_M1.
  case (eval_list_sval ctx sargs) as [[|[][|]]|] eqn:EVAL_SARGS; try solve [reflexivity|congruence].
  set (v0 := Mem.load chk m0 _ _). set (v1 := Mem.load chk m1 _ _).
  replace v0 with v1. reflexivity.
  eapply load_equiv_on.
  - symmetry. exact EQ_ON.
  - intros i' RANGE.
    econstructor. exact EVAL_SARGS.
    unfold Ptrofs.add in RANGE.
    rewrite !Ptrofs.unsigned_repr_eq in RANGE. exact RANGE.
Qed.

Lemma apply_store_smem_equiv_on P ctx sm0 sm1 chk addr sargs sv hc0 hc1:
  smem_equiv_on P ctx sm0 sm1 ->
  let sm0' := Sstore sm0 chk addr sargs sv hc0 in
  let sm1' := Sstore sm1 chk addr sargs sv hc1 in
  alive (eval_smem ctx sm0') ->
  smem_equiv_on P ctx sm0' sm1'.
Proof.
  intros [m0 m1 M0 M1 EM] sm0' sm1'.
  case (eval_smem ctx sm0') as [m0'|] eqn:M0'. 2:congruence. intros _.
  revert M0'. simpl. unfold Mem.storev. rewrite M0.
  repeat autodestruct; intros.
  apply Mem.store_valid_access_3 in M0' as A0.
  apply (mem_equiv_on_valid_access _ EM) in A0.
  eapply Mem.valid_access_store in A0 as [m1' M1'].
  exists m0' m1'.
  - simpl. rewrite M0, EQ0, EQ2, EQ1. apply M0'.
  - simpl. rewrite M1, EQ0, EQ2, EQ1. apply M1'.
  - eapply store_morph_equiv_on; eauto.
Qed.

Lemma disjoint_store_smem_equiv_on ctx chk ofs sargs sm0 chk' ofs' sv' hc
  (DJ : offset_chunk_disjoint ofs chk ofs' chk'):
  let range := load_range ctx chk ofs sargs                 in
  let sm1   := Sstore sm0 chk' (Aindexed ofs') sargs sv' hc in
  forall (MALIVE: alive (eval_smem ctx sm1)),
  smem_equiv_on range ctx sm0 sm1.
Proof.
  intros ? ?.
  simpl. unfold Mem.storev, Val.offset_ptr.
  repeat autodestruct; intros.
  case Mem.store as [m1|] eqn:M1 in MALIVE. 2:congruence.
  eexists _ m1.
  - eassumption.
  - simpl. rewrite EQ4, EQ1, EQ0. apply M1.
  - eapply store_equiv_on. eassumption.
    intros i' RANGE [? EVAL_SARGS RANGE'].
    rewrite EQ4 in EVAL_SARGS. injection EVAL_SARGS as ?. subst.
    revert RANGE. unfold Ptrofs.add. rewrite !Ptrofs.unsigned_repr_eq.
    simpl in RANGE'. revert RANGE'.
    set (u := Ptrofs.unsigned). set (x := u bo). set (md := Ptrofs.modulus).
    intros [? ?] [? ?].
    assert ((x + u ofs ) mod md < (x + u ofs') mod md + size_chunk chk') by lia.
    assert ((x + u ofs') mod md < (x + u ofs ) mod md + size_chunk chk ) by lia.
    apply computed_addr_disjoint with (bo := Ptrofs.unsigned bo) in DJ.
    fold u x md in DJ; lia.
Qed.

End RewritingRules.

(*** Utility functions for the implementation of the rewriting rules *)

Section UtilityFunctions.

Definition test_offset_lt (ofs0 : ptrofs) (chk0 : memory_chunk)
                          (ofs1 : ptrofs) (chk1 : memory_chunk)
  : {offset_chunk_lt ofs0 chk0 ofs1 chk1}+{True}.
  case (zle (Ptrofs.unsigned ofs0 + size_chunk chk0) (Ptrofs.unsigned ofs1)) as [H0|].
  case (zle (Ptrofs.unsigned ofs1 + size_chunk chk1) (Ptrofs.unsigned ofs0 + Ptrofs.modulus)) as [H1|].
    2,3:exact (right I).
  left. unfold offset_chunk_lt. auto.
Defined.

Definition test_disjoint_offsets (ofs0 : ptrofs) (chk0 : memory_chunk)
                                 (ofs1 : ptrofs) (chk1 : memory_chunk)
  : {offset_chunk_disjoint ofs0 chk0 ofs1 chk1}+{True}.
  case (test_offset_lt ofs0 chk0 ofs1 chk1) as [H0|_].
  2:case (test_offset_lt ofs1 chk1 ofs0 chk0) as [H1|_].
  1,2:left; unfold offset_chunk_disjoint; auto.
  exact (right I).
Defined.

Definition test_disjoint ofs0 chk0 addr1 chk1
  : {exists ofs1, addr1 = Aindexed ofs1 /\ offset_chunk_disjoint ofs0 chk0 ofs1 chk1}+{True}.
  refine (match addr1 with Aindexed ofs1 => _ | _ => right I end).
  case (test_disjoint_offsets ofs0 chk0 ofs1 chk1) as [T|].
  - left. eauto.
  - right. exact I.
Defined.


(* Structural equality test on sval, ignoring the hashcodes *)

Program
Fixpoint sval_eqv_dec (v0 v1 : sval)
  : {forall ctx, sval_equiv ctx v0 v1}+{True}
  := match v0, v1 with
  | Sinput r0 _, Sinput r1 _ =>
      if Pos.eq_dec r0 r1 then left _ else right I
  | Sop o0 vs0 _, Sop o1 vs1 _ =>
      if Op.eq_operation o0 o1
      then if list_sval_eqv_dec vs0 vs1
      then left _ else right I else right I
  | Sload m0 t0 c0 a0 l0 _, Sload m1 t1 c1 a1 l1 _ =>
      if smem_eqv_dec m0 m1
      then if trapping_mode_eq t0 t1
      then if chunk_eq c0 c1
      then if eq_addressing a0 a1
      then if list_sval_eqv_dec l0 l1
      then left _
      else right I else right I else right I else right I else right I
  | _,_ => right I
  end
with list_sval_eqv_dec (l0 l1 : list_sval)
  : {forall ctx, list_sval_equiv ctx l0 l1}+{True}
  := match l0, l1 with
  | Snil _, Snil _ => left _
  | Scons v0 vs0 _, Scons v1 vs1 _ =>
      if sval_eqv_dec v0 v1
      then if list_sval_eqv_dec vs0 vs1
      then left _
      else right I else right I
  | _,_ => right I
  end
with smem_eqv_dec (m0 m1 : smem)
  : {forall ctx, smem_equiv ctx m0 m1}+{True}
  := match m0, m1 with
  | Sinit _, Sinit _ => left _
  | Sstore m0' c0 a0 l0 r0 _, Sstore m1' c1 a1 l1 r1 _ =>
      if smem_eqv_dec m0' m1'
      then if chunk_eq c0 c1
      then if eq_addressing a0 a1
      then if list_sval_eqv_dec l0 l1
      then if sval_eqv_dec r0 r1
      then left _
      else right I else right I else right I else right I else right I
  | _,_ => right I
  end.
Next Obligation. rewrite H, H0. reflexivity. Qed.
Next Obligation. split; intros; intros []; congruence. Qed.
Next Obligation. split; intros; intros []; congruence. Qed.
Next Obligation. rewrite H, H2, H3. reflexivity. Qed.
Next Obligation. split; intros; intros []; congruence. Qed.
Next Obligation. split; intros; intros []; congruence. Qed.
Next Obligation. rewrite H0. reflexivity. Qed.
Next Obligation. rewrite H,H3. reflexivity. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.
Next Obligation. repeat split; intros; intros []; congruence. Qed.

End UtilityFunctions.

(*** Implementation of the rewriting rules *)

Section RewriteLoad.

(*
   If we can prove that [x] and [y] are disjoints, then:
      load (store (store m x v) xs.. vs..) y = load (store m xs.. vs..) y
   When applying a [load] at an address relative to a base [b], we normalize the memory by removing all the stores
   relative to [b] that are known to be disjoint.
   We stop when we reach a store on a different base, since with the -fprepass-alias-rel analysis, the scheduling
   cannot reorder stores with different bases.
*)

Program Fixpoint rewrite_stores_under_load (sm: smem) (chk0: memory_chunk) (ofs0: ptrofs) (sargs0: list_sval)
  {struct sm}
  : {sm' : smem |
       forall ctx, alive (eval_smem ctx sm) -> smem_equiv_on (load_range ctx chk0 ofs0 sargs0) ctx sm' sm}
  := match sm with
  | Sstore sm1 chk1 addr1 sargs1 sv1 hc =>
      if list_sval_eqv_dec sargs0 sargs1
      then let sm1' := rewrite_stores_under_load sm1 chk0 ofs0 sargs0 in
           if test_disjoint ofs0 chk0 addr1 chk1
           then sm1'
           else fSstore sm1' chk1 addr1 sargs1 sv1
      else sm
  | _ => sm
  end.
Next Obligation.
  eapply smem_equiv_on_trans. { apply s. revert H. simpl eval_smem. repeat autodestruct. }
  eapply smem_equiv_on_morph_smem_equiv with (sm1:=Sstore sm1 chk1 (Aindexed e0) sargs0 sv1 hc); cycle 1.
  - reflexivity.
  - simpl. rewrite e. reflexivity.
  - apply disjoint_store_smem_equiv_on. assumption.
    rewrite <- e in H. exact H.
Defined.
Next Obligation.
  apply smem_equiv_on_sym. apply apply_store_smem_equiv_on.
  - apply smem_equiv_on_sym. apply s. revert H. repeat autodestruct.
  - exact H.
Defined.
Next Obligation.
  apply smem_equiv_on_refl. exact H.
Qed.
Next Obligation.
  apply smem_equiv_on_refl. exact H.
Qed.
Global Opaque rewrite_stores_under_load.

Local Opaque eval_sval.
Program Definition rewrite_load_deep (sm: smem)
  (trap : trapping_mode) (chk: memory_chunk) (addr: addressing) (sargs : list_sval)
  : {sv : sval |
      forall ctx, alive (eval_smem ctx sm) -> sval_equiv ctx sv (fSload sm trap chk addr sargs)}
  := match addr with
  | Aindexed ofs =>
         fSload (rewrite_stores_under_load sm chk ofs sargs) trap chk addr sargs
  | _ => fSload sm trap chk addr sargs
  end.
Next Obligation.
  case rewrite_stores_under_load as [sm' SM]. simpl.
  apply rewrite_load_equiv_on.
  apply SM.
  assumption.
Qed.
Local Transparent eval_sval.

(* Old version that stops at the first load that cannot be removed *)

Fixpoint rewrite_load_shallow (sm: smem)
  (trap : trapping_mode) (chk: memory_chunk) (addr: addressing) (sargs : list_sval)
  {struct sm}
  : option sval
  := match addr, sm with
  | Aindexed ofs, Sstore sm1 chk1 (Aindexed ofs1) sargs1 sv1 _ =>
      if list_sval_eqv_dec sargs sargs1
        &&& (if test_disjoint_offsets ofs chk ofs1 chk1 then true else false)
      then Some match rewrite_load_shallow sm1 trap chk addr sargs with
           | Some sv' => sv'
           | None     => fSload sm1 trap chk addr sargs
           end
      else None
  | _,_ => None
  end.

Lemma rewrite_load_shallow_correct
   (ctx : iblock_common_context) sm trap chunk addr sargs rew
   (RW: rewrite_load_shallow sm trap chunk addr sargs = Some rew):
   let r := eval_sval ctx (fSload sm trap chunk addr sargs) in
   alive (eval_smem ctx sm) -> eval_sval ctx rew = r.
Proof.
  induction sm as [|sm1 IH chk1 addr1 sargs1 sv1 ?]; simpl in RW; destruct addr; try congruence.
  destruct addr1; try congruence.
  destruct list_sval_eqv_dec as [EQ|] in RW. 2:congruence.
  destruct test_disjoint_offsets as [DISJ|] in RW. 2:congruence.
  injection RW as RW.
  do 2 replace_by sargs1 sargs ltac:(simpl; rewrite EQ; reflexivity).
  intros r MALIVE.
  exploit rewrite_load_store.
    exact DISJ.
    exact MALIVE.
  set (r' := _ : option val). replace r' with r by (unfold r, r', fSload; reflexivity).
  intro LS. rewrite LS.
  destruct rewrite_load_shallow eqn:Rec in RW; subst rew.
  - apply IH in Rec. apply Rec.
    revert MALIVE.
    simpl. repeat autodestruct.
  - reflexivity.
Qed.


Definition rewrite_load (RRULES: rrules_set) (sm: smem)
  (trap : trapping_mode) (chunk: memory_chunk) (addr: addressing) (lsv: list_sval)
  : option sval
  := match RRULES with
  | RRschedule => Some (proj1_sig (rewrite_load_deep sm trap chunk addr lsv))
  | _ => None
  end.

Lemma rewrite_load_correct
   (ctx : iblock_common_context) (RRULES: rrules_set) sm trap chunk addr sargs rew
   (RW: rewrite_load RRULES sm trap chunk addr sargs = Some rew):
   let r := eval_sval ctx (fSload sm trap chunk addr sargs) in
   alive (eval_smem ctx sm) -> eval_sval ctx rew = r.
Proof.
  destruct RRULES; simpl in RW; try congruence.
  - (*Case RRschedule*)
    case rewrite_load_deep as [? H] in RW.
    injection RW as <-.
    apply H.
Qed.
Global Opaque rewrite_load.

End RewriteLoad.

Section RewriteStore.

(*
   If we can prove that [a0] and [a1] are disjoints, then:
     store (store m a0 v0) a1 v1 = store (store m a1 v1) a0 v0
   We use this property to normalize the representation of the memory by reordering (when they commute)
   consecutive [store] relative to a same base [b] according to the order on the offsets.
   NOTE: In order to reach an unique canonical representation, there must be a relation between the order used and
         the disjointness relation. TODO: does it always works with the offsets ?
 *)

Fixpoint rewrite_store_base_offsets (sm: smem)
  (chk: memory_chunk) (addr: addressing) (sargs : list_sval) (sv : sval)
  {struct sm}
  : option smem
  := match addr, sm with
  | Aindexed ofs, Sstore sm1 chk1 (Aindexed ofs1) sargs1 sv1 _ =>
      if zlt ofs1.(Ptrofs.intval) ofs.(Ptrofs.intval)
        &&& (list_sval_eqv_dec sargs sargs1
        &&& (if test_disjoint_offsets ofs chk ofs1 chk1 then true else false))
      then let sm2 :=
              match rewrite_store_base_offsets sm1 chk addr sargs sv with
              | Some sv' => sv'
              | None     => fSstore sm1 chk addr sargs sv
              end
            in
            Some (fSstore sm2 chk1 (Aindexed ofs1) sargs1 sv1)
      else None
  | _,_ => None
  end.

Lemma rewrite_store_base_offsets_correct
   (ctx : iblock_common_context) sm chunk addr sargs sv:
   forall rew (RW: rewrite_store_base_offsets sm chunk addr sargs sv = Some rew),
   smem_equiv ctx rew (fSstore sm chunk addr sargs sv).
Proof.
  induction sm as [|sm1 IH chk1 addr1 sargs1 sv1 ?]; intros; simpl in RW; destruct addr; try congruence.
  destruct addr1; try congruence.
  destruct zlt in RW. 2:congruence.
  destruct list_sval_eqv_dec as [EQ|] in RW. 2:congruence.
  destruct test_disjoint_offsets as [DISJ|] in RW. 2:congruence.
  injection RW as RW.
  set (sm2 := _ : smem) in RW at 2.
  subst rew.
  set (sm2' := fSstore sm1 chunk (Aindexed i) sargs sv).
  assert (SM2: smem_equiv ctx sm2 sm2').
    { unfold sm2. autodestruct. intro.
      apply IH. reflexivity. }
  clearbody sm2.
  do 2 replace_by sargs1 sargs ltac:(simpl; rewrite EQ; reflexivity).
  replace_by sm2 sm2' ltac:(simpl; rewrite SM2; reflexivity).
  apply rewrite_store_store.
  apply or_comm. exact DISJ.
Qed.

Definition rewrite_store (RRULES: rrules_set) (sm: smem)
  (chk: memory_chunk) (addr: addressing) (sargs : list_sval) (sv : sval)
  : option smem
  := match RRULES with
  | RRschedule => rewrite_store_base_offsets sm chk addr sargs sv
  | _ => None
  end.

Lemma rewrite_store_correct
   (ctx : iblock_common_context) (RRULES: rrules_set) sm chunk addr sargs sv rew
   (RW: rewrite_store RRULES sm chunk addr sargs sv = Some rew):
   smem_equiv ctx rew (fSstore sm chunk addr sargs sv).
Proof.
  destruct RRULES; simpl in RW; try congruence.
  - (*Case RRschedule*)
    apply rewrite_store_base_offsets_correct.
    exact RW.
Qed.
Global Opaque rewrite_store.

End RewriteStore.
