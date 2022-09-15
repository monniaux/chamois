Require Import Coqlib AST Values Integers Memory.
Require Import OptionMonad.
Require Import Op.
Require Import BTL_SEtheory.
Require Import BTL_SEsimuref.

Import SvalNotations.
Local Open Scope lazy_bool_scope.


(*** Semantic justification of the rules *)

(* TODO: RM *)
Lemma disjoint_interval_modulo1 (m : Z) (a b c d : Z):
  0 < m ->
  a <= b -> c <= d ->
  b <= c ->
  d <= a + m ->
  b mod m <= c mod m \/ d mod m <= a mod m.
Proof.
  intros Hmpos Le0 Le1 Le2 Le3.
  assert (Hmn0: m <> 0) by lia.
  case (Z_le_gt_dec (d mod m) (a mod m)) as [?|Dge].
  - right. assumption.
  - left.
    apply (fun x y => Z.div_le_mono x y m Hmpos) in Le0, Le1, Le2 as Le2'.
    assert (a/m = d/m). {
      case (Z_dec (a /m) (d / m)) as [[|]|]; try assumption; exfalso.
      - rewrite (Z.mod_eq a m Hmn0), (Z.mod_eq d m Hmn0) in Dge.
        assert (Le: a / m <= d / m - 1) by lia.
        apply Zmult_le_compat_l with (p:=m) in Le; lia.
      - lia.
    }
    rewrite (Z.mod_eq b m Hmn0), (Z.mod_eq c m Hmn0).
    assert (b/m = c/m) by lia.
    lia.
Qed.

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

Definition offset_chunk_lt (ofs0 : ptrofs) (chk0 : memory_chunk)
                           (ofs1 : ptrofs) (chk1 : memory_chunk)
  := (Ptrofs.unsigned ofs0 + size_chunk chk0) <= Ptrofs.unsigned ofs1 /\
     (Ptrofs.unsigned ofs1 + size_chunk chk1) <= Ptrofs.unsigned ofs0 + Ptrofs.modulus.

Definition offset_chunk_disjoint (ofs0 : ptrofs) (chk0 : memory_chunk)
                             (ofs1 : ptrofs) (chk1 : memory_chunk)
  := offset_chunk_lt ofs0 chk0 ofs1 chk1 \/ offset_chunk_lt ofs1 chk1 ofs0 chk0.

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
  pose (u := Ptrofs.unsigned). unfold bofs0, Ptrofs.add. fold u.
  rewrite !Ptrofs.unsigned_repr_eq.
  specialize Ptrofs.modulus_pos as ?.
  specialize (size_chunk_pos chk0) as ?. specialize (size_chunk_pos chk1) as ?.
  case DJ as [Lt|Lt]; [|apply or_comm];
    apply disjoint_interval_modulo; solve [apply Lt|lia].
Qed.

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
  specialize (store_success_iff chk m b ofs v) as L.
  destruct Mem.store; split; intro H1; try congruence.
  - exfalso. apply H1. apply L. congruence.
  - intro H2. apply L in H2. congruence.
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
  specialize Ptrofs.modulus_pos as ?.
  specialize (size_chunk_pos chk0) as ?. specialize (size_chunk_pos chk1) as ?.
  case DJ as [Lt|Lt]; [|apply or_comm];
    apply disjoint_interval_modulo; solve [apply Lt|lia].
Qed.


(*** Utility functions for the implementation of the rewriting rules *)

(* TODO? {offset_chunk_lt ofs0 chk0 ofs1 chk1}+{True} *)
Definition test_offset_lt (ofs0 : ptrofs) (chk0 : memory_chunk)
                          (ofs1 : ptrofs) (chk1 : memory_chunk)
  : bool
  := zle (Ptrofs.unsigned ofs0 + size_chunk chk0) (Ptrofs.unsigned ofs1) &&&
     zle (Ptrofs.unsigned ofs1 + size_chunk chk1) (Ptrofs.unsigned ofs0 + Ptrofs.modulus).

Lemma test_offset_lt_sound ofs0 chk0 ofs1 chk1:
  test_offset_lt ofs0 chk0 ofs1 chk1 = true ->
  offset_chunk_lt ofs0 chk0 ofs1 chk1.
Proof.
  unfold test_offset_lt, offset_chunk_lt.
  repeat case (zle _ _) as [|]; simpl; try congruence; eauto.
Qed.

Definition test_disjoint_offsets (ofs0 : ptrofs) (chk0 : memory_chunk)
                                 (ofs1 : ptrofs) (chk1 : memory_chunk)
  : bool
  := test_offset_lt ofs0 chk0 ofs1 chk1 ||| test_offset_lt ofs1 chk1 ofs0 chk0.

Lemma test_disjoint_offsets_sound ofs0 chk0 ofs1 chk1:
  test_disjoint_offsets ofs0 chk0 ofs1 chk1 = true ->
  offset_chunk_disjoint ofs0 chk0 ofs1 chk1.
Proof.
  unfold test_disjoint_offsets.
  case (test_offset_lt ofs0 _ _ _) as [|] eqn:?. 2:case (test_offset_lt ofs1 _ _ _) as [|] eqn:?.
  all:unfold offset_chunk_disjoint; eauto using test_offset_lt_sound.
Qed.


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


(** Rewriting a load *)

(* If we can prove that [x] and [y] are disjoints,
   then [load (store m x v) y = load m y] *)

(* TODO? sargs: [list_sval] vs [list sval] *)
Fixpoint rewrite_load_base_offsets (sm: smem)
  (trap : trapping_mode) (chk: memory_chunk) (addr: addressing) (sargs : list_sval)
  {struct sm}
  : option sval
  := match addr, sm with
  | Aindexed ofs, Sstore sm1 chk1 (Aindexed ofs1) sargs1 sv1 _ =>
      if list_sval_eqv_dec sargs sargs1 (* Structural equality test *)
        &&& test_disjoint_offsets ofs chk ofs1 chk1
      then Some match rewrite_load_base_offsets sm1 trap chk addr sargs with
           | Some sv' => sv'
           | None     => fSload sm1 trap chk addr sargs
           end
      else None
  | _,_ => None
  end.

Ltac replace_by x y tc :=
  match goal with |- context G[x] =>
      let Gx := context G[x] in
      let Gy := context G[y] in
      replace Gx with Gy; [|tc]
  end.

Lemma rewrite_load_base_offsets_correct
   (ctx : iblock_common_context) sm trap chunk addr sargs rew
   (RW: rewrite_load_base_offsets sm trap chunk addr sargs = Some rew):
   let r := eval_sval ctx (fSload sm trap chunk addr sargs) in
   alive (eval_smem ctx sm) -> eval_sval ctx rew = r.
Proof.
  induction sm as [|sm1 IH chk1 addr1 sargs1 sv1 ?]; simpl in RW; destruct addr; try congruence.
  destruct addr1; try congruence.
  destruct list_sval_eqv_dec as [EQ|] in RW. 2:congruence.
  destruct test_disjoint_offsets eqn:DISJ in RW. 2:congruence.
  apply test_disjoint_offsets_sound in DISJ.
  injection RW as RW.
  do 2 replace_by sargs1 sargs ltac:(simpl; rewrite EQ; reflexivity).
  intros r MALIVE.
  exploit rewrite_load_store.
    exact DISJ.
    exact MALIVE.
  set (r' := _ : option val). replace r' with r by (unfold r, r', fSload; reflexivity).
  intro LS. rewrite LS.
  destruct rewrite_load_base_offsets eqn:Rec in RW; subst rew.
  - apply IH in Rec. apply Rec.
    revert MALIVE.
    simpl. repeat autodestruct.
  - reflexivity.
Qed.


Definition rewrite_load (RRULES: rrules_set) (sm: smem)
  (trap : trapping_mode) (chunk: memory_chunk) (addr: addressing) (lsv: list_sval)
  : option sval
  := match RRULES with
  | RRschedule => rewrite_load_base_offsets sm trap chunk addr lsv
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
    apply rewrite_load_base_offsets_correct.
    exact RW.
Qed.
Global Opaque rewrite_load.


(** Rewriting a store *)

(* If we can prove that [a0] and [a1] are disjoints,
   then [store (store m a0 v0) a1 v1 = store (store m a1 v1) a0 v0] *)

Fixpoint rewrite_store_base_offsets (sm: smem)
  (chk: memory_chunk) (addr: addressing) (sargs : list_sval) (sv : sval)
  {struct sm}
  : option smem
  := match addr, sm with
  | Aindexed ofs, Sstore sm1 chk1 (Aindexed ofs1) sargs1 sv1 _ =>
      if zlt ofs1.(Ptrofs.intval) ofs.(Ptrofs.intval)
        &&& (list_sval_eqv_dec sargs sargs1
        &&&  test_disjoint_offsets ofs chk ofs1 chk1)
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
  destruct test_disjoint_offsets eqn:DISJ in RW. 2:congruence.
  apply test_disjoint_offsets_sound in DISJ.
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
