(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Copyright VERIMAG. All rights reserved.                   *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib List Permutation Maps Integers.
Import ListNotations.
Require Import AST Linking Smallstep.
Require Import Globalenvs Values.
Require Import Op Registers Memory RTL.
Require Import CFC.
Require Import Kildall.
Require Import RTLpast.
Require Import RTLtyping.

(** Static specification of the CFC transformation *)

Lemma ptree_mfold_rec {A} f tree st (P : state -> Prop) :
  P st ->
  (forall pc i st1,
      sincr st st1 ->
      tree!pc = Some i ->
      P st1 ->
      P (proj_st (f pc i st1))) ->
  P (proj_st (@ptree_mfold A f tree st)).
Proof.
  intros * P0 FP.
  assert ((fun st' => P st' /\ sincr st st') (proj_st (ptree_mfold f tree st))) as (?&?); auto.
  unfold ptree_mfold; simpl.
  apply PTree_Properties.fold_rec; auto using sincr_refl.
  - intros * NONE FIND1 (P1&INCR1). split.
    + apply FP; auto.
    + destruct (f k v a). eapply sincr_trans; eauto.
Qed.

Lemma ptree_mfold_rec2 {A} f m_final st (P : PTree.t A -> state -> Prop) :
  (forall m m' a, (forall x, m ! x = m' ! x) -> P m a -> P m' a) ->
  P (PTree.empty _) st ->
  (forall m pc i st1,
      sincr st st1 ->
      m!pc = None ->
      m_final!pc = Some i ->
      P m st1 ->
      P (PTree.set pc i m) (proj_st (f pc i st1))) ->
  P m_final (proj_st (@ptree_mfold A f m_final st)).
Proof.
  intros * COMPAT P0 FP.
  assert ((fun m st' => P m st' /\ sincr st st') m_final (proj_st (ptree_mfold f m_final st))) as (?&?); auto.
  unfold ptree_mfold; simpl.
  apply PTree_Properties.fold_rec; auto using sincr_refl.
  - intros * EQ (P1&INCR1). split; eauto.
  - intros * NONE FIND1 (P1&INCR1). split.
    + apply FP; auto.
    + destruct (f k v a). eapply sincr_trans; eauto.
Qed.

Opaque ptree_mfold.

Lemma transf_code_non_cond:
  forall f pc i,
    f.(fn_code)!pc = Some i ->
    (forall c rs d1 d2 pred, i <> Icond c rs d1 d2 pred) ->
    (transf_function f).(fn_code)!pc = Some i.
Proof.
  intros * FIND NOTCOND; simpl.
  apply max_pc_function_sound in FIND as LE. unfold Ple in *.
  destruct (in_dec _ _); unfold bind; simpl; auto.
  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl.
  replace s' with (proj_st (R x s' I)) by auto. rewrite <- FOLD; simpl.
  rewrite PTree.gso.
  2:{ rewrite FOLD; clear FOLD; simpl.
      inv I. simpl in *. unfold Ple in *. lia. }
  eapply ptree_mfold_rec with (P:=fun st => (st_code st) ! pc = Some i); eauto; simpl.
  - rewrite 2 PTree.gso; auto; lia.
  - intros * INCR FIND1 FIND2; simpl in *.
    destruct i1; simpl; auto.
    destruct (Pos.eq_dec pc0 pc); subst.
    + (* impossible because it violates the condition *)
      rewrite FIND in FIND1. inv FIND1. congruence.
    + assert (Pos.lt pc (st_nextnode st1)).
      { inv INCR; simpl in *. unfold Ple in *. lia. }
      destruct st1; simpl in *.
      repeat rewrite PTree.gso; auto; lia.
Qed.

Ltac TRANSF := apply transf_code_non_cond; [eauto|congruence].

Definition protected_cond code pc c rs d1 d2 pred sig1 sig2 gsr rts minpc maxpc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 abort :=
       code!pc   = Some (Icond c rs pcx1 pcx2 pred)
    /\ code!pcx1 = Some (Iop (Oxorimm sig1) [gsr] rts pcc)
    /\ code!pcx2 = Some (Iop (Oxorimm sig2) [gsr] rts pcc)
    /\ code!pcc  = Some (Icond c rs pcs1 pcs2 pred)
    /\ code!pcs1 = Some (Iop Oxor [gsr;rts] gsr pcc1)
    /\ code!pcs2 = Some (Iop Oxor [gsr;rts] gsr pcc2)
    /\ code!pcc1 = Some (Icond (Ccompimm Cne sig1) [gsr] abort d1 (Some false))
    /\ code!pcc2 = Some (Icond (Ccompimm Cne sig2) [gsr] abort d2 (Some false))
    /\ Forall (fun pc => Pos.lt pc maxpc) [pc;pcx1;pcx2;pcc;pcs1;pcs2;pcc1;pcc2;abort]
    /\ Forall (fun pc => Pos.lt minpc pc) [pcx1;pcx2;pcc;pcs1;pcs2;pcc1;pcc2].

Definition transf_cond code pc c rs d1 d2 pred gsr rts minpc maxpc :=
  exists pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 abort sig1 sig2,
    protected_cond code pc c rs d1 d2 pred sig1 sig2 gsr rts minpc maxpc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 abort.

Definition gsr f := Pos.succ (max_reg_function f).
Definition rts f := Pos.succ (Pos.succ (max_reg_function f)).

Ltac inv_Foralls :=
  repeat match goal with H: Forall _ _ |- _ => inv H end.

Ltac simpl_ptree_set :=
  repeat
    match goal with
    | |- (PTree.set ?pc _ _) ! ?pc = _ => rewrite PTree.gss; eauto
    | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gso; eauto
    | |- _ <> _ => lia
    | |- Pos.lt _ _ => lia
    end.

Lemma transf_code_cond:
  forall f pc c rs d1 d2 pred,
    In (Harden CFC) (fn_attr f) ->
    f.(fn_code)!pc = Some (Icond c rs d1 d2 pred) ->
    exists minpc maxpc, transf_cond (transf_function f).(fn_code) pc c rs d1 d2 pred (gsr f) (rts f) minpc maxpc.
Proof.
  intros f * HARDEN FIND; simpl.
  destruct (in_dec _ _); try contradiction.
  remember (proj_st _) as st'. exists (max_pc_function f), (st_nextnode st'). subst.
  unfold bind; simpl.
  apply max_pc_function_sound in FIND as LE. unfold Ple in *.

  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl.
  assert (transf_cond (st_code s') pc c rs d1 d2 pred (gsr f) (rts f) (max_pc_function f)
            (st_nextnode s')) as INV.
  2:{ inversion INV as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&F1&F2).
      inv_Foralls.
      repeat econstructor.
      all:simpl_ptree_set.  }
  replace s' with (proj_st (R x s' I)) by auto. rewrite <- FOLD; simpl.
  revert FIND.
  eapply ptree_mfold_rec2
    with (P:=fun m st =>
               m!pc = Some (Icond c rs d1 d2 pred) ->
               transf_cond st.(st_code) pc c rs d1 d2 pred (gsr f) (rts f) _ st.(st_nextnode)).
  - intros * EQ IMP H. rewrite <- EQ in H; auto.
  - intros * EMP. rewrite PTree.gempty in EMP. inv EMP.
  - intros * INCR NONE FIND1 IMP FIND2; simpl in *.
    destruct (Pos.eq_dec pc0 pc); subst.
    + (* the PC we are interested in *)
      rewrite PTree.gss in FIND2. inv FIND2. clear IMP.
      assert (Pos.lt (max_pc_function f) (st_nextnode st1)) as LT1; subst.
      { inv INCR. unfold Ple in *. simpl in *. lia. }
      assert (Pos.lt pc (st_nextnode st1)) as LT.
      { lia. }
      simpl. repeat econstructor.
      all:simpl_ptree_set.
    + (* another one (bites the dust) *)
      apply max_pc_function_sound in FIND1 as LE1. unfold Ple in *.
      rewrite PTree.gso in FIND2; auto. specialize (IMP FIND2).
      destruct i0; simpl in *; auto.
      inversion IMP as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&?&F1&F2).
      inv_Foralls.
      repeat econstructor.
      all:simpl_ptree_set.
Qed.

Lemma transf_function_entrypoint :
  forall f,
    In (Harden CFC) (fn_attr f) ->
    let f' := transf_function f in
    exists i, (fn_code f')!(fn_entrypoint f') = Some (Iop (Ointconst i) [] (gsr f) (fn_entrypoint f)).
Proof.
  intros * HARDEN; simpl.
  destruct (in_dec _ _ _); try contradiction; simpl.
  unfold bind; simpl.
  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl.
  rewrite PTree.gss; eauto.
Qed.

Lemma transf_function_abort :
  forall f,
    In (Harden CFC) (fn_attr f) ->
    let f' := transf_function f in
    (fn_code f')!(Pos.succ (max_pc_function f)) = Some (Ibuiltin EF_cm_catch [] BR_none (Pos.succ (max_pc_function f))).
Proof.
  intros * HARDEN; simpl.
  destruct (in_dec _ _ _); try contradiction; simpl.
  unfold bind; simpl.
  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl.
  rewrite PTree.gso.
  2:{ clear FOLD. inv I. simpl in *. unfold Ple in *. lia. }
  replace s' with (proj_st (R x s' I)) by auto. rewrite <- FOLD; simpl.
  eapply ptree_mfold_rec; simpl.
  - now rewrite PTree.gss.
  - intros * INCR SOME IND.
    destruct i0; simpl; auto.

    apply max_pc_function_sound in SOME as LE. unfold Ple in *.
    assert (Pos.lt (Pos.succ (max_pc_function f)) (st_nextnode st1)) as LT1; subst.
    { inv INCR. unfold Ple in *. simpl in *. lia. }

    rewrite ? PTree.gso; auto; lia.
Qed.

(** Backward spec *)

Lemma transf_code_load_inv : forall f pc trap chunk addr args res pc',
  (fn_code (transf_function f)) ! pc = Some (Iload trap chunk addr args res pc') ->
  (fn_code f) ! pc = Some (Iload trap chunk addr args res pc').
Proof.
  intros *.
  unfold transf_function; simpl.
  destruct (in_dec _ _); auto. intros FIND.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD in FIND; simpl in *.
  rewrite PTree.gsspec in FIND. destruct (peq _ _) in FIND; try congruence.
  replace s' with (proj_st (R x s' I)) in FIND by auto. rewrite <- FOLD in FIND; simpl.
  revert FIND.
  eapply ptree_mfold_rec; eauto; simpl.
  - (* initial case *)
    rewrite ? PTree.gsspec; auto.
    intros; destruct (peq _ _); congruence.
  - (* inductive case *)
    intros * INCR PC0 IND FIND.
    destruct i0; simpl in *; auto.
    rewrite ? PTree.gsspec in FIND.
    repeat destruct (peq _ _); try congruence; auto.
Qed.

Lemma transf_code_builtin_inv : forall f pc ef args res pc',
    (fn_code (transf_function f)) ! pc = Some (Ibuiltin ef args (BR res) pc') ->
    (fn_code f) ! pc = Some (Ibuiltin ef args (BR res) pc').
Proof.
  intros *.
  unfold transf_function; simpl.
  destruct (in_dec _ _); auto. intros FIND.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD in FIND; simpl in *.
  rewrite PTree.gsspec in FIND. destruct (peq _ _) in FIND; try congruence.
  replace s' with (proj_st (R x s' I)) in FIND by auto. rewrite <- FOLD in FIND; simpl.
  revert FIND.
  eapply ptree_mfold_rec; eauto; simpl.
  - (* initial case *)
    rewrite ? PTree.gsspec; auto.
    intros; destruct (peq _ _); congruence.
  - (* inductive case *)
    intros * INCR PC0 IND FIND.
    destruct i0; simpl in *; auto.
    rewrite ? PTree.gsspec in FIND.
    repeat destruct (peq _ _); try congruence; auto.
Qed.

Lemma transf_code_call_inv : forall f pc sig fid args res pc',
    (fn_code (transf_function f)) ! pc = Some (Icall sig fid args res pc') ->
    (fn_code f) ! pc = Some (Icall sig fid args res pc').
Proof.
  intros *.
  unfold transf_function; simpl.
  destruct (in_dec _ _); auto. intros FIND.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD in FIND; simpl in *.
  rewrite PTree.gsspec in FIND. destruct (peq _ _) in FIND; try congruence.
  replace s' with (proj_st (R x s' I)) in FIND by auto. rewrite <- FOLD in FIND; simpl.
  revert FIND.
  eapply ptree_mfold_rec; eauto; simpl.
  - (* initial case *)
    rewrite ? PTree.gsspec; auto.
    intros; destruct (peq _ _); congruence.
  - (* inductive case *)
    intros * INCR PC0 IND FIND.
    destruct i0; simpl in *; auto.
    rewrite ? PTree.gsspec in FIND.
    repeat destruct (peq _ _); try congruence; auto.
Qed.

(** Helper for falsifying some cases in next lemma *)
Lemma transf_code_cond_inv' : forall f pc' cond args d1 d2 pred,
    In (Harden CFC) (fn_attr f) ->
    (fn_code (transf_function f)) ! pc' = Some (Icond cond args d1 d2 pred) ->
    (pc' > max_pc_function f \/ d1 > max_pc_function f)%positive.
Proof.
  intros * HARDEN FIND.
  unfold transf_function in FIND; simpl.
  destruct (in_dec _ _); try contradiction.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD in FIND; simpl in *.
  rewrite PTree.gsspec in FIND. destruct (peq _ _) in FIND; try congruence.
  replace s' with (proj_st (R x s' I)) in FIND by auto. rewrite <- FOLD in FIND; simpl.
  assert ((exists cond args d1 d2 pred,
             (fn_code f) ! pc' = Some (Icond cond args d1 d2 pred))
          \/ (pc' > max_pc_function f)%positive) as HYP.
  { destruct (Pos.leb pc' (max_pc_function f))%positive eqn:LE.
    - apply Pos.leb_le in LE.
      destruct ((fn_code f) ! pc') eqn:FIND'.
      + left.
        revert FIND.
        eapply ptree_mfold_rec
          with (P:=fun st =>
                     (st_code st) ! pc' = Some (Icond cond args d1 d2 pred) ->
                     _); eauto; simpl.
        * intros * FIND.
          rewrite ? PTree.gsspec in FIND. destruct (peq _ _); try congruence.
          rewrite FIND in FIND'. eauto 8.
        * intros * INCR SOME IND FIND.
          destruct i1; simpl in *; auto.

          assert (Pos.lt (max_pc_function f) (st_nextnode st1)) as LT1; subst.
          { inv INCR. unfold Ple in *. simpl in *. lia. }

          rewrite ? PTree.gsspec in FIND. repeat destruct (peq _ _); subst; try congruence; try lia; auto.
          rewrite SOME in FIND'. inv FIND'. eauto 8.

      + exfalso.
        revert FIND.
        eapply ptree_mfold_rec
          with (P:=fun st =>
                     (st_code st) ! pc' = Some (Icond cond args d1 d2 pred) ->
                     False); eauto; simpl.
        * intros * FIND.
          rewrite ? PTree.gsspec in FIND. destruct (peq _ _); congruence.
        * intros * INCR SOME IND FIND.
          destruct i0; simpl in *; auto.
          assert (Pos.lt (max_pc_function f) (st_nextnode st1)) as LT1; subst.
          { inv INCR. unfold Ple in *. simpl in *. lia. }
          rewrite ? PTree.gsspec in FIND. repeat destruct (peq _ _); try congruence; lia.

    - apply Pos.leb_gt in LE; auto. lia. }
  destruct HYP as [(?&?&?&?&?&HYP)|HYP]; auto.
  revert HYP FIND.
  eapply ptree_mfold_rec2
    with (P:=fun m st =>
               (m ! pc' = Some (Icond x0 x1 x2 x3 x4)) ->
               (st_code st) ! pc' = Some (Icond cond args d1 d2 pred) ->
               (pc' > max_pc_function f \/ d1 > max_pc_function f)%positive); eauto; simpl.
  - (* extensionality *)
    intros * EQ. now rewrite <-EQ.
  - (* initial case *)
    rewrite ? PTree.gsspec.
    intros HYP; destruct (peq _ _); try congruence.
    (* destruct HYP as [HYP|HYP]; auto. *)
    rewrite PTree.gempty in HYP. congruence.
  - (* inductive case *)
    intros * INCR NONE SOME IND HYP FIND.

    assert (Pos.lt (max_pc_function f) (st_nextnode st1)) as LT1; subst.
    { inv INCR. unfold Ple in *. simpl in *. lia. }

    rewrite PTree.gsspec in HYP.
    destruct (peq _ _); subst.
    + inv HYP. simpl in *.
      rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); try congruence; subst; inv FIND; auto; lia.

    + destruct i0; simpl in *; auto.
      rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); try congruence; subst; inv FIND; auto; lia.
Qed.

Section predecessors_spec.

Definition protected_cond_preds code' pc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 :=
     one_predecessor code' pcx1 pc
  /\ one_predecessor code' pcx2 pc
  /\ two_predecessors code' pcc pcx1 pcx2
  /\ one_predecessor code' pcs1 pcc
  /\ one_predecessor code' pcs2 pcc
  /\ one_predecessor code' pcc1 pcs1
  /\ one_predecessor code' pcc2 pcs2.

Ltac simpl_ptree_set_2 :=
  repeat
    match goal with
    | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gss; reflexivity
    | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gso; eauto
    | |- _ <> _ => lia
    | |- Pos.lt _ _ => lia
    end.

Ltac simpl_predecessors :=
  unfold predecessors' in *;
  match goal with
  | ONE:one_predecessor _ ?pc _ |- one_predecessor _ ?pc _ =>
      intros ? ?IN; eapply ONE
  | TWO:two_predecessors _ ?pc _ _ |- two_predecessors _ ?pc _ _ =>
      intros ? ?IN; eapply TWO
  | H:In ?p (make_predecessors _ _) !!! _ |- In ?p (make_predecessors _ _) !!! _ =>
      eapply predecessors_gso; [|eauto]; simpl
  | |- ~(_ \/ _) => apply Classical_Prop.and_not_or; split
  | LT:(fn_entrypoint _ < _)%positive |- _ => lia
  | |- _ <> _ => lia
  end.

Ltac by_wt SOME :=
  eapply wt_instrs in SOME; eauto; inv SOME;
  repeat match goal with | H: valid_successor _ _ |- _ => inv H end.

Lemma max_pc_function_sound_successors f env : forall pc i pc',
    wt_function f env ->
    (fn_code f) ! pc = Some i ->
    In pc' (successors_instr i) ->
    (pc' <= max_pc_function f)%positive.
Proof.
  intros * WT FIND SUCC.
  by_wt WT; simpl in *.
  all:repeat
        match goal with
        | H: _ \/ _ |- _ =>
            destruct H; subst; auto
        | H: False |- _ => inv H
        | H: forall (s : node), In s _ -> valid_successor _ _, IN: In _ _ |- _ =>
            apply H in IN; inv IN
        end.
  all:now (eapply max_pc_function_sound; eauto).
Qed.

Definition transf_cond_inv f code' pc' minpc maxpc :=
  exists pc c rs d1 d2 pred pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 sig1 sig2,
    protected_cond code' pc c rs d1 d2 pred sig1 sig2 (gsr f) (rts f) minpc maxpc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 (Pos.succ (max_pc_function f))
    /\ f.(fn_code)!pc = Some (Icond c rs d1 d2 pred)
    /\ sig1 <> sig2
    /\ protected_cond_preds code' pc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2
    /\ (pc' = pc \/ pc' = pcc \/ pc' = pcc1 \/ pc' = pcc2).

Lemma mk_signatures_neq : forall d1 d2 sig1 sig2,
    mk_signatures d1 d2 = (sig1, sig2) ->
    sig1 <> sig2.
Proof.
  unfold mk_signatures. intros.
  repeat destruct (Int.eq _ _) eqn:?EQ in H; inv H.
  all:repeat
        match goal with
        | H: Int.eq _ _ = true |- _ => apply Int.same_if_eq in H; subst
        end.
  - rewrite <- EQ, EQ0. apply Int.one_not_zero.
  - intros * EQ1; rewrite EQ, EQ1, Int.eq_true in EQ0; inv EQ0.
  - intros * EQ0; rewrite EQ0, Int.eq_true in EQ; inv EQ.
Qed.

Opaque mk_signatures.

Lemma transf_code_cond_inv f env : forall pc' c rs d1 d2 pred,
    wt_function f env ->
    In (Harden CFC) (fn_attr f) ->
    let f' := transf_function f in
    f'.(fn_code)!pc' = Some (Icond c rs d1 d2 pred) ->
    exists minpc maxpc, transf_cond_inv f f'.(fn_code) pc' minpc maxpc.
Proof.
  intros * WT HARDEN ? FIND; subst; simpl in *.

  eapply transf_code_cond_inv' in FIND as LT'; auto.

  destruct (in_dec _ _); try contradiction; simpl.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl in *. exists (max_pc_function f), (st_nextnode s').
  assert (transf_cond_inv f (st_code s') pc' (Pos.succ (max_pc_function f)) (st_nextnode s')) as INV.
  2:{ destruct INV as (?&?&?&?&?&?&?&?&?&?&?&?&?&sig1&sig2&COND&OCOND&SIGNEQ&PREDS&HPC).
      destruct COND as (CRTS&RTS1&RTS2&COND&GSR1&GSR2&T1&T2&?&?).
      destruct PREDS as (PRTS1&PRTS2&PCOND&PGSR1&PGSR2&PT1&PT2).
      unfold transf_cond_inv, protected_cond, protected_cond_preds.
      assert (fn_entrypoint f <= max_pc_function f)%positive as ENTRY.
      { inv WT. inv wt_entrypoint. eapply max_pc_function_sound; eauto. }

      all:
        repeat
          match goal with
          | |- exists _, _ => esplit
          | |- _ /\ _ => split
          | |- Forall _ _ => eassumption
          | |- _ = _ \/ _ = _ \/ _ = _ \/ _ = _ => eassumption
          end;
        repeat match goal with H: Forall _ _ |- _ => inv H end;
        repeat
          match goal with
          | |- Forall _ _ => repeat constructor; lia
          | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gso; eauto
          | _ => simpl_predecessors
          | _ => eauto
          end.
  }

  rewrite PTree.gsspec in FIND. destruct (peq _ _) in FIND; try congruence.
  replace s' with (proj_st (R x s' I)) in * by auto. rewrite <- FOLD in *; simpl; clear FOLD.
  revert FIND.
  eapply proj1, ptree_mfold_rec2
    with (P:=fun m st =>
               (st.(st_code)!pc' = Some (Icond c rs d1 d2 pred) ->
               transf_cond_inv f st.(st_code) pc' _ st.(st_nextnode))
         /\ (forall pc, (pc <= max_pc_function f)%positive -> m!pc = None -> (st_code st)!pc = (fn_code f)!pc)
         /\ (forall pc i pc', (st_code st)!pc = Some i -> In pc' (successors_instr i) -> (pc' < st_nextnode st)%positive)); simpl in *.
  - (* extensionality *)
    intros * EQ H. now setoid_rewrite <-EQ.
  - (* base case *)
    split; [|split].
    + intros * FIND.
      rewrite ? PTree.gsspec in FIND. destruct (peq _ _); try congruence.
      destruct LT' as [LT'|LT'].
      * eapply max_pc_function_sound in FIND. unfold Ple in FIND. lia.
      * inv WT. eapply wt_instrs in FIND. inv FIND. inv H5.
        eapply max_pc_function_sound in H. unfold Ple in H. lia.
    + intros * LE NONE.
      rewrite ? PTree.gso; auto; lia.
    + intros * FIND SUCC. rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); inv FIND; simpl in *.
      * destruct SUCC; lia.
      * eapply max_pc_function_sound_successors in SUCC; eauto. lia.
  - (* inductive case *)
    intros * INCR NONE SOME (IMP1&IMP2&IMP3).

    assert (Pos.lt (Pos.succ (max_pc_function f)) (st_nextnode st1)) as LT1; subst.
    { inv INCR. unfold Ple in *. simpl in *. lia. }

    split; [|split].
    2:{ intros * LE NONE'.
        rewrite PTree.gsspec in NONE'. destruct (peq _ _); try congruence.
        destruct i0; simpl; auto.
        rewrite ? PTree.gsspec. repeat destruct (peq _ _); subst; auto; try congruence; lia.
    }
    2:{ intros * FIND SUCC. clear LT'.
        destruct i0; simpl in *; eauto.
        rewrite ? PTree.gsspec in FIND. repeat destruct (peq _ _); inv FIND; simpl in *.
        all:repeat
            match goal with
            | H: _ \/ _ |- _ => destruct H; subst
            | _ => lia
            | H:(fn_code _)!_ = _ |- _ =>
                by_wt SOME
            | H:(fn_code _)!_ = _ |- _ =>
                eapply max_pc_function_sound in H as ?MAX; unfold Ple in *; lia
            end.
        eapply IMP3 in H0; eauto. lia.
    }

    intros FIND.
    destruct i0; simpl in *; try apply IMP1; auto.
    apply max_pc_function_sound in SOME as LE. unfold Ple in *.
    assert (Pos.lt pc (st_nextnode st1)) as LT by lia.

    assert ((pc' = pc
             \/ pc' = st_nextnode st1
             \/ pc' = (Pos.succ (Pos.succ (st_nextnode st1)))
             \/ pc' = (Pos.succ (Pos.succ (Pos.succ (Pos.succ (st_nextnode st1))))))
            \/ (st_code st1) ! pc' = Some (Icond c rs d1 d2 pred)) as [NOW|LATER]. 2-3:clear FIND.
    { rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); auto; try congruence. }

    + (* The conditional we're interested in *)
      repeat eexists.
      all:repeat simpl_ptree_set_2; auto.
      1-2:repeat constructor; try lia.
      destruct (mk_signatures _ _) eqn:SIGS; simpl.
      eapply mk_signatures_neq; eauto.
      8:destruct NOW as [|[|[|]]]; auto.
      all:clear NOW LT'.
      all:intros ? INP; eapply make_predecessors_correct_3 in INP as (?&FINDP&?).
      all:rewrite ? PTree.gsspec in FINDP; repeat destruct (peq _ _); inv FINDP; simpl in *; auto.
      all:repeat
            match goal with
            | H: _ \/ _ |- _ => destruct H; subst
            | H:False |- _ => inv H
            | H:(fn_code _)!_ = _ |- _ =>
                by_wt SOME
            | H:(fn_code _)!_ = _ |- _ =>
                eapply max_pc_function_sound in H as ?MAX; unfold Ple in *; lia
            | _ => lia
            end.
      all:eapply IMP3 in H; eauto; lia.
    + (* Another one *)
      specialize (IMP1 LATER). clear LATER.
      destruct IMP1 as (?&?&?&?&?&?&?&?&?&?&?&?&?&sig1&sig2&COND&OCOND&SIGNEQ&PREDS&HPC).
      destruct COND as (CRTS&RTS1&RTS2&COND&GSR1&GSR2&T1&T2&?&?).
      destruct PREDS as (PRTS1&PRTS2&PCOND&PGSR1&PGSR2&PT1&PT2).
      repeat inv_Foralls.
      assert (pc <> x0) as NEQ.
      { intros ?; subst.
        rewrite IMP2 in CRTS; auto. by_wt CRTS.
        eapply max_pc_function_sound in H. unfold Ple in *. lia.
      }
      assert (n0 <= max_pc_function f /\ n1 <= max_pc_function f)%positive as (LT2&LT3).
      { by_wt SOME. split; eapply max_pc_function_sound; eauto. }
      repeat eexists. 20:apply HPC. 11,12:eauto.
      all:repeat simpl_ptree_set_2.
      1,2:repeat constructor; lia.
      all:repeat simpl_predecessors; simpl; repeat simpl_predecessors; auto.
      all:try lia.
Qed.

Definition transf_set_gsr_inv f code' pc' minpc maxpc :=
    exists c rs d1 d2 pred pc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 abort sig1 sig2,
    protected_cond code' pc c rs d1 d2 pred sig1 sig2 (gsr f) (rts f) minpc maxpc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2 abort
    /\ protected_cond_preds code' pc pcx1 pcx2 pcc pcs1 pcs2 pcc1 pcc2
    /\ (pc' = pcs1 \/ pc' = pcs2).

Lemma transf_code_set_gsr_inv f env : forall pc' op rs d,
    wt_function f env ->
    In (Harden CFC) (fn_attr f) ->
    let f' := transf_function f in
    f'.(fn_code)!pc' = Some (Iop op rs (gsr f) d) ->
    pc' = fn_entrypoint f'
    \/ exists minpc maxpc, transf_set_gsr_inv f f'.(fn_code) pc' minpc maxpc.
Proof.
  intros * WT HARDEN ? FIND; subst; simpl in *.

  destruct (in_dec _ _); try contradiction; simpl.
  unfold bind in *; simpl in *.
  destruct (ptree_mfold _ _ _) eqn:FOLD; simpl in *.
  rewrite PTree.gsspec in FIND. destruct (peq _ _); auto.
  right.
  exists (max_pc_function f), (st_nextnode s').
  assert (transf_set_gsr_inv f (st_code s') pc' (Pos.succ (max_pc_function f)) (st_nextnode s')) as INV.
  2:{ destruct INV as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&sig1&sig2&COND&PREDS&HPC).
      destruct COND as (CRTS&RTS1&RTS2&COND&GSR1&GSR2&T1&T2&?&?).
      destruct PREDS as (PRTS1&PRTS2&PCOND&PGSR1&PGSR2&PT1&PT2).
      unfold transf_set_gsr_inv, protected_cond, protected_cond_preds.
      assert (fn_entrypoint f <= max_pc_function f)%positive as ENTRY.
      { inv WT. inv wt_entrypoint. eapply max_pc_function_sound; eauto. }

      all:
        repeat
          match goal with
          | |- exists _, _ => esplit
          | |- _ /\ _ => split
          | |- Forall _ _ => eassumption
          | |- _ = _ \/ _ = _ \/ _ = _ \/ _ = _ => eassumption
          end;
        repeat match goal with H: Forall _ _ |- _ => inv H end;
        repeat
          match goal with
          | |- Forall _ _ => repeat constructor; lia
          | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gso; eauto
          | _ => simpl_predecessors
          | _ => eauto
          end.
  }

  replace s' with (proj_st (R x s' I)) in * by auto. rewrite <- FOLD in *; simpl; clear FOLD.
  revert FIND.
  eapply proj1, ptree_mfold_rec2
    with (P:=fun m st =>
               (st.(st_code)!pc' = Some (Iop op rs (gsr f) d) ->
               transf_set_gsr_inv f st.(st_code) pc' _ st.(st_nextnode))
         /\ (forall pc, (pc <= max_pc_function f)%positive -> m!pc = None -> (st_code st)!pc = (fn_code f)!pc)
         /\ (forall pc i pc', (st_code st)!pc = Some i -> In pc' (successors_instr i) -> (pc' < st_nextnode st)%positive)); simpl in *.
  - (* extensionality *)
    intros * EQ H. now setoid_rewrite <-EQ.
  - (* base case *)
    split; [|split].
    + intros * FIND.
      rewrite ? PTree.gsspec in FIND. destruct (peq _ _); try congruence.
      eapply max_reg_function_def in FIND; [|simpl; auto]. unfold Ple, gsr in *. lia.
    + intros * LE NONE.
      rewrite ? PTree.gso; auto; lia.
    + intros * FIND SUCC. rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); inv FIND; simpl in *.
      * destruct SUCC; lia.
      * eapply max_pc_function_sound_successors in SUCC; eauto. lia.
  - (* inductive case *)
    intros * INCR NONE SOME (IMP1&IMP2&IMP3).

    assert (Pos.lt (Pos.succ (max_pc_function f)) (st_nextnode st1)) as LT1; subst.
    { inv INCR. unfold Ple in *. simpl in *. lia. }

    split; [|split].
    2:{ intros * LE NONE'.
        rewrite PTree.gsspec in NONE'. destruct (peq _ _); try congruence.
        destruct i0; simpl; auto.
        rewrite ? PTree.gsspec. repeat destruct (peq _ _); subst; auto; try congruence; lia.
    }
    2:{ intros * FIND SUCC.
        destruct i0; simpl in *; eauto.
        rewrite ? PTree.gsspec in FIND. repeat destruct (peq _ _); inv FIND; simpl in *.
        all:repeat
            match goal with
            | H: _ \/ _ |- _ => destruct H; subst
            | _ => lia
            | H:(fn_code _)!_ = _ |- _ =>
                by_wt SOME
            | H:(fn_code _)!_ = _ |- _ =>
                eapply max_pc_function_sound in H as ?MAX; unfold Ple in *; lia
            end.
        eapply IMP3 in H0; eauto. lia.
    }

    intros FIND.
    destruct i0; simpl in *; try apply IMP1; auto.
    apply max_pc_function_sound in SOME as LE. unfold Ple in *.
    assert (Pos.lt pc (st_nextnode st1)) as LT by lia.

    assert ((pc' = Pos.succ (st_nextnode st1)
             \/ pc' = Pos.succ (Pos.succ (Pos.succ (st_nextnode st1))))
            \/ (st_code st1) ! pc' = Some (Iop op rs (gsr f) d)) as [NOW|LATER]. 2-3:clear FIND.
    { rewrite ? PTree.gsspec in FIND.
      repeat destruct (peq _ _); auto; try congruence.
      all:(inv FIND; unfold rts, gsr in *; try lia). }

    + (* The conditional we're interested in *)
      repeat eexists.
      all:repeat simpl_ptree_set_2; auto.
      1-2:repeat constructor; try lia.
      all:clear NOW.
      all:intros ? INP; eapply make_predecessors_correct_3 in INP as (?&FINDP&?).
      all:rewrite ? PTree.gsspec in FINDP; repeat destruct (peq _ _); inv FINDP; simpl in *; auto.
      all:repeat
            match goal with
            | H: _ \/ _ |- _ => destruct H; subst
            | H:False |- _ => inv H
            | H:(fn_code _)!_ = _ |- _ =>
                by_wt SOME
            | H:(fn_code _)!_ = _ |- _ =>
                eapply max_pc_function_sound in H as ?MAX; unfold Ple in *; lia
            | _ => lia
            end.
      all:eapply IMP3 in H; eauto; lia.
    + (* Another one *)
      specialize (IMP1 LATER). clear LATER.
      destruct IMP1 as (?&?&?&?&?&?&?&?&?&?&?&?&?&?&sig1&sig2&COND&PREDS&HPC).
      destruct COND as (CRTS&RTS1&RTS2&COND&GSR1&GSR2&T1&T2&?&?).
      destruct PREDS as (PRTS1&PRTS2&PCOND&PGSR1&PGSR2&PT1&PT2).
      repeat inv_Foralls.
      assert (pc <> x5) as NEQ.
      { intros ?; subst.
        rewrite IMP2 in CRTS; auto. by_wt CRTS.
        eapply max_pc_function_sound in H. unfold Ple in *. lia.
      }
      assert (n0 <= max_pc_function f /\ n1 <= max_pc_function f)%positive as (LT2&LT3).
      { by_wt SOME. split; eapply max_pc_function_sound; eauto. }
      repeat eexists. 18:apply HPC.
      all:repeat simpl_ptree_set.
      1,2:repeat constructor; lia.
      all:repeat simpl_predecessors; simpl; repeat simpl_predecessors; auto.
Qed.

End predecessors_spec.
