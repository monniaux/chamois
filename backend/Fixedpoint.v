Require Import Maps.
Require Import Lattice.
Require Import Coqlib.
Require Import Iteration.
Require Import Classical. (* not really needed *)
Require Kildall.

Module Solver (NS: Kildall.NODE_SET) (L: SEMILATTICE).
  Module NodeMap := PMap.
  Definition node := positive.

  Definition nodemap_ge (m1 m2 : PMap.t L.t) :=
    forall x, L.ge (m1 !! x) (m2 !! x).
  
  Record state :=
    mkstate
      { state_map : NodeMap.t L.t;
        state_unstable : NS.t }.

  Definition update_once (s : state) (n : node) (update : L.t): state :=
    let map := s.(state_map) in
    let previous := NodeMap.get n map in
    let updated := L.lub previous update in 
    let changed := negb (L.beq previous updated) in
    let map' := if changed
                then NodeMap.set n updated map
                else map in
    if changed
    then {| state_map := map';
            state_unstable := NS.add n s.(state_unstable) |}
    else s.

  Lemma update_once_unstable_remains:
    forall s n n' update
      (IN : NS.In n s.(state_unstable)),
      NS.In n (update_once s n' update).(state_unstable).
  Proof.
    intros.
    unfold update_once.
    pose proof (L.beq_correct (state_map s) !! n' (L.lub (state_map s) !! n' update)) as BEQ.
    destruct L.beq; cbn in *.
    assumption.
    pose proof (NS.add_spec n' n (state_unstable s)) as ADD.
    apply ADD.
    auto.
  Qed.

  Definition increase_b (a b : L.t) :=
    negb (L.beq a (L.lub a b)).

  Definition increase a b := increase_b a b = true.

  Lemma update_once_unstable_insert:
    forall s n update
           (UNSTABLE : increase (NodeMap.get n s.(state_map)) update),
      NS.In n (update_once s n update).(state_unstable).
  Proof.
    intros.
    unfold update_once, increase, increase_b in *.
    rewrite UNSTABLE; cbn.
    rewrite (NS.add_spec n n (state_unstable s)).
    auto.
  Qed.

  Lemma update_once_map_stable_remains:
    forall s n update n'
      (NOT_IN : ~NS.In n' (update_once s n update).(state_unstable)),
      (update_once s n update).(state_map) !! n' =
        s.(state_map) !! n'.
  Proof.
    intros.
    unfold update_once in *.
    destruct L.beq; cbn in *.
    reflexivity.
    destruct (peq n n').
    { subst n'.
      rewrite NS.add_spec in NOT_IN.
      exfalso. auto.
    }
    apply NodeMap.gso.
    congruence.
  Qed.
  
  Lemma update_once_unstable_back:
    forall s n' n update
           (UNSTABLE : NS.In n' (update_once s n update).(state_unstable)),
      (n'=n /\ increase (NodeMap.get n s.(state_map)) update) \/
        (NS.In n' s.(state_unstable)).
  Proof.
    unfold update_once, increase, increase_b.
    intros.
    destruct L.beq eqn:EQ; cbn in *.
    { auto. }
    rewrite NS.add_spec in UNSTABLE.
    destruct UNSTABLE as [LEFT | RIGHT].
    { left. auto.
    }
    right. auto.
  Qed.
      
  Definition update_multiple (s0 : state)
             (updates : list (node * L.t)%type): state :=
    List.fold_left (fun s (update : (node * L.t)%type)  =>
                      let (node, v) := update in
                      update_once s node v) updates s0.
  
  Lemma update_multiple_unstable_remains:
    forall updates s n
           (IN : NS.In n s.(state_unstable)),
      NS.In n (update_multiple s updates).(state_unstable).
  Proof.
    induction updates.
    { cbn. auto. }
    simpl update_multiple.
    destruct a as [n' update].
    intros.
    apply IHupdates.
    apply update_once_unstable_remains.
    assumption.
  Qed.

  Lemma update_multiple_unstable_insert:
    forall updates s (n : node) (update : L.t)
           (IN : In (n, update) updates)
           (UNSTABLE : increase (NodeMap.get n s.(state_map)) update),
      NS.In n (update_multiple s updates).(state_unstable).
  Proof.
    induction updates.
    { cbn.
      intros.
      exfalso.
      assumption.
    }
    intros.
    destruct a as [n' update'].
    cbn in IN.
    destruct IN as [IN | IN]; simpl update_multiple.
    { inv IN.
      apply update_multiple_unstable_remains.
      apply update_once_unstable_insert.
      assumption.
    }
    pose proof (classic
          (NS.In n  (update_once s n' update').(state_unstable))) as IN_OR_NOT.
    destruct IN_OR_NOT as [IN2 | NOT_IN2].
    { apply update_multiple_unstable_remains.
      assumption.
    }
    apply IHupdates with (update := update).
    assumption.
    unfold update_once.
    destruct L.beq eqn:EQ; cbn.
    assumption.
    destruct (peq n n'); cycle 1.
    { rewrite NodeMap.gso by congruence.
      assumption.
    }
    subst n'.
    rewrite NodeMap.gss.
    unfold increase, increase_b.
    pose proof (L.beq_correct (L.lub (state_map s) !! n update')
                              (L.lub (L.lub (state_map s) !! n update') update)) as EQ_CORRECT.
    destruct (L.beq (L.lub (state_map s) !! n update')
                    (L.lub (L.lub (state_map s) !! n update') update)).
    2: reflexivity.
    exfalso.
    pose proof (EQ_CORRECT eq_refl) as EQ2.
    clear EQ_CORRECT.
    apply NOT_IN2.
    apply update_once_unstable_insert.
    unfold increase, increase_b in *.
    pose proof (L.beq_correct (state_map s) !! n
                              (L.lub (state_map s) !! n update')) as EQ_CORRECT.
    destruct (L.beq (state_map s) !! n (L.lub (state_map s) !! n update')).
    2: reflexivity.
    pose proof (EQ_CORRECT eq_refl) as EQ3.
    clear EQ_CORRECT.
    exfalso.
    discriminate.
  Qed.
    
  Lemma update_multiple_unstable_back:
    forall updates n s
           (UNSTABLE : NS.In n (update_multiple s updates).(state_unstable)),
      (exists update, In (n, update) updates)  \/
        (NS.In n s.(state_unstable)).
  Proof.
    induction updates; intros.
    { auto. }
    simpl update_multiple in UNSTABLE.
    destruct a as [n' update'].
    cbn.
    destruct (IHupdates _ _ UNSTABLE) as [[update LEFT] | RIGHT].
    { left.
      exists update.
      auto.
    }
    destruct (update_once_unstable_back _ _ _ _ RIGHT) as [[ EQ LEFT'] | RIGHT'].
    { subst n'.
      left.
      exists update'.
      auto.
    }
    auto.
  Qed.
  
  Lemma update_multiple_map_stable_remains:
    forall updates s n'
      (NOT_IN : ~NS.In n' (update_multiple s updates).(state_unstable)),
      (update_multiple s updates).(state_map) !! n' =
        s.(state_map) !! n'.
  Proof.
    induction updates; intros.
    reflexivity.
    destruct a as [n update].
    simpl update_multiple in *.
    rewrite IHupdates by assumption.
    apply update_once_map_stable_remains.
    intro IN'.
    apply NOT_IN.
    apply update_multiple_unstable_remains.
    assumption.
  Qed.
  
  Definition initialize := update_multiple
                             {| state_map := NodeMap.init L.bot ;
                                state_unstable := NS.empty |}.
  Lemma initialize_unstable_correct:
    forall updates (n : node) (update : L.t)
           (IN : In (n, update) updates)
           (UNSTABLE : increase L.bot update),
      NS.In n (initialize updates).(state_unstable).
  Proof.
    intros.
    apply update_multiple_unstable_insert with (update := update).
    assumption.
    cbn.
    rewrite NodeMap.gi.
    assumption.
  Qed.

  Lemma NS_pick_add:
    forall ns n ns'
      (PICKED : (NS.pick ns = Some (n, ns'))),
      (forall n', NS.In n' ns <-> NS.In n' (NS.add n ns')).
  Proof.
    intros.
    pose proof (NS.pick_some ns n ns' PICKED) as PICK_SOME.
    rewrite NS.add_spec.
    rewrite PICK_SOME.
    split; auto.
  Qed.

  Lemma Nge_lub:
    forall a b c
           (NGE : ~ L.ge (L.lub a b) c),
      ~ L.ge a c.
  Proof.
    intros.
    intro GE.
    apply NGE.
    apply L.ge_trans with (y := a).
    - apply L.ge_lub_left.
    - assumption.
  Qed.

  Lemma eq_lub_ge:
    forall a b
           (EQ : L.eq a (L.lub a b)), (L.ge a b).
  Proof.
    intros.
    apply L.ge_trans with (y := L.lub a b).
    - apply L.ge_refl. assumption.
    - apply L.ge_lub_right.
  Qed.
  
  Lemma update_once_greater2:
    forall s n update,
      (L.ge ((state_map (update_once s n update)) !! n) update).
  Proof.
    intros.
    unfold update_once.
    pose proof (L.beq_correct (state_map s) !! n (L.lub (state_map s) !! n update)) as CORRECT.
    destruct L.beq; cbn in *.
    { apply eq_lub_ge. auto. }
    rewrite NodeMap.gss.
    apply L.ge_lub_right.
  Qed.

  Lemma update_once_greater1:
    forall s n update n',
      (L.ge ((state_map (update_once s n update)) !! n')
            ((state_map s) !! n')).
  Proof.
    intros.
    unfold update_once.
    pose proof (L.beq_correct (state_map s) !! n (L.lub (state_map s) !! n update)) as CORRECT.
    destruct L.beq; cbn in *.
    { apply L.ge_refl.
      apply L.eq_refl.
    }
    destruct (peq n n') as [EQ | NEQ].
    { subst n'.
      rewrite NodeMap.gss.
      apply L.ge_lub_left.
    }
    rewrite NodeMap.gso by congruence.
    apply L.ge_refl.
    apply L.eq_refl.
  Qed.

  Lemma update_multiple_greater1:
    forall updates s n',
      (L.ge ((state_map (update_multiple s updates)) !! n')
            ((state_map s) !! n')).
  Proof.
    induction updates; intros.
    { cbn.
      apply L.ge_refl.
      apply L.eq_refl.
    }
    simpl update_multiple.
    destruct a as [node update].
    eapply L.ge_trans.
    - apply IHupdates.
    - apply update_once_greater1.
  Qed.

  Lemma update_multiple_greater2:
    forall updates s n update
           (IN : In (n, update) updates),
      (L.ge ((state_map (update_multiple s updates)) !! n)
            update).
  Proof.
    induction updates; intros.
    contradiction.
    destruct a as [n0 update0].
    destruct IN as [FIRST | OTHERS].
    { inv FIRST.
      simpl update_multiple.     
      eapply L.ge_trans.
      - apply update_multiple_greater1.
      - apply update_once_greater2.
    }
    simpl update_multiple.
    apply IHupdates.
    assumption.
  Qed.
      
  Section STEP.

    Variable f : node -> L.t -> list (node * L.t)%type.
    Hypothesis f_strict : forall n,
        (f n L.bot) = nil.

    Definition stabilized_node (s : state) (n : node) :=
      forall (n' : node) (v' : L.t)
        (IN_UPDATE : In (n', v') (f n (NodeMap.get n s.(state_map))))
        (INCREASE : ~L.ge (NodeMap.get n' s.(state_map)) v'),
      NS.In n (s.(state_unstable)).
    
    Lemma update_once_stabilized_remains:
      forall s n nu update
        (STABLE : stabilized_node s n),
        stabilized_node (update_once s nu update) n.
    Proof.
      unfold stabilized_node, update_once.
      intros.
      pose proof (L.beq_correct (state_map s) !! nu (L.lub (state_map s) !! nu update)) as EQZ.
      destruct L.beq; cbn in *.
      { pose proof (EQZ eq_refl) as EQ. 
        clear EQZ.
        eauto.
      }
      clear EQZ.
      apply NS.add_spec.
      destruct (peq nu n) as [ EQ | nu_NEQ_n].
      { subst nu.
        auto.
      }
      right.
      rewrite NodeMap.gso in IN_UPDATE by congruence.
      destruct (peq nu n') as [ nu_EQ_n' | nu_NEQ_n' ].
      { subst nu.
        rewrite NodeMap.gss in INCREASE.
        apply (STABLE _ _ IN_UPDATE).
        eapply Nge_lub.
        eassumption.
      }
      rewrite NodeMap.gso in INCREASE by congruence.
      eauto.
    Qed.        

    Lemma update_multiple_stabilized_remains:
      forall updates s n
        (STABLE : stabilized_node s n),
        stabilized_node (update_multiple s updates) n.
    Proof.
      induction updates; simpl update_multiple; intros.
      assumption.
      destruct a as [nu update].
      apply IHupdates.
      apply update_once_stabilized_remains.
      assumption.
    Qed.

    Lemma update_multiple_greater1:
      forall updates s n,
        (L.ge (state_map (update_multiple s updates)) !! n).
    Proof.

    Lemma stabilize_node:
      forall s n,
      stabilized_node
        (update_multiple s (f n (state_map s) !! n)) n.
    Proof.
      unfold stabilized_node.
      intros.
      
      destruct (classic (NS.In n (state_unstable (update_multiple s (f n (state_map s) !! n))))) as [IN | NOT_IN].
      assumption.
      
      rewrite update_multiple_map_stable_remains in IN_UPDATE by assumption.

      destruct (peq n n') as [ n_EQ_n' | n_NEQ_n'].
      { subst n'.
        apply update_multiple_unstable_insert with (update := v').
        assumption.
        rewrite update_multiple_map_stable_remains in INCREASE by assumption.
        unfold increase, increase_b.
        pose proof (L.beq_correct (state_map s) !! n (L.lub (state_map s) !! n v')) as CORRECT.
        destruct L.beq; cycle 1.
        reflexivity.
        exfalso.
        pose proof (CORRECT eq_refl) as EQ.
        clear CORRECT.
        apply INCREASE.
        apply eq_lub_ge.
        assumption.
      }
      exfalso.
      update_multiple_map_stable_remains
      Check update_multiple_unstable_insert.
    Admitted.
    
    Definition stability_invariant (s : state) :=
      forall n, (stabilized_node s n).
  
    Lemma initialize_stable :
      forall l, (stability_invariant (initialize l)).
    Proof.
      unfold initialize, stability_invariant, stabilized_node in *.
      intros.
      destruct (classic (NS.In n
    (state_unstable
       (update_multiple
          {| state_map := NodeMap.init L.bot; state_unstable := NS.empty |} l)))) as [ IN | NOT_IN].
      assumption.
      rewrite update_multiple_map_stable_remains in IN_UPDATE by assumption.
      cbn in IN_UPDATE.
      rewrite NodeMap.gi in IN_UPDATE.
      rewrite f_strict in IN_UPDATE.
      contradiction.
    Qed.
    
    Definition step (s : state) : option state :=
      match NS.pick (state_unstable s) with
      | None => None
      | Some(node, unstable') =>
          Some (update_multiple {| state_map := s.(state_map);
                                  state_unstable := unstable' |}
                                (f node (NodeMap.get node s.(state_map))))
      end.

    Definition is_stable (m : NodeMap.t L.t) :=
      forall (n n': node) (v' : L.t)
        (IN_UPDATE : In (n', v') (f n (NodeMap.get n m))),
        L.ge (NodeMap.get n' m) v'.

    Lemma step_end : forall s
        (INVARIANT : stability_invariant s)
        (END : (step s) = None),
        is_stable (s.(state_map)).
    Proof.
      unfold step.
      intro.
      pose proof (NS.pick_none (state_unstable s)) as NONE.
      destruct NS.pick as [[n update] | ].
      { intro. discriminate. }
      intros.
      unfold is_stable, stability_invariant, stabilized_node, increase, increase_b in *.
      intros.
      destruct (classic (L.ge (state_map s) !! n' v')) as [GE | NGE].
      assumption.
      pose proof (INVARIANT _ _ _ IN_UPDATE NGE) as INCR.
      pose proof (L.beq_correct (state_map s) !! n' (L.lub (state_map s) !! n' v')) as EQ_CORRECT.
      destruct L.beq; cycle 1.
      { exfalso.
        apply (NONE n eq_refl).
        auto.
      }
      apply L.ge_trans with (y :=  (L.lub (state_map s) !! n' v')).
      { apply L.ge_refl.
        auto.
      }
      apply L.ge_lub_right.
    Qed.

    Lemma step_invariant:
      forall s s' (INVARIANT : (stability_invariant s))
                   (STEP : (step s) = (Some s')),
                   (stability_invariant s').
    Proof.
      unfold step, stability_invariant.
      intros.
      
      (* pose proof (NS.pick_none (state_unstable s)) as PICK_NONE. *)
      pose proof (NS.pick_some (state_unstable s)) as PICK_SOME.
      destruct (NS.pick (state_unstable s)).
      2: discriminate.
      destruct p as [picked_node after_picking].
      pose proof (PICK_SOME picked_node after_picking eq_refl) as PICKED.
      clear PICK_SOME.
      
      inv STEP.

      destruct (peq picked_node n) as [EQ | NEQ].
      { subst picked_node.
        admit.
      }

      assert (NS.In n (state_unstable s) <->
                NS.In n after_picking) as EQV.
      { rewrite (PICKED n).
        tauto.
      }
      
      apply update_multiple_stabilized_remains.
      unfold stabilized_node in *.
      cbn.
      intros.
      rewrite <- EQV.
      eapply INVARIANT; eassumption.
    Admitted.

    (*
      apply 
      
      destruct (classic (NS.In n after_picking)) as [IN_AFTER_PICKING | NOT_IN_AFTER_PICKING].
      { apply update_multiple_unstable_remains.
        assumption. }
      
      destruct (classic (NS.In n
    (state_unstable
       (update_multiple
          {| state_map := state_map s; state_unstable := after_picking |}
          (f picked_node (state_map s) !! picked_node))))) as [IN_final | NOT_IN_final].
      assumption.
      rewrite update_multiple_map_stable_remains in IN_UPDATE by assumption.
      cbn in IN_UPDATE.

      destruct (classic (increase (state_map s) !! n' v')) as [INC | NOT_INC].
      { pose proof (INVARIANT _ _ _ IN_UPDATE INC) as UNSTABLE.
        destruct (peq n picked_node) as [EQ_picked | NEQ_picked].
        { admit. }
        rewrite (PICKED n) in UNSTABLE.
        destruct UNSTABLE as [ UNS | IN_after_picking].
        congruence.
        apply update_multiple_unstable_remains.
        assumption.
      }

      rewrite update_multiple_map_stable_remains in INCREASE; cycle 1.
      { intro UNS'.
      
      pose proof (PICKED n) as PICKED_n.
      assert (n = picked_node \/ ~NS.In n (state_unstable s)) as REMOVAL_CASES.
      { destruct (classic (NS.In n (state_unstable s))) as [IN_START | OUT_START].
        2: auto; fail.
        left.
        rewrite PICKED_n in IN_START.
        destruct IN_START.
        congruence.
        contradiction.
      }
      
      destruct REMOVAL_CASES as [REMOVED | NOT_REMOVED].
      { subst n.
        destruct (classic (NS.In picked_node
    (state_unstable
       (update_multiple
          {| state_map := state_map s; state_unstable := after_picking |}
          (f picked_node (state_map s) !! picked_node))))) as [IN_final | NOT_IN_final].
        assumption.
        rewrite update_multiple_map_stable_remains in IN_UPDATE by assumption.
        cbn in IN_UPDATE.
        exfalso.
        
        apply update_multiple_unstable_insert with (update := v').
        
        
        pose proof (INVARIANT _ _ _ IN_UPDATE).
        
      

        { auto. }
        rewrite PICKED in OUT_START.
        exfalso.
        apply OUT_START.
        
        pose proof (PICKED n) as EQV.
        
    Admitted. *)

    Definition step_ret :=
      fun s =>
        match step s with
        | None => inl s.(state_map)
        | Some s' => inr s'
        end.
    
    Definition next_fixpoint :=
      PrimIter.iterate _ _ step_ret.

    Lemma next_fixpoint_solves :
      forall s (INVARIANT : stability_invariant s) m
        (SOLVED : (next_fixpoint s) = Some m),
        is_stable m.
    Proof.
      unfold next_fixpoint.
      intros.
      apply PrimIter.iterate_prop with (step := step_ret) (P := stability_invariant) (a := s).
      2, 3: assumption.
      intros a INV.
      unfold step_ret.
      destruct (step a) as [s' | ] eqn:STEP.
      {
        pose proof (step_invariant a s').
        auto.
      }
      apply step_end; auto.
    Qed.
      
    Variable initial :  list (node * L.t)%type.

    Definition solution_opt := next_fixpoint (initialize initial).

    Lemma solution_stable : forall solution,
        solution_opt = Some solution -> is_stable solution.
    Proof.
      unfold solution_opt.
      intros.
      apply next_fixpoint_solves with (s := initialize initial).
      apply initialize_stable.
      assumption.
    Qed.
  End STEP.
End Solver.
