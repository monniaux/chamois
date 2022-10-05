(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*              David Monniaux, CNRS, VERIMAG                          *)
(*                                                                     *)
(* *********************************************************************)

Require Import FunInd.
Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import Compopts AST Linking.
Require Import Values Memory Globalenvs Builtins Events.
Require Import Registers Op BTL.
Require Import ZIntervalDomain ZIntervalAOp Liveness.
Require Import BTL_AnalysisLib.
Require List.
Require MultiFixpoint.
Require Kildall.

Module DS := MultiFixpoint.Solver(Kildall.NodeSetForward)(Interval_Analysis).
(** * The dataflow analysis *)

Definition areg (ae: aenv) (r: reg) : ival := AE.get r ae.
Definition aregs (ae: aenv) (rl: list reg) : list ival := List.map (areg ae) rl.

Fixpoint ae_set_multiple (regs : list reg) (avals : list ival) (ae : aenv): aenv :=
  match regs, avals with
  | (r::regs0), (av::avals0) =>
      ae_set_multiple regs0 avals0 (AE.set r av ae)
  | nil, _ | _, nil => ae
  end.

Definition transfer_condition (cond: condition) (regs: list reg) (ae : aenv) : aenv :=
  ae_set_multiple regs (filter_static_condition cond (aregs ae regs)) ae.

Definition outcome :=  (Interval_Analysis.t * (option final))%type.
Definition outcomes := binary_tree outcome.

Definition apply_on_outcomes (f : aenv -> outcomes):=
  apply_at_leaves
  (fun (oc : outcome) =>
     let (s, final) := oc in
     match s with
     | None => binary_tree_leaf oc
     | Some ae =>
         match final with
         | Some _ => binary_tree_leaf oc
         | None => f ae
         end
     end).

Fixpoint transfer_iblock (ib : iblock) (ae: aenv) :
  outcomes :=
  match ib with
  | BF fi iinfo => binary_tree_leaf ((Some ae), (Some fi))
  | Bnop iinfo => binary_tree_leaf ((Some ae), None)
  | Bop op args res iinfo =>
      let a := eval_static_operation op (aregs ae args) in
      binary_tree_leaf ((Some (AE.set res a ae)), None)
  | Bload _ chunk addr args dst iinfo =>
      binary_tree_leaf ((Some (AE.set dst Itop ae)), None)
  | Bstore chunk addr args src iinfo =>
      binary_tree_leaf ((Some ae), None)
  | Bseq b1 b2 =>
      apply_on_outcomes (transfer_iblock b2)
                        (transfer_iblock b1 ae)
  | Bcond cond args ifso ifnot iinfo =>
      match eval_static_condition cond (aregs ae args) with
      | Bnone => binary_tree_leaf (None, None)
      | Just b =>
          transfer_iblock (if b then ifso else ifnot) ae
      | Btop | Any_bool =>
          binary_tree_split
            (transfer_iblock ifso
              (transfer_condition cond args ae))
            (transfer_iblock ifnot
              (transfer_condition (negate_condition cond) args ae))
      end
  end.
      
Definition final_outcome := (exit * Interval_Analysis.t)%type.
Definition final_outcomes := binary_tree (list final_outcome).

Fixpoint abuiltin_arg (ae: aenv) (ba: builtin_arg reg) : ival :=
  match ba with
  | BA r => areg ae r
  | BA_int n => intconst n
  | BA_long n => longconst n
  | BA_float _
  | BA_single _
  | BA_loadstack _ _
  | BA_addrstack _
  | BA_loadglobal _ _ _
  | BA_addrglobal _ _ => Itop
  | BA_splitlong hi lo => longofwords (abuiltin_arg ae hi) (abuiltin_arg ae lo)
  | BA_addptr ba1 ba2 =>
      let v1 := abuiltin_arg ae ba1 in
      let v2 := abuiltin_arg ae ba2 in
      if Archi.ptr64 then addl v1 v2 else add v1 v2
  end.

Definition set_builtin_res (br: builtin_res reg) (av: ival) (ae: aenv) : aenv :=
  match br with
  | BR r => AE.set r av ae
  | _ => ae
  end.

Definition transfer_builtin_default
              (ae: aenv)
              (args: list (builtin_arg reg)) (res: builtin_res reg) :=
  Some (set_builtin_res res Itop ae).

Definition eval_static_builtin_function
              (ae: aenv)
              (bf: builtin_function) (args: list (builtin_arg reg)) :=
  match builtin_function_sem bf
                 (map val_of_ival (map (abuiltin_arg ae) args)) with
  | Some v => ival_of_val v
  | None => None
  end.

Definition transfer_builtin
              (ae: aenv) (ef: external_function)
              (args: list (builtin_arg reg)) (res: builtin_res reg) :=
  match ef, args with
  | EF_vload chunk, addr :: nil =>
      Some (set_builtin_res res Itop ae)
  | EF_vstore chunk, addr :: v :: nil =>
      Some (set_builtin_res res Itop ae)
  | EF_memcpy sz al, dst :: src :: nil =>
      Some (set_builtin_res res Itop ae)
  | (EF_annot _ _ _ | EF_debug _ _ _), _ =>
      Some (set_builtin_res res Itop ae)
  | EF_annot_val _ _ _, v :: nil =>
      let av := abuiltin_arg ae v in
      Some (set_builtin_res res av ae)
  | EF_builtin name sg, _ =>
      match lookup_builtin_function name sg with
      | Some bf => 
          match eval_static_builtin_function ae bf args with
          | Some av => Some (set_builtin_res res av ae)
          | None => transfer_builtin_default ae args res
          end
      | None => transfer_builtin_default ae args res
      end
  | _, _ =>
      transfer_builtin_default ae args res
  end.
Check eval_builtin_arg.
Lemma abuiltin_arg_sound:
  forall {F V : Type} (ge : Genv.t F V) rs m ae sp
  (EMATCH : ematch rs ae)
  a v
  (EVAL : eval_builtin_arg ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m a v),
  vmatch v (abuiltin_arg ae a).
Proof.
  induction a; intros; inv EVAL; simpl; eauto with ival.
  destruct Archi.ptr64; auto with ival.
Qed.

Lemma abuiltin_args_sound:
  forall {F V : Type} (ge : Genv.t F V) rs sp m ae
  (EMATCH : ematch rs ae)
  al vl
  (EVAL : eval_builtin_args ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl),
  list_forall2 vmatch vl (map (abuiltin_arg ae) al).
Proof.
  intros until vl. induction 1; simpl.
- constructor.
- constructor; auto. eapply abuiltin_arg_sound; eauto.
Qed.

Lemma set_builtin_res_sound:
  forall rs ae v av res,
  ematch rs ae ->
  vmatch v av ->
  ematch (regmap_setres res v rs) (set_builtin_res res av ae).
Proof.
  intros. destruct res; simpl; auto. apply ematch_update; auto.
Qed.

Lemma eval_static_builtin_function_sound:
  forall {F V : Type} (ge : Genv.t F V)
         rs sp m ae (bf: builtin_function) al vl v va,
  ematch rs ae ->
  eval_builtin_args ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl ->
  eval_static_builtin_function ae bf al = Some va ->
  builtin_function_sem bf vl = Some v ->
  vmatch v va.
Proof.
  unfold eval_static_builtin_function; intros.
  exploit (abuiltin_args_sound ge); eauto. 
  set (vla := map (abuiltin_arg ae) al) in *. intros VMA.
  destruct (builtin_function_sem bf (map val_of_ival vla)) as [v0|] eqn:A; try discriminate.
  assert (LD: Val.lessdef v0 v).
  { apply val_inject_lessdef.
    exploit (bs_inject _ (builtin_function_sem bf)). 
    apply val_inject_list_lessdef. eapply list_val_of_ival_sound; eauto.
    rewrite A, H2; simpl. auto.
  }
  inv LD. apply ival_of_val_sound; auto. discriminate.
Qed.

Definition transfer_final (fi : final) (ae: aenv)
          : list final_outcome :=
  match fi with
  | Bgoto exit => (exit, Some ae) :: nil
  | Breturn arg => nil
  | Bcall sig reg_ident args res exit =>
      (exit, Some (AE.set res Itop ae)) :: nil
  | Btailcall sig reg_ident args => nil
  | Bbuiltin ef args res exit =>
      (exit, transfer_builtin ae ef args res) :: nil
  | Bjumptable arg exits =>
      mapi (fun i exit =>
      (exit, Some (AE.set arg (intconst (Int.repr i)) ae))) exits
  end.

Definition transfer_block (ib : iblock) (ae: aenv) :
  final_outcomes :=
  apply_at_leaves
    (fun (oc : outcome) =>
       let (s, ofi) := oc in
       binary_tree_leaf
         (match ofi with
          | Some fi =>
              match s with
              | None => nil
              | Some ae => transfer_final fi ae
              end
          | None => nil
          end))
    (transfer_iblock ib ae).

Definition flat_transfer_block ibi ae :=
   flatten_outcomes (transfer_block ibi.(entry) ae).

Definition transfer (co : code) (n : positive) (va : Interval_Analysis.t) :
  list (positive * Interval_Analysis.t)%type :=
  match va with
  | None => nil
  | Some ae =>
      match PTree.get n co with
      | Some ibi => flat_transfer_block ibi ae
      | None => nil
      end
  end.

Definition itv_analysis_top := Some AE.top.

Definition analyze (f : function) :=
  let entry := Some (einit_regs f.(fn_params))  in
  match
    DS.solution_opt (transfer f.(fn_code))
                    ((f.(fn_entrypoint), entry)::nil) with
  | Some solution => solution
  | None => PMap.init itv_analysis_top
  end.


Lemma transfer_strict:
   forall co n,
     (transfer co n Interval_Analysis.bot) = nil.
Proof.
  reflexivity.
Qed.

Lemma ge_va_top: forall s', Interval_Analysis.ge itv_analysis_top s'.
Proof.
  unfold itv_analysis_top, Interval_Analysis.ge.
  intros.
  destruct s'; constructor.
Qed.

Lemma analyze_successor:
  forall f n ae ibi n' s'
  (ANALYZE : (analyze f)!!n = Some ae)
  (AT : f.(fn_code)!n = Some ibi)
  (IN : In (n', s') (flat_transfer_block ibi ae)),
  Interval_Analysis.ge (analyze f)!!n' s'.
Proof.
  unfold analyze; intros.
  set (entry := Some (einit_regs f.(fn_params))) in *.
  destruct DS.solution_opt eqn:SOL; cycle 1.
  { rewrite PMap.gi.
    apply ge_va_top.
  }
  pose proof (DS.solution_stable _ (transfer_strict _) _ _ SOL) as STABLE.
  apply STABLE with (n := n).
  unfold transfer.
  rewrite ANALYZE.
  rewrite AT.
  assumption.
Qed.

Section LOCAL.
Variable ge: genv.
Variable sp: block.

Lemma analyze_succ:
  forall e f n ae ibi n' ae'
  (ANALYZE : (analyze f)!!n = Some ae)
  (AT : f.(fn_code)!n = Some ibi)
  (IN : In (n', Some ae') (flat_transfer_block ibi ae))
  (EMATCH : ematch e ae'),
  exists ae'',
     (analyze f)!!n' = Some ae''
  /\ ematch e ae''.
Proof.
  intros.
  pose proof (analyze_successor _ _ _ _ _ _ ANALYZE AT IN) as SUCC.
  unfold Interval_Analysis.ge in SUCC.
  destruct ((analyze f) # n') as [ae'' | ] eqn:ANALYZE'.
  2: contradiction.
  exists ae''. split. reflexivity.
  eapply ematch_ge; eauto.
Qed.

Lemma ematch_restrict:
  forall e ae (av : ival) r
         (VMATCH : vmatch (e # r) av)
         (EMATCH : ematch e ae),
    ematch e (AE.set r av ae).
Proof.
  unfold ematch.
  intros.
  assert (ae <> AE.bot) as NOT_BOT.
  { intro BOT.
    pose proof (EMATCH r) as EMATCH_r.
    rewrite BOT in EMATCH_r.
    rewrite AE.get_bot in EMATCH_r.
    inv EMATCH_r.
  }
  assert ( ~ AVal.eq av AVal.bot) as NOT_BOT2.
  { intro BOT.
    rewrite BOT in VMATCH.
    inv VMATCH.
  }
  rewrite (AE.gsspec r r0 NOT_BOT NOT_BOT2).
  destruct (peq r0 r).
  { subst r0.
    assumption.
  }
  apply EMATCH.
Qed.

Lemma ematch_restrict_multiple:
  forall regs avals e ae 
         (ARG_MATCH : list_forall2 vmatch (e ## regs) avals)
         (EMATCH : ematch e ae),
    (ematch e (ae_set_multiple regs avals ae)).
Proof.
  induction regs; cbn; intros.
  assumption.
  inv ARG_MATCH.
  apply IHregs.
  assumption.
  apply ematch_restrict; assumption.
Qed.

Lemma areg_sound:
  forall e ae r, ematch e ae -> vmatch (e#r) (areg ae r).
Proof.
  intros. apply H.
Qed.

Lemma aregs_sound:
  forall e ae rl, ematch e ae -> list_forall2 vmatch (e##rl) (aregs ae rl).
Proof.
  induction rl; simpl; intros. constructor. constructor; auto. apply areg_sound; auto.
Qed.

Hint Resolve areg_sound aregs_sound : ival.

Lemma transfer_condition_sound:
  forall cond regs e m ae
         (EMATCH : ematch e ae)
         (COND : eval_condition cond (e ## regs) m = Some true),
    (ematch e (transfer_condition cond regs ae)).
Proof.
  intros.
  unfold transfer_condition.
  apply ematch_restrict_multiple. 2: assumption.
  apply filter_static_condition_sound with (m := m). 2: assumption.
  apply aregs_sound.
  assumption.
Qed.

Definition match_outcomes e (ofi : option final) :=
  match_tree
    (fun l =>
       match l with
       | ((Some ae), ofi') =>
           ematch e ae /\
             ofi = ofi'
       | (None, _) => False
       end).

Lemma match_outcomes_iff_exists:
  forall e ofi tr,
    match_outcomes e ofi tr <->
      exists ae,
        In_tree ((Some ae), ofi) tr /\ ematch e ae.
Proof.
  induction tr; cbn.
  { destruct a as (v & ofi').
    destruct v.
    { split.
      - intro. exists a. intuition congruence.
      - intros (ae & EQ & EM). inv EQ. auto.
    }
    split.
    { intro. contradiction. }
    { intros (EM & EQ & OFI). inv EQ.
    }
  }
  rewrite IHtr1. rewrite IHtr2.
  clear IHtr1. clear IHtr2.
  intuition trivial.
  - destruct H0 as (ae & IN & EM).
    exists ae.
    tauto.
  - destruct H0 as (ae & IN & EM).
    exists ae.
    tauto.
  - destruct H as (ae & IN & EM).
    destruct IN.
    1: left.
    2: right.
    all: exists ae; tauto.
Qed.

Lemma match_apply_on_outcomes1 : forall
    oc1 f2 e1 fi1
    (MATCH1 : match_outcomes e1 (Some fi1) oc1),
    match_outcomes e1  (Some fi1) (apply_on_outcomes f2 oc1).
Proof.
  induction oc1; cbn; intros.
  - destruct a as (s1, ofi1).
    destruct s1 as [ae1 | ].
    2: contradiction.
    destruct MATCH1 as (EMATCH1 & OFI1).
    subst ofi1.
    cbn. auto.
  - destruct MATCH1 as [MATCH1_LEFT | MATCH1_RIGHT].
    + left. apply IHoc1_1 with (e1 := e1); auto.
    + right. apply IHoc1_2 with (e1 := e1); auto.
Qed.

Lemma match_apply_on_outcomes2 : forall
    oc1 f2 e1 e2 ofi2
    (MATCH1 : match_outcomes e1 None oc1)
    (MATCH2 :
      forall ae1,
        ematch e1 ae1 ->
      match_outcomes e2 ofi2 (f2 ae1)),                    
    match_outcomes e2 ofi2 (apply_on_outcomes f2 oc1).
Proof.
  induction oc1; cbn; intros.
  - destruct a as (s1, ofi1).
    destruct s1 as [ae1 |].
    2: contradiction.
    destruct MATCH1 as (EMATCH1 & OFI1).
    subst ofi1.
    auto.
  - destruct MATCH1 as [MATCH1_LEFT | MATCH1_RIGHT].
    + left. apply IHoc1_1 with (e1 := e1); auto.
    + right. apply IHoc1_2 with (e1 := e1); auto.
Qed.

Lemma transfer_iblock_correct :
  forall ib ae e m e' m' ofi
    (EMATCH : ematch e ae)
    (STEP : iblock_istep ge  (Vptr sp Ptrofs.zero) e m ib e' m' ofi),
    match_outcomes e' ofi (transfer_iblock ib ae).
Proof.
  induction ib; cbn; intros; inv STEP.
  - auto.
  - auto.
  - (* Bop *)
    rename m' into m.
    split. 2: auto; fail.
    apply ematch_update; auto.
    apply (eval_static_operation_sound ge sp op (e ## args) m v (aregs ae args));
    eauto with ival.
  - (* Bload *)
    auto with ival.
  - (* Bstore *)
    auto.

  - (* Bseq: final on first part *)
    apply match_apply_on_outcomes1.
    apply IHib1 with (e := e) (m := m) (m' := m'); auto.
    
  - (* Bseq *)
    apply match_apply_on_outcomes2 with (e1 := rs1).
    + apply IHib1 with (e := e) (m := m) (m' := m1); auto.
    + intros.
      apply IHib2 with (e := rs1) (m := m1) (m' := m'); auto.
  - (* Bcond *)
    assert (list_forall2 (vmatch) e ## args (aregs ae args)) as ARGS by auto with ival.
    pose proof (eval_static_condition_sound cond (e ## args) m (aregs ae args) ARGS) as COND.
    destruct (eval_static_condition cond (aregs ae args)); inv COND.
    + congruence.
    + replace b0 with b by congruence.
      destruct b.
      * apply IHib1 with (e := e) (m := m) (m' := m'); auto.
      * apply IHib2 with (e := e) (m := m) (m' := m'); auto.
    + cbn.
      destruct b.
      * left.
        apply IHib1 with (e := e) (m := m) (m' := m').
        apply transfer_condition_sound with (m := m).
        all: assumption.
      * right.
        assert (eval_condition (negate_condition cond) e ## args m = Some true) as COND'.
        { rewrite eval_negate_condition.
          rewrite EVAL.
          reflexivity.
        }
        apply IHib2 with (e := e) (m := m) (m' := m').
        apply transfer_condition_sound with (m := m).
        all: assumption.
    + cbn.
      destruct b.
      * left.
        apply IHib1 with (e := e) (m := m) (m' := m').
        apply transfer_condition_sound with (m := m).
        all: assumption.
      * right.
        assert (eval_condition (negate_condition cond) e ## args m = Some true) as COND'.
        { rewrite eval_negate_condition.
          rewrite EVAL.
          reflexivity.
        }
        apply IHib2 with (e := e) (m := m) (m' := m').
        apply transfer_condition_sound with (m := m).
        all: assumption.
Qed.

Definition transfer_final_nobuiltin_correct:
  forall fi stack f ae e m tr pc' e' m'
    (EMATCH : ematch e ae)
    (STEP : final_step ge stack f (Vptr sp Ptrofs.zero) e m fi tr
                       (State stack f (Vptr sp Ptrofs.zero) pc' e' m'))
    (NOBUILTIN: match fi with
             | Bbuiltin _ _ _ _ => False
             | _ => True
             end),
    exists ae',
    In (pc', Some ae') (transfer_final fi ae) /\
    ematch e' ae'.
Proof.
  destruct fi; intros; cbn; inv STEP.
  - (* goto *)
    exists ae. auto.
  - (* builtin *)
    contradiction.
  - (* jumptable *)
    eexists.
    split.
    { apply list_nth_z_in with (n := Int.unsigned n).
      erewrite list_nth_z_mapi by eassumption.
      reflexivity.
    }
    apply ematch_restrict. 2: assumption.
    rewrite H3.
    rewrite Int.repr_unsigned.
    constructor. apply zmatch_intconst.
Qed.
End LOCAL.

Section SOUNDNESS.

Variable prog: program.
Variable ge: genv.

(** Properties of the dataflow solution. *)

Lemma analyze_entrypoint:
  forall f vl,
  exists ae,
     (analyze f)!!(fn_entrypoint f) = Some ae
  /\ ematch (RTL.init_regs vl (fn_params f)) ae.
Proof.
  intros.
  unfold analyze.
  set (entry := Some (einit_regs f.(fn_params))).
  destruct DS.solution_opt as [res|] eqn:FIX.
  - assert (A: Interval_Analysis.ge res!!(fn_entrypoint f) entry).
    { eapply DS.solution_includes_initial. eassumption.
      constructor. reflexivity.
    }
    destruct (res!!(fn_entrypoint f)) as [ae | ]; cbn in A.
    2: contradiction.
    exists ae.
    split. auto.
    eapply ematch_ge. 2: eassumption. apply ematch_init. constructor.
  - exists AE.top.
    split. apply PMap.gi.
    apply ematch_ge with (einit_regs (fn_params f)).
    apply ematch_init. constructor. apply AE.ge_top.
Qed.

(** * Soundness proof *)

(* This comes from ValueAnalysis.v but we have different types, this seems difficult to factor *)

Inductive sound_stack: list stackframe -> Prop :=
  | sound_stack_nil:
      sound_stack nil
  | sound_stack_call:
      forall res f sp pc e stk ae
        (STK: sound_stack stk)
        (AN: Interval_Analysis.ge (analyze f)!!pc (Some (AE.set res Itop ae)))
        (EM: ematch e ae),
        sound_stack (Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk).

Inductive sound_state_base: state -> Prop :=
  | sound_regular_state:
      forall s f sp pc e m ae
        (STK: sound_stack s)
        (AN: (analyze f)!!pc = Some ae)
        (EM: ematch e ae),
      sound_state_base (State s f (Vptr sp Ptrofs.zero) pc e m)
  | sound_call_state:
      forall s fd args m
        (STK: sound_stack s),
      sound_state_base (Callstate s fd args m)
  | sound_return_state:
      forall s v m
        (STK: sound_stack s),
      sound_state_base (Returnstate s v m).

Lemma sound_stack_istep:
  forall ib fin stack ae rs m rs' m' sp
         (EM : ematch rs ae)
         (SOUND : sound_stack stack)
         (ISTEP : iblock_istep ge (Vptr sp Ptrofs.zero) rs m 
                               ib rs' m' fin),
    sound_stack stack.
Proof.
  induction ib; intros; inv ISTEP; trivial.
Qed.

Lemma sound_succ_state:
  forall pc ae ibi ae' s f sp pc' e' m'
  (ANALYZE : (analyze f)!!pc = Some ae)
  (AT : f.(fn_code)!pc = Some ibi)
  (IN : In (pc', Some ae') (flat_transfer_block ibi ae))
  (EMATCH : ematch e' ae')
  (SOUND : sound_stack s),
  sound_state_base (State s f (Vptr sp Ptrofs.zero) pc' e' m').
Proof.
  intros. exploit analyze_succ; eauto. intros (ae'' & AN & EM).
  econstructor; eauto.
Qed.

Lemma propagate_to_final: forall ib fin ae ae' x
    (MID : match_tree      
          (fun l : Interval_Analysis.t * option final => l = (Some ae', Some fin))
          (transfer_iblock (entry ib) ae))
    (END : In x (transfer_final fin ae')),
    In x (flat_transfer_block ib ae).
Proof.
  intros.
  unfold flat_transfer_block.
  rewrite In_binary_tree_flatten_outcomes.
  unfold transfer_block.
  apply apply_match_tree with (P := (fun l : Interval_Analysis.t * option final => l = (Some ae', Some fin))).
  intros.
  subst. exact END.
  assumption.
Qed.   

Theorem sound_step_base:
  forall st t st', BTL.step ge st t st' -> sound_state_base st -> sound_state_base st'.
Proof.
  induction 1; intro SOUND; inv SOUND.
  -  rename s into st'.
    rename t into trace.
    destruct STEP as (rs' & m' & fin & ISTEP & FINAL).
    pose proof (transfer_iblock_correct ge sp0 (entry ib) ae rs m rs' m' (Some fin) EM ISTEP) as MATCH_ISTEP.
    rewrite match_outcomes_iff_exists in MATCH_ISTEP.
    destruct MATCH_ISTEP as (ae' & IN' & EM').
    unfold In_tree in IN'.
    inversion FINAL.
    all: try assert (match fin with
              | Bbuiltin _ _ _ _ => False
                     | _ => True
                     end) as NOBUILTIN by (subst fin; trivial).
    + (* goto *)
      subst st'; destruct (transfer_final_nobuiltin_correct ge sp0 fin stack f ae' rs' m' trace _ rs' m' EM' FINAL NOBUILTIN) as (ae'' & IN'' & EM'').
      apply propagate_to_final with (ib := ib) (ae := ae) in IN''.
      2: assumption.
      eapply sound_succ_state; eauto.

    + (* return *)
      inv H.
      apply sound_return_state; auto.
  
    + (* call *)
      subst.
      eapply propagate_to_final with (ib := ib) (ae := ae) in IN'; cycle 1.
      { cbn. left. reflexivity. }
      exploit analyze_successor; eauto.
      intro SUCC.
      apply sound_call_state.
      econstructor; eassumption.

    + (* tailcall *)
      apply sound_call_state; auto.

    + (* builtin *)
      subst.
      eapply propagate_to_final with (ib := ib) (ae := ae) in IN'; cycle 1.
      { cbn. left. reflexivity. }
      subst.
      set (aargs := map (abuiltin_arg ae') args) in *.
      assert (ARGS: list_forall2 vmatch vargs aargs) by (eapply abuiltin_args_sound; eauto).
      destruct ef.

      all: unfold transfer_builtin, transfer_builtin_default in IN'; fold aargs in IN'.
      ++ eapply sound_succ_state; eauto.
         apply set_builtin_res_sound; eauto with ival.
      ++ destruct (lookup_builtin_function name sg) as [bf|] eqn:LK.
         destruct (eval_static_builtin_function ae' bf args) as [av|] eqn:ES; auto.
          { cbn in H0. red in H0. rewrite LK in H0. inv H0.
            eapply sound_succ_state; eauto. simpl; auto.
            apply set_builtin_res_sound; auto.
            eapply eval_static_builtin_function_sound; eauto.
          }
          { cbn in H0. red in H0. rewrite LK in H0. inv H0.
            eapply sound_succ_state; eauto.
            apply set_builtin_res_sound; auto with ival.
          }
          eapply sound_succ_state; eauto.
          { apply set_builtin_res_sound; auto with ival. }
        ++ (* runtime *)
          eapply sound_succ_state; eauto.
           { apply set_builtin_res_sound; auto with ival. }
        ++ (* volatile load *)
          inv H0. destruct args as [ | addr l]; subst aargs; inv ARGS.
          destruct l; cycle 1.
          { cbn in H6. inv H6. }
          clear H6.
          eapply sound_succ_state; eauto.
          apply set_builtin_res_sound; auto with ival.            
        ++ (* volatile store *)
          inv H0. inv H. inv H5. inv H6.
          exploit (abuiltin_arg_sound ge).
          exact EM'. exact H3.
          intro MATCH_v.
          exploit (abuiltin_arg_sound ge).
          exact EM'. exact H3.
          intro MATCH_addr.
          eapply sound_succ_state; eauto.
          { apply set_builtin_res_sound; auto with ival. }

        ++ (* malloc *)
          inv H0.
          eapply sound_succ_state; eauto.
          { apply set_builtin_res_sound; auto with ival. }
          
        ++ (* free *)
          inv H0.
          { eapply sound_succ_state; eauto.
            { apply set_builtin_res_sound; auto with ival. }
          }
          { eapply sound_succ_state; eauto.
            { apply set_builtin_res_sound; auto with ival. }
          }
          
        ++ (* memcpy *)
          inv H0. inv H. inv H12. inv H13.
           exploit (abuiltin_arg_sound ge).
          exact EM'.
          exact H11.
          intro MATCH1.
          exploit (abuiltin_arg_sound ge).
          exact EM'.
          exact H10.
          intro MATCH2.
          eapply sound_succ_state; eauto.
          { apply set_builtin_res_sound; eauto.
            constructor. }
        ++ (* annot *)
          inv H0.
          eapply sound_succ_state; eauto.
          apply set_builtin_res_sound; auto with ival.
        ++ (* annot_val *)
          inv H0.
          destruct args.
          { eapply sound_succ_state; eauto.
            apply set_builtin_res_sound; auto with ival. }          
          destruct args; cycle 1.
          { eapply sound_succ_state; eauto.
            apply set_builtin_res_sound; auto with ival.
          }
          { eapply sound_succ_state; eauto.
            inv ARGS.
            apply set_builtin_res_sound; auto with ival.
          }
        ++ (* inline_asm *)
           eapply sound_succ_state; eauto.
          { apply set_builtin_res_sound; auto with ival. }

        ++ (* debug *)
          inv H0.
          eapply sound_succ_state; eauto.
          apply set_builtin_res_sound; auto with ival.
          
        ++ (* profiling *)
          inv H0.
          eapply sound_succ_state; eauto.
          apply set_builtin_res_sound; auto with ival.
          
    + (* jumptable *)
      subst st'.
      destruct (transfer_final_nobuiltin_correct ge sp0 fin stack f ae' rs' m' trace _ rs' m' EM' FINAL NOBUILTIN) as (ae'' & IN'' & EM'').
      apply propagate_to_final with (ib := ib) (ae := ae) in IN''.
      2: assumption.
      eapply sound_succ_state; eauto.

  - (* internal call *)
    destruct (analyze_entrypoint f args) as (ae & AN & EM).
    econstructor; eauto.

  - (* external call *)
    econstructor; eauto.

  - (* return *)
    inv STK.
    destruct (analyze f)#pc as [ |ae' am'] eqn:EQ; simpl in AN; try contradiction.
    eapply sound_regular_state; eauto.
    eapply ematch_ge; eauto. apply ematch_update; auto with ival.
Qed.
End SOUNDNESS.

Section INITIAL2.
Variable prog: program.

Let ge := Genv.globalenv prog.
  
Theorem initial_mem_matches:
  forall m
  (INIT : Genv.init_mem prog = Some m),
  exists bc,
     genv_match bc ge
  /\ bc_below bc (Mem.nextblock m)
  /\ ValueAnalysis.bc_nostack bc
  /\ (forall cunit, linkorder cunit prog -> romatch bc m (romem_for cunit))
  /\ (forall b, Mem.valid_block m b -> bc b <> BCinvalid).
Proof.
  intros.
  exploit ValueAnalysis.initial_block_classification; eauto. intros (bc & GE & BELOW & NOSTACK & INV & VALID).
  exists bc; ValueAnalysis.splitall; auto.
  intros.
  assert (A: ValueAnalysis.initial_mem_match bc m ge).
  { eapply (ValueAnalysis.alloc_globals_match prog bc GE) with (m := Mem.empty); auto.
    red. unfold Genv.find_symbol; simpl; intros.
    rewrite ValueAnalysis.genv_find_empty in H1.
    discriminate.
  }
  assert (B: ValueAnalysis.romem_consistent (prog_defmap prog) (romem_for cunit)) by (apply romem_for_consistent_2; auto).
  red; intros.
  exploit B; eauto. intros (v & DM & RO & NVOL & DEFN & EQ).
  rewrite Genv.find_def_symbol in DM. destruct DM as (b1 & FS & FD).
  rewrite <- Genv.find_var_info_iff in FD.
  assert (b1 = b).
  { rewrite INV with (b:=b) in FS by auto.
    congruence.
  }
  subst b1.
  split. subst ab. apply ValueAnalysis.store_init_data_list_summary. constructor.
  split. subst ab. eapply A; eauto.
  exploit Genv.init_mem_characterization; eauto.
  intros (P & Q & R).
  intros; red; intros. exploit Q; eauto. intros [U V].
  unfold Genv.perm_globvar in V; rewrite RO, NVOL in V. inv V.
Qed.

Inductive sound_state: state -> Prop :=
  | sound_state_intro: forall st,
      (forall cunit, linkorder cunit prog -> sound_state_base cunit ge st) ->
      sound_state st.

Theorem sound_step:
  forall st t st', step ge st t st' -> sound_state st -> sound_state st'.
Proof.
  intros. inv H0. constructor; intros. eapply sound_step_base; eauto.
Qed.

Remark sound_state_inv:
  forall st cunit,
  sound_state st -> linkorder cunit prog -> sound_state_base cunit ge st.
Proof.
  intros. inv H. eauto.
Qed.

Require Import Axioms.

Theorem sound_initial:
  forall st, initial_state prog st -> sound_state st.
Proof.
  destruct 1.
  exploit initial_mem_matches; eauto.
  intros (bc & GE & BELOW & NOSTACK & RM & VALID).
  constructor; intros. apply sound_call_state with bc.
- constructor.
- simpl; tauto.
- apply RM; auto.
- apply mmatch_inj_top with m0.
  replace (inj_of_bc bc) with (Mem.flat_inj (Mem.nextblock m0)).
  eapply Genv.initmem_inject; eauto.
  symmetry; apply extensionality; unfold Mem.flat_inj; intros x.
  destruct (plt x (Mem.nextblock m0)).
  apply inj_of_bc_valid; auto.
  unfold inj_of_bc. erewrite bc_below_invalid; eauto.
- exact GE.
- exact NOSTACK.
Qed.
End INITIAL2.
