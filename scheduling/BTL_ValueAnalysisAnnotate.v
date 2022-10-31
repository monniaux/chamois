Require Import Coqlib Maps Integers Smallstep OptionMonad.
Require Import Op AST BTL_Invariants BTL Values Registers Memory Globalenvs Linking.
Require Import ValueDomain ValueAOp BTL_ValueAnalysis.
Require ValueAnalysis.

Module Type BTL_VAannotConfig.
  (* If this option is set, the pass will annotate Vtop on non-reachable points
     and instead of non-pointer aval (there is an error if the program reach those addresses). *)
  Parameter conservative_bot : bool.
End BTL_VAannotConfig.

Module BTL_VAannot (C : BTL_VAannotConfig).

Import AAD.

Definition c_Vbot : option aval :=
  if C.conservative_bot then None else Some Vbot.

Definition c_aaddr (a : aval) : option aval :=
  if C.conservative_bot
  then match a with
       | Vbot | I _ | L _ | F _ | FS _ => None
       | Uns p _ | Sgn p _ | Ptr p | Ifptr p =>
           match p with
           | Pbot => None
           | _ => Some a
           end
       end
  else Some a.

Lemma c_addr_correct bc v (a: aval):
  vmatch bc v a ->
  vmatch_opt (Some bc) v (c_aaddr a).
Proof.
  unfold c_aaddr; repeat autodestruct; simpl; trivial; eauto using vmatch_top.
Qed.


Fixpoint transf_iblock_bot (ib : iblock) :=
  match ib with
  | BF _ _ | Bnop _ | Bop _ _ _ _ => ib
  | Bload trap chunk addr args dst iinfo =>
      Bload trap chunk addr args dst (set_addr_aval c_Vbot iinfo)
  | Bstore chunk addr args src iinfo =>
      Bstore chunk addr args src (set_addr_aval c_Vbot iinfo)
  | Bseq b1 b2 =>
      Bseq (transf_iblock_bot b1) (transf_iblock_bot b2)
  | Bcond cond args ifso ifnot iinfo =>
      Bcond cond args (transf_iblock_bot ifso) (transf_iblock_bot ifnot) iinfo
  end.

Fixpoint transf_iblock (rm: romem) (ib : iblock) (s : VA.t) {struct ib}:
  iblock * VA.t :=
  match s with
  | VA.Bot         => (transf_iblock_bot ib, VA.Bot)
  | VA.State ae am =>
  match ib with
  | BF fi iinfo =>
      (ib, VA.Bot)
  | Bnop iinfo =>
      (ib, VA.State ae am)
  | Bop op args res iinfo =>
      (Bop op args res (set_inst_promotable false(*TODO*) iinfo),
       transfer_op rm op args res (mk_astate ae am))
  | Bload trap chunk addr args dst iinfo =>
      let aaddr := eval_static_addressing addr (aregs ae args) in
      let v     := match trap with
                   | TRAP   => loadv chunk rm am aaddr
                   | NOTRAP => Vtop
                   end
      in
      (Bload trap chunk addr args dst (set_addr_aval (c_aaddr aaddr) iinfo),
       VA.State (AE.set dst v ae) am)
  | Bstore chunk addr args src iinfo =>
      let aaddr := eval_static_addressing addr (aregs ae args) in
      let am'   := storev chunk am aaddr (areg ae src)         in
      (Bstore chunk addr args src (set_addr_aval (c_aaddr aaddr) iinfo),
       VA.State ae am')
  | Bseq b1 b2 =>
      let (b1', s1) := transf_iblock rm b1 (VA.State ae am) in
      let (b2', s2) := transf_iblock rm b2 s1                in
      (Bseq b1' b2', s2)
  | Bcond cond args ifso ifnot iinfo =>
      let (s_ifso, s_ifnot) := transfer_condition rm cond args (mk_astate ae am) in
      let (ifso',  s1) := transf_iblock rm ifso  s_ifso  in
      let (ifnot', s2) := transf_iblock rm ifnot s_ifnot in
      (Bcond cond args ifso' ifnot' (set_inst_promotable false(*TODO*) iinfo),
       VA.lub s1 s2)
       (* On a superblock, one of the branches should leave the superblock, so s1 or s2 is VBot. *)
  end end.

Definition transf_function (rm : romem) (f : function) : BTL.function :=
  let an    := analyze rm f in
  let code' := PTree.map (fun i ib =>
                    let ib' := fst (transf_iblock rm (entry ib) (an !! i)) in
                    mk_ibinfo ib' (binfo ib))
                  (fn_code f) in
  BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) code' (fn_entrypoint f) (fn_gm f) (fn_info f).

Definition transf_fundef (rm : romem) (f : fundef) : fundef :=
  AST.transf_fundef (transf_function rm) f.

Definition transf_program (p : program) : BTL.program :=
  AST.transform_program (transf_fundef (ValueAnalysis.romem_for p)) p.


Definition match_prog (p tp: program) :=
  match_program (fun cu f tf => tf = transf_fundef (ValueAnalysis.romem_for cu) f) eq p tp.

Lemma transf_program_match p:
  match_prog p (transf_program p).
Proof.
  apply match_transform_program_contextual; reflexivity.
Qed.


(** Soundness *)

Section iblock_istep.

Variable bc: block_classification.
Variable ge0 ge1: genv.
Variable sp: block.
Hypothesis STACK: bc sp = BCstack.
Hypothesis PRESERVED: forall s : ident, Genv.find_symbol ge1 s = Genv.find_symbol ge0 s.

Definition amatch_state e m (astate : VA.t) :=
  match astate with
  | VA.Bot => False
  | VA.State ae am => ematch bc e ae /\ mmatch bc m am
  end.

Lemma amatch_state_ge e m a a':
  amatch_state e m a ->
  VA.ge a' a ->
  amatch_state e m a'.
Proof.
  unfold amatch_state, VA.ge; destruct a, a'; intuition (eauto using ematch_ge).
Qed.

Lemma transf_iblock_simu rm ib aa e m e' m' ofi
  (MATCH : asmatch rm ge0 bc sp e m aa)
  (STEP : iblock_istep ge0 (Vptr sp Ptrofs.zero) None e m ib e' m' ofi):
  let (ib', aa1) := transf_iblock rm ib (Astate aa) in
  (ofi = None -> exists aa1', aa1 = Astate aa1' /\ asmatch rm ge0 bc sp e' m' aa1') /\
  iblock_istep ge1 (Vptr sp Ptrofs.zero) (Some bc) e m ib' e' m' ofi.
Proof.
  revert aa MATCH; induction STEP; simpl; intros (ae, am) ?; simpl.
  - (* exec_final *)
    split. discriminate 1. constructor.
  - (* exec_nop *)
    split. eexists (mk_astate _ _); split. reflexivity. assumption. constructor.
 - (* exec_op *)
   split.
   + ecase transfer_op_correct; eauto.
   + constructor.
     * erewrite eval_operation_preserved; eauto.
     * simpl; trivial.
 - (* exec_load *)
   case MATCH as [].
   inversion LOAD as [? ? AEVAL|].
   + (* normal load *)
     eapply eval_static_addressing_sound in AEVAL as AMATCH; eauto with va.
     split.
     * eexists (mk_astate _ _); split. reflexivity.
       constructor; auto.
       apply ematch_update; auto.
       case trap; [|eapply vmatch_top]; eapply loadv_sound; eauto.
     * constructor.
       case LOAD as [|]; [econstructor 1 | econstructor 2]; eauto;
         try setoid_rewrite eval_addressing_preserved; eauto.
       apply c_addr_correct; assumption.
   + (* default load *)
     subst; split.
     * eexists (mk_astate _ _); split. reflexivity.
       constructor; auto.
       apply ematch_update; auto.
       constructor.
     * constructor; apply BTL.has_loaded_default; auto.
       intros a AEVAL _.
       erewrite eval_addressing_preserved in AEVAL; eauto.
       eapply eval_static_addressing_sound in AEVAL as AMATCH; eauto with va.
       apply LOAD0; simpl; auto.
 - (* exec_store *)
   case MATCH as [].
   eapply eval_static_addressing_sound in EVAL as AMATCH; eauto with va.
   split.
   + eexists (mk_astate _ _); split. reflexivity.
     constructor; eauto using romatch_storev, storev_sound.
   + econstructor.
     1:erewrite eval_addressing_preserved.
     all:eauto with va.
     apply c_addr_correct; exact AMATCH.
 - (* exec_seq_stop *)
   specialize (IHSTEP (mk_astate ae am)).
   destruct (transf_iblock _ b1) as [b1' [|ae' am']]; case (transf_iblock _ b2) as [b2' s2];
   (split; [discriminate 1|constructor; apply IHSTEP; auto]).
 - (* exec_seq_continue *)
   specialize (IHSTEP1 (mk_astate ae am)).
   destruct (transf_iblock _ b1) as [b1' ?].
   case IHSTEP1 as ((aa1 & ? & MATCH1) & STEP1'); auto; subst.
   specialize (IHSTEP2 aa1).
   destruct (transf_iblock _ b2) as [b2' ?].
   case IHSTEP2 as (? & ?); eauto.
   split; auto.
   econstructor; eauto.
 - (* exec_cond *)
   ecase transfer_condition_correct as (aa1 & ? & MATCH1); eauto.
   destruct transfer_condition as (aa_so & aa_not).
   destruct (transf_iblock _ ifso)  as [ifso'  s1] eqn:eq_so,
            (transf_iblock _ ifnot) as [ifnot' s2] eqn:eq_not.
   set (Goal1 := exists (aa2' : astate), _).
   assert (GOAL1 : forall aa2, s1 = Astate aa2 \/ s2 = Astate aa2 ->
                     asmatch rm ge0 bc sp rs' m' aa2 -> Goal1). {
     unfold Goal1; intros aa2 aa2_eq MATCH2.
     assert (Ge: VA.ge (VA.lub s1 s2) (Astate aa2))
       by (case aa2_eq as [<-|<-]; auto using VA.ge_lub_left, VA.ge_lub_right).
    ecase (filter_astate (VA.lub s1 s2)) as [aa2'|] eqn:FLT.
      2:{ exfalso. apply filter_ge in Ge; auto. rewrite AA.Astate_filter in Ge; congruence. }
    rewrite (AA.filter_Astate FLT) in *.
    exists aa2'; split. reflexivity.
    eapply asmatch_ge; eauto.
  }
   destruct b; subst;
   epose proof (IH := IHSTEP aa1 MATCH1); rewrite ?eq_so, ?eq_not in IH; case IH as (MATCH2 & STEP');
    (split;
     [intro; case MATCH2 as (aa2 & ? & ?); auto; eapply GOAL1; eauto
     |econstructor; eauto]).
Qed.

End iblock_istep.

Section program.

Variable prog: program.
Variable tprog: program.

Hypothesis TRANSL: match_prog prog tprog.

Let ge0 := Genv.globalenv prog.
Let ge1 := Genv.globalenv tprog.

Lemma ge_find_symbol (s : ident):
  Genv.find_symbol ge1 s = Genv.find_symbol ge0 s.
Proof.
  apply (Genv.find_symbol_match TRANSL).
Qed.

Local Hint Resolve ge_find_symbol : core.

Lemma ge_find_function (fp : reg + ident) rs f:
  find_function ge0 fp rs = Some f ->
  exists cunit,
    find_function ge1 fp rs = Some (transf_fundef (ValueAnalysis.romem_for cunit) f) /\
    linkorder cunit prog.
Proof.
  intro F0; apply (find_function_match TRANSL) in F0 as (cu & ? & ? & ? & ?); subst; eauto.
Qed.


Inductive match_stackframe: stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      sp res f pc rs cu
      (LINK: linkorder cu prog)
      : match_stackframe (BTL.Stackframe res f sp pc rs)
                         (BTL.Stackframe res (transf_function (get_prog_info cu) f) sp pc rs).

Definition match_stackframes : list stackframe -> list stackframe -> Prop :=
  list_forall2 match_stackframe.

Inductive match_states0 rm : state -> state -> Prop :=
  | match_states_norm stk stk' f pc sp rs m _bc bc
      (STACK: match_stackframes stk stk')
      : match_states0 rm (State stk f sp pc rs m _bc)
                         (State stk' (transf_function rm f) sp pc rs m bc)
  | match_states_call stk stk' f args m _bc bc
      (STACK: match_stackframes stk stk')
      : match_states0 rm (Callstate stk f args m _bc)
                         (Callstate stk' (transf_fundef rm f) args m bc)
  | match_states_return stk stk' v m _bc bc
      (STACK: match_stackframes stk stk')
      : match_states0 rm (Returnstate stk  v m _bc)
                         (Returnstate stk' v m  bc)
   .

Definition state_bc (s : state) : block_classification :=
  match s with
  | State _ _ _ _ _ _ bc
  | Callstate _ _ _ _ bc
  | Returnstate _ _ _ bc
      => bc
  end.

Inductive match_states (st st' : state) : Prop :=
  match_states_intro
    (cu : program) (LINK: linkorder cu prog)
    (SOUND: AA.sound_state_base (get_prog_info cu) ge0 (state_bc st') st)
    (MATCH: match_states0 (get_prog_info cu) st st').

Lemma transfer_step st0 t st1 st0'
  (STEP  : step false ge0 st0 t st1)
  (MATCH : match_states st0 st0')
  (OSOUND: AA.sound_state prog st0):
  exists st1',
    step true ge1 st0' t st1' /\ match_states st1 st1'.
Proof.
  eapply AA.sound_step in OSOUND; eauto.
  inversion STEP; try rename bc into _bc; try rename bc' into _bc'; subst; inv MATCH; inv MATCH0; simpl in *.
  2,3:exploit AA.sound_step_base; eauto; intros [bc' SOUND'].
  - (* exec_iblock *)
    case STEP0 as (rs' & m' & fin & ISTEP & FIN).
    inversion SOUND; subst.
    cut (exists st1',
          final_step ge1 stk' (transf_function (get_prog_info cu) f) (Vptr sp0 Ptrofs.zero) rs' m' bc fin t st1' /\
          match_states st1 st1'). {
      intros (st1' & FIN' & ?); exists st1'; repeat split; auto.
      eapply exec_iblock.
      - etransitivity. apply PTree.gmap.
        unfold analyze; rewrite PC, AN; simpl; reflexivity.
      - simpl.
        exists rs', m', fin; split; auto.
        eapply transf_iblock_simu with (ge0 := ge0) (ge1 := ge1) in ISTEP as ISTEP'; eauto.
        destruct transf_iblock. apply ISTEP'.
    }
    exploit AA.sound_step_base_exec_iblock; eauto; intros SOUND'.
    inversion FIN; try rename bc' into _bc'; subst; simpl in *.
    2,5:case SOUND' as [bc' SOUND'].
    1,2,6:solve [eexists; split;
                  [econstructor;eauto
                  |exists cu; [auto | simpl;apply SOUND' | constructor;auto]]].
    + (* exec_Bbuiltin *)
      eexists; split; [|exists cu; auto].
      * econstructor; eauto.
        -- eapply Events.eval_builtin_args_preserved; eauto.
        -- eapply Events.external_call_symbols_preserved; eauto.
           eapply (Genv.senv_match TRANSL).
      * exact SOUND'.
      * constructor; auto.
    (* When executing calls, [ge_find_function] gives a new [cu'] for the callee.
       We recover the soundness with respect to the analysis with [cu'] using [OSOUND]. *)
    + (* exec_Bcall *)
      apply ge_find_function in H as (cu' & ? & ?).
      clear SOUND'; apply AA.sound_state_inv with (cunit := cu') in OSOUND as [bc' SOUND']; auto.
      eexists; split; [|exists cu'; auto].
      * econstructor. eassumption.
        case fd; reflexivity.
      * exact SOUND'.
      * repeat (constructor; auto).
    + (* exec_Btailcall *)
      apply ge_find_function in H as (cu' & ? & ?).
      clear SOUND'; apply AA.sound_state_inv with (cunit := cu') in OSOUND as [bc' SOUND']; auto.
      eexists; split; [|exists cu'; auto].
      * econstructor; eauto.
        case fd; reflexivity.
      * exact SOUND'.
      * constructor; auto.

  - (* exec_function_internal *)
    eexists; split; [|exists cu; auto].
    + eapply exec_function_internal with (f:=transf_function (get_prog_info cu) f); simpl; eauto.
    + exact SOUND'.
    + constructor; auto.

  - (* exec_function_external *)
    eexists; split; [|exists cu; auto].
    + eapply exec_function_external; auto.
      eapply Events.external_call_symbols_preserved; eauto.
      eapply (Genv.senv_match TRANSL).
    + exact SOUND'.
    + constructor; auto.

  - (* exec_return *)
    clear cu LINK SOUND.
    inversion STACK as [|? ? ? ? STACK0 STACK1].
    inv STACK0.
    apply AA.sound_state_inv with (cunit := cu) in OSOUND as [bc' SOUND']; auto.
    eexists; split; [|exists cu; auto].
    + eapply exec_return.
    + exact SOUND'.
    + constructor; auto.
Qed.


Theorem transf_program_correct:
  forward_simulation (sem false prog) (sem true tprog).
Proof.
  eapply forward_simulation_step
    with (fun s s' => AA.sound_state prog s /\ match_states s s');
    simpl.
  - apply (Genv.senv_match TRANSL).
  - intros ? INI.
    apply AA.sound_initial in INI as SOUND.
    inv INI.
    ecase (Genv.find_funct_ptr_match TRANSL) as (cu & ? & ? & ? & ?); eauto; subst.
    ecase AA.sound_state_inv as [bc SOUND_b]; eauto.
    eexists; repeat split.
    + econstructor.
      * eapply (Genv.init_mem_match TRANSL); eauto.
      * rewrite ge_find_symbol, (match_program_gen_main _ _ _ _ _ TRANSL). eassumption.
      * eassumption.
      * destruct f; simpl in *; assumption.
    + intros; exploit AA.sound_state_inv; eauto.
    + exists cu; eauto. do 2 constructor.
  - intros ? ? ? [_ MATCH].
    inversion 1; subst; inv MATCH; inv MATCH0; inv STACK.
    constructor.
  - intuition.
    ecase transfer_step as (s2' & ? & ?); eauto.
    exists s2'; intuition.
    eapply AA.sound_step; eauto.
Qed.

End program.

End BTL_VAannot.
