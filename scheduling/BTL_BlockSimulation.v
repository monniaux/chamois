Require Import Coqlib Maps.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import RTL Op Registers OptionMonad BTL.

Require Import Errors Linking BTL_SEtheory BTL_SEimpl.

(** External oracle *)
Axiom oracletosplit: BTL.function -> BTL.code * gluemap.

Extract Constant oracletosplit => "BTL_Scheduleraux.btl_scheduler".

(* a specification of the verification to do on each function *)
Record match_function (gm: gluemap) (f1 f2: BTL.function) : Prop := {
  preserv_fnsig: fn_sig f1 = fn_sig f2;
  preserv_fnparams: fn_params f1 = fn_params f2;
  preserv_fnstacksize: fn_stacksize f1 = fn_stacksize f2;
  preserv_entrypoint: fn_entrypoint f1 = fn_entrypoint f2;
  trivial_glueinv_entrypoint: only_liveness (gm (fn_entrypoint f1));
  frame_tree_ok: forall pc, (frame_tree f2) pc = build_frame (gm pc);
  match_sexec_ok: forall pc ib1, (fn_code f1)!pc = Some ib1 ->
                    exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec_gi gm (entry ib1) (entry ib2) pc;
}.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_Internal gm f f': match_function gm f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Local Open Scope option_monad_scope.

Inductive match_stackframes (ge: genv) (MF: gluemap -> function -> function -> function -> Prop) (glue: iblock_common_context -> glueinv -> regset -> Prop) gm f0:
  stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      f f' pc sp res rs rs'
      (TRANSF: MF gm f0 f f')
      (HMATCH: forall v m, glue (Bcctx ge sp (rs#res <- v) m) (gm pc) (rs'#res <- v))
      : match_stackframes ge MF glue gm f0 (BTL.Stackframe res f sp pc rs) (BTL.Stackframe res f' sp pc rs').

Definition glue_eqext ctx (gi: glueinv) rs := eqlive_reg (fun _ => True) (crs0 ctx) rs.
Definition glue_eqlive ctx (gi: glueinv) rs:= eqlive_reg (build_frame gi) (crs0 ctx) rs.

Definition MF_both (gm: gluemap) (f0 f f': function) := f = f0 /\ match_function gm f0 f'.
Definition MF_target (gm: gluemap) (f0 f f': function) := f = f' /\ match_function gm f0 f'.

Lemma match_stackframes_compose_eqext ge gm f0 stf1 stf2:
  match_stackframes ge MF_both glue_eqext gm f0 stf1 stf2 ->
  forall stf3, match_stackframes ge MF_target match_gi gm f0 stf2 stf3 ->
  match_stackframes ge MF_both match_gi gm f0 stf1 stf3.
Proof.
  unfold MF_target, MF_both, glue_eqext.
  destruct 1; intros stf3 MATCH0; inv MATCH0; intuition subst.
  simpl in *. econstructor; eauto.
  intros; generalize (HMATCH v m).
  intros; eapply eq_ext_match_gi; try eassumption.
  simpl; eauto.
Qed.

Lemma match_stackframes_decompose_eqext ge gm f0 stf1 stf3:
  match_stackframes ge MF_both match_gi gm f0 stf1 stf3 ->
  exists stf2, match_stackframes ge MF_both glue_eqext gm f0 stf1 stf2
   /\ match_stackframes ge MF_target match_gi gm f0 stf2 stf3.
Proof.
  unfold MF_target, MF_both, glue_eqext.
  destruct 1; intuition; subst.
  econstructor; split; econstructor; simpl; eauto.
Qed.

Lemma match_stackframes_compose_eqlive ge gm f0 stf1 stf2:
  match_stackframes ge MF_target match_gi gm f0 stf1 stf2 ->
  forall stf3, match_stackframes ge MF_target glue_eqlive gm f0 stf2 stf3 ->
  match_stackframes ge MF_target match_gi gm f0 stf1 stf3.
Proof.
  unfold MF_target, glue_eqlive.
  destruct 1; intros stf3 MATCH0; inv MATCH0; intuition subst.
  simpl in *; econstructor; eauto.
  intros; eapply match_gi_eqlive; eauto.
Qed.

Lemma match_stackframes_decompose_eqlive ge gm f0 stf1 stf3:
  match_stackframes ge MF_target match_gi gm f0 stf1 stf3 ->
  exists stf2, match_stackframes ge MF_target match_gi gm f0 stf1 stf2
   /\ match_stackframes ge MF_target glue_eqlive gm f0 stf2 stf3.
Proof.
  unfold MF_target, glue_eqlive.
  destruct 1; intuition; subst.
  econstructor; split; econstructor; simpl; eauto.
Qed.

(* TODO remove this when doing simplification on eqlive *)
Lemma match_stackframes_eqlive ge gm f0 stf1 stf2:
  match_stackframes ge MF_target match_gi gm f0 stf1 stf2 ->
  forall stf3, eqlive_stackframes stf2 stf3 ->
  match_stackframes ge MF_target match_gi gm f0 stf1 stf3.
Proof.
  unfold MF_target.
  destruct 1; intros stf3 EQUIV; inv EQUIV; intuition subst.
  econstructor; eauto. unfold match_gi in *; intros.
  inversion H0. erewrite frame_tree_ok in EQUIV0; eauto.
  rewrite <- EQUIV0; eauto.
  unfold build_frame. rewrite H. trivial.
Qed.

Local Hint Resolve match_stackframes_compose_eqlive match_stackframes_compose_eqext match_stackframes_eqlive: core.

Inductive match_stacks ge MF glue: list (gluemap * function) -> list stackframe -> list stackframe -> Prop :=
   | match_stacks_nil: match_stacks ge MF glue nil nil nil
   | match_stacks_cons gm f0 stf stf' gstk stk stk': 
      match_stackframes ge MF glue gm f0 stf stf' ->
      match_stacks ge MF glue gstk stk stk' ->
      match_stacks ge MF glue ((gm,f0)::gstk) (stf::stk) (stf'::stk').

Lemma match_stacks_compose_eqext ge gstk stk1 stk2:
  match_stacks ge MF_both glue_eqext gstk stk1 stk2 ->
  forall stk3, match_stacks ge MF_target match_gi gstk stk2 stk3 ->
  match_stacks ge MF_both match_gi gstk stk1 stk3.
Proof.
  induction 1; intros stk3 MATCH0; inv MATCH0; econstructor; eauto.
Qed.

Lemma match_stacks_decompose_eqext ge gstk stk1 stk3:
  match_stacks ge MF_both match_gi gstk stk1 stk3 ->
  exists stk2, match_stacks ge MF_both glue_eqext gstk stk1 stk2
   /\ match_stacks ge MF_target match_gi gstk stk2 stk3.
Proof.
  induction 1.
  - eexists; split; econstructor.
  - destruct IHmatch_stacks as (stk2 & K1 & K2).
    exploit match_stackframes_decompose_eqext; eauto.
    intros (stf2 & F1 & F2).
    eexists; split; econstructor; eauto.
Qed.

Lemma match_stacks_compose_eqlive ge gstk stk1 stk2:
  match_stacks ge MF_target match_gi gstk stk1 stk2 ->
  forall stk3, match_stacks ge MF_target glue_eqlive gstk stk2 stk3 ->
  match_stacks ge MF_target match_gi gstk stk1 stk3.
Proof.
  induction 1; intros stk3 MATCH0; inv MATCH0; econstructor; eauto.
Qed.

Lemma match_stacks_decompose_eqlive ge gstk stk1 stk3:
  match_stacks ge MF_target match_gi gstk stk1 stk3 ->
  exists stk2, match_stacks ge MF_target match_gi gstk stk1 stk2
   /\ match_stacks ge MF_target glue_eqlive gstk stk2 stk3.
Proof.
  induction 1.
  - eexists; split; econstructor.
  - destruct IHmatch_stacks as (stk2 & K1 & K2).
    exploit match_stackframes_decompose_eqlive; eauto.
    intros (stf2 & F1 & F2).
    eexists; split; econstructor; eauto.
Qed.

(* TODO remove this when doing simplification on eqlive *)
Lemma match_stacks_eqlive ge gstk stk1 stk2:
  match_stacks ge MF_target match_gi gstk stk1 stk2 ->
  forall stk3, list_forall2 eqlive_stackframes stk2 stk3 ->
  match_stacks ge MF_target match_gi gstk stk1 stk3.
Proof.
  induction 1; intros stk3 EQLIVE; inv EQLIVE; econstructor; eauto.
Qed.

Local Hint Resolve match_stacks_compose_eqlive match_stacks_compose_eqext match_stacks_eqlive: core.

Inductive match_states ge MF glue: list (gluemap * function) -> state -> state -> Prop :=
  | match_states_intro 
      gm f0 f f' gstk stk stk' pc sp rs rs' m
      (STACKS: match_stacks ge MF glue gstk stk stk')
      (TRANSF: MF gm f0 f f')
      (HMATCH: glue (Bcctx ge sp rs m) (gm pc) rs')
      : match_states ge MF glue ((gm,f0)::gstk) (State stk f sp pc rs m) (State stk' f' sp pc rs' m)
  | match_states_call_internal
      gm f0 f f' gstk stk stk' args m
      (STACKS: match_stacks ge MF glue gstk stk stk')
      (TRANSF: MF gm f0 f f')
      : match_states ge MF glue ((gm,f0)::gstk) (Callstate stk (Internal f) args m) (Callstate stk' (Internal f') args m)
  | match_states_call_external
      gstk ef stk stk' args m
      (STACKS: match_stacks ge MF glue gstk stk stk')
      : match_states ge MF glue gstk (Callstate stk (External ef) args m) (Callstate stk' (External ef) args m)
  | match_states_return
      gstk stk stk' v m
      (STACKS: match_stacks ge MF glue gstk stk stk')
      : match_states ge MF glue gstk (Returnstate stk v m) (Returnstate stk' v m)
   .

Definition update_gstk (gm: gluemap) (f0: function) gstk s:=
  match s with
  | State _ _ _ _ _ _ | Callstate _ (Internal _) _ _ => (gm,f0)::gstk
  | Callstate _ (External _) _ _ | Returnstate _ _ _ => gstk
  end.

Lemma update_gstk_eq ge MF glue gstk s1 s2:
  match_states ge MF glue gstk s1 s2
  -> forall gstk' gm f0, update_gstk gm f0 gstk' s1 = update_gstk gm f0 gstk' s2.
Proof.
  destruct 1; simpl; auto.
Qed.


Lemma match_states_compose_eqext ge gstk s1 s2:
  match_states ge MF_both glue_eqext gstk s1 s2 ->
  forall s3, match_states ge MF_target match_gi gstk s2 s3 ->
  match_states ge MF_both match_gi gstk s1 s3.
Proof.
  unfold MF_target, MF_both, glue_eqext.
  destruct 1; intros stf3 MATCH0; inv MATCH0; intuition subst;
  econstructor; eauto.
Admitted.

Local Hint Unfold MF_both MF_target glue_eqext glue_eqlive: core.
Local Hint Resolve match_gi_eqlive: core.

(* TODO useless?
Lemma match_states_decompose_eqext ge gstk s1 s3:
  match_states ge MF_both match_gi gstk s1 s3 ->
  exists s2, match_states ge MF_both glue_eqext gstk s1 s2
   /\ match_states ge MF_target match_gi gstk s2 s3.
Proof.
  destruct 1; try (generalize TRANSF; destruct 1; intros; subst);
  try (exploit match_stackframes_compose_dec; eauto; intros (stf2 & F1 & F2));
  try (exploit match_stacks_compose_dec; eauto; intros (stk2 & K1 & K2));
  eexists; split; econstructor; eauto.
Qed.
*)

Lemma match_states_compose_eqlive ge gstk s1 s2:
  match_states ge MF_target match_gi gstk s1 s2 ->
  forall s3, match_states ge MF_target glue_eqlive gstk s2 s3 ->
  match_states ge MF_target match_gi gstk s1 s3.
Proof.
  unfold MF_target, glue_eqlive.
  destruct 1; intros stf3 MATCH0; inv MATCH0; intuition subst;
  econstructor; eauto.
Qed.

(* TODO remove this when doing simplification on eqlive *)
Lemma match_states_eqlive ge gstk s1 s2 s3:
  match_states ge MF_target match_gi gstk s1 s2 ->
  eqlive_states s2 s3 ->
  match_states ge MF_target match_gi gstk s1 s3.
Proof.
  intros MS EQUIV. destruct MS; inv EQUIV;
  econstructor; eauto.
  inv TRANSF; subst. inversion H0.
  erewrite frame_tree_ok in EQUIV0; eauto.
Qed.

Lemma final_step_restack ge stk1 f1 sp rs m fin t s1 gm f2 gstk stk2 
  (FSTEP: final_step ge stk1 f1 sp rs m fin t s1)
  (MF: match_function gm f1 f2)
  (STACKS: match_stacks ge MF_both glue_eqext gstk stk1 stk2)
  :exists s2,
        final_step ge stk2 f2 sp rs m fin t s2
     /\ match_states ge MF_both glue_eqext (update_gstk gm f1 gstk s1) s1 s2.
Proof.
  destruct FSTEP; simpl; eexists; split; try (econstructor; eauto; fail).
Admitted.


Lemma iblock_step_restack ge stk1 f1 sp rs0 m0 ibf t s1 gm f2 gstk stk2 
  (ISTEP: iblock_step ge stk1 f1 sp rs0 m0 ibf t s1)
  (MF: match_function gm f1 f2)
  (STACKS: match_stacks ge MF_both glue_eqext gstk stk1 stk2)
  :exists s2,
     iblock_step ge stk2 f2 sp rs0 m0 ibf t s2
     /\ match_states ge MF_both glue_eqext (update_gstk gm f1 gstk s1) s1 s2.
Proof.
  destruct ISTEP as (rs' & m' & fin' & IISETP & FSTEP).
  exploit final_step_restack; eauto.
  intros (s2 & FSTEP2 & MST2).
  eexists; split; eauto. try (econstructor; eauto).
Qed.

Local Open Scope error_monad_scope.

Fixpoint check_symbolic_simu_rec (f1 f2: BTL.function) (lpc: list node) (gm: gluemap): res unit :=
  match lpc with
  | nil => OK tt
  | pc :: lpc' =>
      match (fn_code f1)!pc, (fn_code f2)!pc with
      | Some ibf1, Some ibf2 =>
          do _ <- simu_check gm ibf1 ibf2 pc;
          check_symbolic_simu_rec f1 f2 lpc' gm
      | _, _ => Error (msg "check_symbolic_simu_rec: code tree mismatch")
      end
  end.

Definition check_symbolic_simu (f1 f2: BTL.function) (gm: gluemap): res unit :=
  check_symbolic_simu_rec f1 f2 (List.map (fun elt => fst elt) (PTree.elements (fn_code f1))) gm.

Definition transf_function (f: BTL.function) :=
  let (tc, gm) := oracletosplit f in
  let tf := BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f) (fun pc r => (build_frame (gm pc)) r) in
  do _ <- check_symbolic_simu f tf gm;
  OK tf.

Lemma check_symbolic_simu_rec_correct lpc: forall f1 f2 x gm,
  check_symbolic_simu_rec f1 f2 lpc gm = OK x ->
  forall pc ib1, (fn_code f1)!pc = Some ib1 /\ In pc lpc ->
       exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec_gi gm (entry ib1) (entry ib2) pc.
Proof.
Admitted. (*
  induction lpc; simpl; intros f1 f2 x gi X pc ib1 (PC & HIN); try contradiction.
  destruct HIN; subst.
  - rewrite PC in X; destruct ((fn_code f2)!pc); monadInv X.
    exists i; split; auto. destruct x0. eapply simu_check_correct; eauto.
  - destruct ((fn_code f1)!a), ((fn_code f2)!a); monadInv X.
    eapply IHlpc; eauto.
Qed.
           *)

Lemma check_symbolic_simu_correct x f1 f2 gm:
  check_symbolic_simu f1 f2 gm = OK x ->
  forall pc ib1, (fn_code f1)!pc = Some ib1 ->
       exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec_gi gm (entry ib1) (entry ib2) pc.
Proof.
  unfold check_symbolic_simu; intros X pc ib1 PC.
  eapply check_symbolic_simu_rec_correct; intuition eauto.
  apply PTree.elements_correct in PC. eapply (in_map fst) in PC; auto.
Qed.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef (fun f => transf_function f) f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
