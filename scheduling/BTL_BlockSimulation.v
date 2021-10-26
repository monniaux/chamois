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
                    exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec gm (entry ib1) (entry ib2) pc;
}.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_Internal gm f f': match_function gm f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Inductive match_stackframes (P: function -> function -> regset -> Prop) (ge: genv): stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      f f' sp res pc rs1 rs2 gm
      (TRANSF: match_function gm f f')
      (HMATCH: P f f' rs2)
      : match_stackframes P ge (BTL.Stackframe res f sp pc rs1) (BTL.Stackframe res f' sp pc rs2).

Inductive match_states (P: function -> function -> regset -> Prop) (ge: genv): state -> state -> Prop :=
  | match_states_intro 
      f f' st pc sp rs1 rs2 m st' gm
      (TRANSF: match_function gm f f')
      (HMATCH: P f f' rs2)
      (STACKS: list_forall2 (match_stackframes P ge) st st')
      : match_states P ge (State st f sp pc rs1 m) (State st' f' sp pc rs2 m)
  | match_states_call
      st st' f f' args m
      (STACKS: list_forall2 (match_stackframes P ge) st st')
      (TRANSF: match_fundef f f')
      : match_states P ge (Callstate st f args m) (Callstate st' f' args m)
  | match_states_return
      st st' v m
      (STACKS: list_forall2 (match_stackframes P ge) st st')
      : match_states P ge (Returnstate st v m) (Returnstate st' v m)
   .

Definition ms_pred_total (f f': function) (rs2: regset): Prop :=
  forall gi ge sp rs1 m, match_gi (Bcctx ge sp rs1 m) gi rs2.

Definition ms_pred_step1 (f f': function) (rs2: regset): Prop :=
  ms_pred_total f' f' rs2.

Definition ms_pred_step2 (f f': function) (rs2: regset): Prop :=
  exists pc rs1, eqlive_reg (f'.(frame_tree) pc) rs1 rs2.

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
       exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec gm (entry ib1) (entry ib2) pc.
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
       exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec gm (entry ib1) (entry ib2) pc.
Proof.
  unfold check_symbolic_simu; intros X pc ib1 PC.
  eapply check_symbolic_simu_rec_correct; intuition eauto.
  apply PTree.elements_correct in PC. eapply (in_map fst) in PC; auto.
Qed.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef (fun f => transf_function f) f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
