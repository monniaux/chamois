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
  trivial_glueinv_entrypoint: exists gi, gm!(fn_entrypoint f1) = Some gi /\ only_liveness gi;
  match_sexec_ok: forall pc ib1, (fn_code f1)!pc = Some ib1 ->
                    exists ib2, (fn_code f2)!pc = Some ib2 /\ match_sexec gm (entry ib1) (entry ib2) pc;
}.

Inductive match_fundef: fundef -> fundef -> Prop :=
  | match_Internal gm f f': match_function gm f f' -> match_fundef (Internal f) (Internal f')
  | match_External ef: match_fundef (External ef) (External ef).

Definition glueinv_or_def gm pc :=
  match gm!pc with
  | Some gi => Some gi
  | None => Some gi_empty
  end.

Inductive match_stackframes (ge: genv) : stackframe -> stackframe -> Prop :=
  | match_stackframe_intro 
      sp res f pc rs1 rs2 f' gm gi
      (GLUEINV: glueinv_or_def gm pc = Some gi)
      (MATCHGI: forall v m, match_gi (Bcctx ge sp (rs1#res <- v) m) gi (rs2#res <- v))
      (TRANSF: match_function gm f f')
      : match_stackframes ge (BTL.Stackframe res f sp pc rs1) (BTL.Stackframe res f' sp pc rs2).

Inductive match_states (ge: genv): state -> state -> Prop :=
  | match_states_intro 
      st f pc sp rs1 rs2 m1 m2 st' f' gm gi
      (* TODO: I think we need to replace the below hypothesis by something more flexible;
         such as a function like
         (fun gm pc =>
            match gm!pc with
            | Some gi => Some gi
            | None => Some gi_empty
            end)
         cf. match_sstates_correct proof for reference... *)

      (GLUEINV: glueinv_or_def gm pc = Some gi)
      (MATCHGI: match_gi (Bcctx ge sp rs1 m1) gi rs2)
      (STACKS: list_forall2 (match_stackframes ge) st st')
      (TRANSF: match_function gm f f')
      (MEMS: Mem.extends m1 m2)
      : match_states ge (State st f sp pc rs1 m1) (State st' f' sp pc rs2 m2)
  | match_states_call
      st st' f f' args m1 m2
      (STACKS: list_forall2 (match_stackframes ge) st st')
      (TRANSF: match_fundef f f')
      (MEMS: Mem.extends m1 m2)
      : match_states ge (Callstate st f args m1) (Callstate st' f' args m2)
  | match_states_return
      st st' v m1 m2
      (STACKS: list_forall2 (match_stackframes ge) st st')
      (MEMS: Mem.extends m1 m2)
      : match_states ge (Returnstate st v m1) (Returnstate st' v m2)
   .

(* TODO: SUITE A REVOIR
Lemma match_stack_equiv stk1 stk2:
  list_forall2 match_stackframes stk1 stk2 -> 
  forall stk3, list_forall2 equiv_stackframe stk2 stk3 -> 
  list_forall2 match_stackframes stk1 stk3.
Proof.
  induction 1; intros stk3 EQ; inv EQ; constructor; eauto.
  inv H3; inv H; econstructor; eauto.
  unfold match_gi in *.
Admitted.
(*
  intros; rewrite <- EQUIV; auto.
Qed.
*)

Lemma match_states_equiv s1 s2 s3: match_states s1 s2 -> equiv_state s2 s3 -> match_states s1 s3.
Proof.
  Local Hint Resolve match_stack_equiv: core.
  destruct 1; intros EQ; inv EQ; econstructor; eauto.
  unfold match_gi in *.
  intros; rewrite <- EQUIV; auto.
Qed.
*)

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
  let tf := BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f) in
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
