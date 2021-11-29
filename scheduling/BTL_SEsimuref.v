(** Refinement of BTL_SEtheory data-structures
    in order to introduce (and prove correct) a lower-level specification of the simulation test.
*)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL BTL OptionMonad BTL_SEtheory.


Local Open Scope option_monad_scope.

(** * Refinement of data-structures and of the specification of the simulation test *)

Local Hint Resolve OK_PRE OK_SMEM OK_SREG: core.
Local Hint Constructors sis_ok: core.

(* NB: refinement of (symbolic) internal state *)
Record ristate := 
  { 
    (** [ris_smem] represents the current smem symbolic evaluations.
        (we also recover the history of smem in ris_smem)  *)
    ris_smem:> smem;
    (** For the values in registers:
        1) we store a list of sval evaluations
        2) we encode the symbolic regset by a PTree + a boolean indicating the default option sval
        See [ris_sreg_get] below.
     *)
    ris_input_init: bool;
    ok_rsval: list sval;
    ris_sreg:> PTree.t sval
  }.

Definition ris_sreg_get (ris: ristate) r: option sval :=
   match PTree.get r ris with
   | None => ASSERT ris_input_init ris IN Some (fSinput r)
   | Some sv => Some sv
   end.
Coercion ris_sreg_get: ristate >-> Funclass.

Definition ris_sreg_set (ris: ristate) (sreg: PTree.t sval): ristate :=
  {| ris_smem := ris_smem ris;
     ris_input_init := ris_input_init ris;
     ok_rsval := ok_rsval ris;
     ris_sreg := sreg |}.

Definition rset_smem rm (ris:ristate): ristate :=
  {| ris_smem := rm;
     ris_input_init := ris.(ris_input_init);
     ok_rsval := ris.(ok_rsval);
     ris_sreg:= ris.(ris_sreg)
  |}.

Record ris_ok ctx (ris: ristate) : Prop := {
  OK_RMEM: (eval_smem ctx (ris_smem ris)) <> None;
  OK_RREG: forall sv, List.In sv (ok_rsval ris) -> eval_sval ctx sv <> None
}.
Local Hint Resolve OK_RMEM OK_RREG: core.
Local Hint Constructors ris_ok: core.

Lemma ris_ok_preserved ctx ris:
  ris_ok (bcctx1 ctx) ris <-> ris_ok (bcctx2 ctx) ris.
Proof.
  split; intros H; inv H; econstructor; eauto;
  try (rewrite smem_eval_preserved in *; auto);
  try (intros; (rewrite eval_sval_preserved || rewrite <- eval_sval_preserved); auto).
Qed.

Ltac simplify_ctx :=
  try erewrite <- !sis_ok_preserved in *;
  try erewrite <- !ris_ok_preserved in *;
  try erewrite <- !smem_eval_preserved in *;
  try erewrite <- !eval_sval_preserved in *;
  try erewrite <- !eval_scondition_preserved in *;
  try erewrite <- !si_pre_preserved in *.

(**
   NOTE that this refinement relation *cannot* be decomposed into a abstraction function of type 
   ristate -> sistate & an equivalence relation on istate.

   Indeed, any [sis] satisfies [forall ctx r, sis_ok ctx sis -> eval_sval ctx (sis r) <> None].
   whereas this is generally not true for [ris] that [forall ctx r, ris_ok ctx ris -> eval_sval ctx (ris r) <> None], 
   except when, precisely, [ris_refines ris sis].

   An alternative design enabling to define ris_refines as the composition of an equivalence on sistate 
   and a abstraction function would consist in constraining sistate with an additional [wf] field:

   Record sistate := 
    { si_pre: iblock_exec_context -> Prop; 
      si_sreg:> reg -> sval;
      si_smem: smem;
      si_wf: forall ctx, si_pre ctx -> si_smem <> None /\ forall r, si_sreg r <> None 
   }.

  Such a constraint should also appear in [ristate]. This is not clear whether this alternative design 
  would be really simpler.

*)

Import AliveNotation.

Record ris_refines ctx (ris: ristate) (sis: sistate): Prop := {
  OK_EQUIV: sis_ok ctx sis <-> ris_ok ctx ris;
  MEM_EQ: ris_ok ctx ris ->  eval_smem ctx ris.(ris_smem) = eval_smem ctx sis.(si_smem);
  ALIVE_EQ: ris_ok ctx ris -> forall r, ris r = None <-> sis r = None;
  REG_EQ: ris_ok ctx ris -> forall r, eval_osv ctx (ris r) = eval_osv ctx (sis r)
}.
Local Hint Resolve OK_EQUIV MEM_EQ REG_EQ: core.
Local Hint Constructors ris_refines: core.
Local Hint Unfold build_frame: core.
Local Hint Resolve build_frame_intro: core.

Lemma ris_refines_preserved ctx ris sis:
  ris_refines (bcctx1 ctx) ris sis <-> ris_refines (bcctx2 ctx) ris sis.
Proof.
  intuition; econstructor; inv H; simplify_ctx; auto.
  all:
    intros H r; specialize REG_EQ0 with r; apply REG_EQ0 in H;
    unfold eval_osv in *; intros; repeat autodestruct; simplify_ctx; auto.
Qed.

(** * Properties of the (abstract) operators involved in symbolic execution *)

Lemma ok_set_mem ctx sm sis:
  sis_ok ctx (set_smem sm sis)
  <-> (sis_ok ctx sis /\ eval_smem ctx sm <> None).
Proof.
  split; destruct 1; econstructor; simpl in *; eauto.
  intuition eauto.
Qed.

Lemma ok_rset_mem ctx rm (ris: ristate):
  (eval_smem ctx ris.(ris_smem) = None -> eval_smem ctx rm = None) ->
  ris_ok ctx (rset_smem rm ris)
  <-> (ris_ok ctx ris /\ eval_smem ctx rm <> None).
Proof.
   split; destruct 1; econstructor; simpl in *; eauto.
Qed.

Lemma rset_mem_correct ctx rm sm ris sis:
  (eval_smem ctx ris.(ris_smem) = None -> eval_smem ctx rm = None) ->
  ris_refines ctx ris sis ->
  (ris_ok ctx ris -> eval_smem ctx rm = eval_smem ctx sm) ->
  ris_refines ctx (rset_smem rm ris) (set_smem sm sis).
Proof.
  destruct 2; intros.
  econstructor; eauto;
  try (rewrite ok_rset_mem; intuition eauto; fail).
  rewrite ok_set_mem, ok_rset_mem; intuition congruence.
Qed.

Inductive rsvident_refines ctx: (sval + ident) -> (sval + ident) -> Prop :=
  | RefLeft rsv sv
     (REF:eval_sval ctx rsv = eval_sval ctx sv)
     :rsvident_refines ctx (inl rsv) (inl sv)
  | RefRight id1 id2
     (IDSIMU: id1 = id2)
     :rsvident_refines ctx (inr id1) (inr id2)
  .

Lemma rsvident_refines_preserved ctx rvos ros:
  rsvident_refines (bcctx1 ctx) rvos ros <-> rsvident_refines (bcctx2 ctx) rvos ros.
Proof.
  split; intros H; inv H; econstructor; simplify_ctx; eauto.
Qed.

Inductive optrsv_refines ctx: (option sval) -> (option sval) -> Prop :=
  | RefSome rsv sv
     (REF:eval_sval ctx rsv = eval_sval ctx sv)
     :optrsv_refines ctx (Some rsv) (Some sv)
  | RefNone: optrsv_refines ctx None None
  .

Definition bargs_refines ctx (rargs: list (builtin_arg sval)) (args: list (builtin_arg sval)): Prop :=
  eval_list_builtin_sval ctx rargs = eval_list_builtin_sval ctx args.

Inductive rfv_refines ctx: sfval -> sfval -> Prop :=
  | RefGoto pc: rfv_refines ctx (Sgoto pc) (Sgoto pc)
  | RefCall sig rvos ros rargs args r pc
      (SV:rsvident_refines ctx rvos ros)
      (LIST:eval_list_sval ctx rargs = eval_list_sval ctx args)
      :rfv_refines ctx (Scall sig rvos rargs r pc) (Scall sig ros args r pc)
  | RefTailcall sig rvos ros rargs args
      (SV:rsvident_refines ctx rvos ros)
      (LIST:eval_list_sval ctx rargs = eval_list_sval ctx args)
      :rfv_refines ctx (Stailcall sig rvos rargs) (Stailcall sig ros args)
  | RefBuiltin ef lbra lba br pc
      (BARGS: bargs_refines ctx lbra lba)
      :rfv_refines ctx (Sbuiltin ef lbra br pc) (Sbuiltin ef lba br pc)
  | RefJumptable rsv sv lpc
      (VAL: eval_sval ctx rsv = eval_sval ctx sv)
      :rfv_refines ctx (Sjumptable rsv lpc) (Sjumptable sv lpc)
  | RefReturn orsv osv
      (OPT:optrsv_refines ctx orsv osv)
      :rfv_refines ctx (Sreturn orsv) (Sreturn osv)
.

Lemma rfv_refines_preserved ctx sfv1 sfv2:
  rfv_refines (bcctx1 ctx) sfv1 sfv2 <-> rfv_refines (bcctx2 ctx) sfv1 sfv2.
Proof.
  split; intros H; inv H; econstructor; eauto;
  unfold bargs_refines in *;
  try (apply rsvident_refines_preserved; auto);
  try (rewrite !list_sval_eval_preserved in *; auto);
  try (rewrite !eval_list_builtin_sval_preserved in *; auto);
  try (inv OPT; econstructor);
  simplify_ctx; auto.
Qed.

(* refinement of (symbolic) state *)
Inductive rstate :=
  | Rfinal (ris: ristate) (rfv: sfval)
  | Rcond (cond: condition) (rargs: list_sval) (rifso rifnot: rstate)
  | Rabort
  .

Local Hint Constructors rfv_refines optrsv_refines rsvident_refines rsvident_refines: core.

Lemma refines_opt_sv ctx ris sis r sS sR:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  sis r = Some sS -> ris r = Some sR ->
  eval_sval ctx sR = eval_sval ctx sS.
Proof.
  intros. destruct H.
  specialize REG_EQ0 with r. rewrite H1, H2 in REG_EQ0.
  simpl in REG_EQ0. auto.
Qed.

Lemma eval_list_sval_refpreserv ctx args ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall lsv lsv',
  lmap_sv ris args = Some lsv ->
  lmap_sv (si_sreg sis) args = Some lsv' ->
  eval_list_sval ctx lsv =
  eval_list_sval ctx lsv'.
Proof.
  intros REF OK.
  induction args; simpl; try_simplify_someHyps.
  repeat autodestruct; intros.
  try_simplify_someHyps; intros.
  erewrite refines_opt_sv; eauto.
  erewrite IHargs; eauto.
Qed.

Local Hint Resolve eval_list_sval_refpreserv: core.

Lemma eval_builtin_sval_refpreserv ctx arg ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall ba ba',
  builtin_arg_opt_map ris arg = Some ba ->
  builtin_arg_opt_map sis arg = Some ba' ->
  eval_builtin_sval ctx ba = eval_builtin_sval ctx ba'.
Proof.
  induction arg; simpl; repeat autodestruct; try_simplify_someHyps.
  - intros; erewrite refines_opt_sv; eauto.
  - intros; erewrite (IHarg1 _ _ b b1), (IHarg2 _ _ b0 b2); eauto.
  - intros; erewrite (IHarg1 _ _ b b1), (IHarg2 _ _ b0 b2); eauto.
  Unshelve. all: auto.
Qed.

Lemma bargs_refpreserv ctx args ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall lba lba',
  bamap_opt (builtin_arg_opt_map ris) args = Some lba ->
  bamap_opt (builtin_arg_opt_map sis) args = Some lba' ->
  bargs_refines ctx lba lba'.
Proof.
  unfold bargs_refines. intros REF OK.
  induction args; simpl; try_simplify_someHyps.
  repeat autodestruct; try_simplify_someHyps.
  intros; erewrite eval_builtin_sval_refpreserv, IHargs; eauto.
Qed.

Local Hint Resolve bargs_refpreserv refines_opt_sv: core.

Lemma exec_final_refpreserv ctx i ris sis sfv sfv':
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  sexec_final_sfv i ris = Some sfv ->
  sexec_final_sfv i sis = Some sfv' ->
  rfv_refines ctx sfv sfv'.
Proof.
  destruct i; simpl; unfold sum_left_optmap;
  repeat autodestruct; try_simplify_someHyps; eauto.
Qed.

Inductive rst_refines (input_init: bool) ctx: rstate -> sstate -> Prop :=
  | Reffinal ris sis rfv sfv
      (RIS: ris_refines ctx ris sis)
      (RIS_init: ris_input_init ris = input_init)
      (RFV: ris_ok ctx ris -> rfv_refines ctx rfv sfv)
      : rst_refines input_init ctx (Rfinal ris rfv) (Sfinal sis sfv)
  | Refcond rcond cond rargs args rifso rifnot ifso ifnot
      (RCOND: eval_scondition ctx rcond rargs = eval_scondition ctx cond args)
      (REFso: eval_scondition ctx rcond rargs = Some true -> rst_refines input_init ctx rifso ifso)
      (REFnot: eval_scondition ctx rcond rargs = Some false -> rst_refines input_init ctx rifnot ifnot)
      : rst_refines input_init ctx (Rcond rcond rargs rifso rifnot) (Scond cond args ifso ifnot)
  | Refabort
      : rst_refines input_init ctx Rabort Sabort
  .

Lemma rst_refines_trsis_final_preserved ctx csi sis1 sis2 sfv1 sfv2:
  rfv_refines (bcctx1 ctx) sfv1 sfv2 ->
  ris_refines (bcctx2 ctx) sis1 (tr_sis sis2 csi) ->
  ris_input_init sis1 = false ->
  rst_refines false (bcctx2 ctx) (Rfinal sis1 sfv1) (Sfinal (tr_sis sis2 csi) sfv2).
Proof.
  econstructor; eauto.
  intros; apply rfv_refines_preserved; auto.
Qed.
Hint Resolve rst_refines_trsis_final_preserved: core.

Record ris_simu ris1 ris2: Prop := {
  SIMU_FAILS: forall sv, List.In sv ris2.(ok_rsval) -> List.In sv ris1.(ok_rsval);
  SIMU_MEM: ris1.(ris_smem) = ris2.(ris_smem);
  SIMU_INIT: ris2.(ris_input_init) = false; (* simulation is only tested on targets !*)
  SIMU_REG: forall r, alive (ris1 r) -> ris1 r = ris2 r  (* simulation only on live variables *)
}.
Local Hint Resolve SIMU_FAILS SIMU_MEM SIMU_REG: core.
Local Hint Constructors ris_simu: core.
Local Hint Resolve sge_match: core.

Definition rfv_simu (rfv1 rfv2: sfval): Prop := rfv1 = rfv2.

Inductive rst_simu: rstate -> rstate -> Prop :=
  | Rfinal_simu ris1 ris2 rfv1 rfv2
      (RIS: ris_simu ris1 ris2)
      (RFV: rfv_simu rfv1 rfv2)
      : rst_simu (Rfinal ris1 rfv1) (Rfinal ris2 rfv2)
  | Rcond_simu cond rargs rifso1 rifnot1 rifso2 rifnot2
      (IFSO: rst_simu rifso1 rifso2)
      (IFNOT: rst_simu rifnot1 rifnot2)
      : rst_simu (Rcond cond rargs rifso1 rifnot1) (Rcond cond rargs rifso2 rifnot2)
  | Rabort_simu: rst_simu Rabort Rabort
(* TODO: extension à voir dans un second temps !
  | Rcond_skip cond rargs rifso1 rifnot1 rst:
      rst_simu rifso1 rst ->
      rst_simu rifnot1 rst ->
      rst_simu (Rcond cond rargs rifso1 rifnot1) rst
*)
  .

Record routcome := rout {
  _ris: ristate;
  _rfv: sfval;
}.

Fixpoint get_routcome ctx (rst:rstate): option routcome :=
  match rst with
  | Rfinal ris rfv => Some (rout ris rfv)
  | Rcond cond args ifso ifnot =>
     SOME b <- eval_scondition ctx cond args IN
     get_routcome ctx (if b then ifso else ifnot)
  | Rabort => None
  end.

Definition ris_empty := {| ris_smem:= fSinit; ris_input_init:=true; ok_rsval := nil; ris_sreg := PTree.empty _ |}.

Lemma ris_sreg_set_access (ris: ristate) (sreg: PTree.t sval) r smem rsval:
  {| ris_smem := smem;
     ris_input_init := ris_input_init ris;
     ok_rsval := rsval;
     ris_sreg := sreg |} r =
  ris_sreg_set ris sreg r.
Proof.
  unfold ris_sreg_set, ris_sreg_get; simpl.
  reflexivity.
Qed.



(*
Lemma ris_init_correct ctx gi:
  ris_refines ctx (ris_init) (sis_init gi).
Proof.
  unfold ris_init, sis_init; econstructor.
  + split; destruct 1; econstructor; simpl in *; eauto.
    unfold si_ok. intuition.
    * intros. rewrite PTree.fold_spec in H.
      unfold si_ok in *. eapply OK_PRE.
      induction (PTree.elements gi). inv H.
Admitted.
  + destruct 1; simpl in *. reflexivity. unfold ris_sreg_get; simpl.
    intros; rewrite PTree.gempty; eauto.
Qed.
 *)
(* XXX

##################################################################################################################################


 *)

Lemma eval_osv_match_si ctx si1 si2:
  (forall r, si1 r = None -> si2 r = None) ->
  (forall r, eval_osv ctx (si1 r) = eval_osv ctx (si2 r)) ->
  forall rs, match_si ctx si1 rs -> match_si ctx si2 rs.
Proof.
  unfold match_si; intros ALIVE EVAL rs MATCH r sv H.
  generalize (EVAL r); intros EVALr; try_simplify_someHyps.
  intros; rewrite <- EVALr.
  unfold eval_osv; autodestruct; simpl in *; try_simplify_someHyps.
  intros; exploit ALIVE; eauto. congruence.
Qed.

Lemma ris_refines_build_frame ctx ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris -> 
  forall r, (build_frame ris r) <-> (build_frame sis r).
Proof.
  unfold build_frame; intros REF OK r. erewrite ALIVE_EQ; eauto; intuition.
Qed.

(*
Lemma ris_TRIV_alive ris:
  ris_input_init ris = true -> forall r, build_frame ris r.
Proof.
  unfold build_frame, ris_sreg_get; intros INIT r. rewrite INIT.
  autodestruct.
Qed.

 *)
Lemma ris_refines_match_si ctx ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall rs, match_si ctx ris rs <-> match_si ctx sis rs.
Proof.
  intros REF OK0 rs. split; eapply eval_osv_match_si.
  - intros; erewrite <- ALIVE_EQ; eauto.
  - intros; erewrite REG_EQ; eauto.
  - intros; erewrite ALIVE_EQ; eauto.
  - intros; erewrite REG_EQ; eauto.
Qed.

Lemma ris_refines_ok ctx ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  si_ok ris ctx.
Proof.
  intros REF OK0 r sv H1 H2.
  exploit REG_EQ; eauto. 
  erewrite H1; simpl.
  generalize OK0.
  erewrite <- OK_EQUIV; eauto.
  erewrite H2. intros;  destruct (sis r) eqn: SISr; simpl in *; try congruence.
  + exploit OK_SREG; eauto.
  + erewrite <- ALIVE_EQ in SISr; eauto. congruence.
Qed.
Local Hint Resolve ris_refines_ok: core.

(* NB: this lemma should only need to work on iblock_common_context, 
       because now, the simulation is tested only in the target context ! *)
Lemma ris_simu_ok_preserv ris1 ris2 ctx:
  ris_simu ris1 ris2 -> ris_ok ctx ris1 -> ris_ok ctx ris2.
Proof.
  intros SIMU OK; econstructor; eauto.
  erewrite <- SIMU_MEM; eauto.
Qed.

Lemma ris_simu_match_si_preserv ris1 ris2 ctx rs:
  ris_simu ris1 ris2 ->
  si_ok ris2 ctx ->
  match_si ctx ris1 rs -> 
  exists rs', match_si ctx ris2 rs' /\ eqlive_reg (build_frame ris1) rs rs'.
Proof.
  intros SIMU OK MATCH.
  exists (eval_map_si ctx (fun x => x) ris2.(ris_sreg)); split.
  + intros r sv H. generalize H. unfold ris_sreg_get.
    erewrite SIMU_INIT; eauto.
    autodestruct; try_simplify_someHyps.
    intros; erewrite eval_map_si_correct; eauto.
    autodestruct.
    intros; exploit OK; eauto. intuition.
  + unfold build_frame; intros r H.
    exploit SIMU_REG; eauto.
    destruct (ris1 r) eqn: X; try congruence.
    unfold ris_sreg_get.
    erewrite SIMU_INIT; eauto.
    autodestruct; try_simplify_someHyps.
    intros; erewrite eval_map_si_correct; eauto.
    erewrite MATCH; eauto.
Qed.

Lemma ris_simu_correct ris1 ris2 ctx sis1 sis2: 
  ris_simu ris1 ris2 ->
  ris_refines ctx ris1 sis1 ->
  ris_refines ctx ris2 sis2 ->
  sistate_simu ctx sis1 sis2.
Proof.
  intros RIS REF1 REF2 rs m SEM.
  exploit sem_sis_ok; eauto.
  erewrite OK_EQUIV; eauto.
  intros ROK1.
  exploit ris_simu_ok_preserv; eauto.
  intros SOK2.
  destruct SEM as (PRE & SMEM & SREG).
  exploit ris_simu_match_si_preserv; eauto.
  { erewrite ris_refines_match_si; eauto. }
  intros (rs2 & MATCH & EQLIVE).
  exists rs2; unfold sem_sistate; repeat split.
  + eapply OK_EQUIV; eauto.
  + erewrite <- MEM_EQ, <- SIMU_MEM; eauto.
    erewrite MEM_EQ; eauto.
  + erewrite <- ris_refines_match_si; eauto.
  + intros; eapply eqlive_reg_monotonic; eauto.
    intros; erewrite ris_refines_build_frame; eauto.
Qed.

Lemma ris_simu_correct_build_frame ris1 ris2 ctx sis1 sis2: 
  ris_simu ris1 ris2 ->
  ris_refines ctx ris1 sis1 ->
  ris_refines ctx ris2 sis2 ->
  ris_ok ctx ris1 ->
  forall r, build_frame sis1 r -> build_frame sis2 r.
Proof.
  intros RIS REF1 REF2 ROK1.
  exploit ris_simu_ok_preserv; eauto.
  intros ROK2 r.
  erewrite <- ris_refines_build_frame; eauto.
  erewrite <- (ris_refines_build_frame ctx ris2 sis2); eauto.
  destruct (ris1 r) eqn: X; auto.
  erewrite SIMU_REG in X; eauto.
  try_simplify_someHyps.
Qed.



Local Hint Resolve eval_sval_preserved list_sval_eval_preserved smem_eval_preserved eval_list_builtin_sval_preserved: core.

Lemma rvf_simu_correct rfv1 rfv2 ctx sfv1 sfv2: 
  rfv_simu rfv1 rfv2 ->
  rfv_refines ctx rfv1 sfv1 ->
  rfv_refines ctx rfv2 sfv2 ->
  sfv_simu ctx sfv1 sfv2.
Proof.
  unfold rfv_simu; intros X REF1 REF2. subst.
  destruct REF1; inv REF2; simpl; econstructor; eauto.
  - (* call svid *)
    inv SV; inv SV0; econstructor; eauto.
    rewrite <- REF, <- REF0; eauto.
  - (* call args *)
    rewrite <- LIST, <- LIST0; eauto.
  - (* taillcall svid *)
    inv SV; inv SV0; econstructor; eauto.
    rewrite <- REF, <- REF0; eauto.
  - (* tailcall args *)
    rewrite <- LIST, <- LIST0; eauto.
  - (* builtin args *)
    unfold bargs_refines, bargs_simu in *.
    rewrite <- BARGS, <- BARGS0; eauto.
  - (* jumptable arg *)
    rewrite <- VAL, <- VAL0; eauto.
  - (* return *)
    inv OPT; inv OPT0; econstructor; eauto.
    rewrite <- REF, <- REF0; eauto.
Qed.






Lemma rst_simu_lroutcome rst1 rst2:
   rst_simu rst1 rst2 ->
   forall ctx ris1 rfv1,
   get_routcome ctx rst1 = Some (rout ris1 rfv1) ->
   exists ris2 rfv2, get_routcome ctx rst2 = Some (rout ris2 rfv2) /\ ris_simu ris1 ris2 /\ rfv_simu rfv1 rfv2.
Proof.
  induction 1; simpl; intros ctx lris1 lrfv1 ROUT; try_simplify_someHyps.
  autodestruct.
  destruct b; simpl; auto.
Qed.


Lemma rst_refines_outcome_up input_init ctx rst st:
   rst_refines input_init ctx rst st ->
   forall ris rfv,
   get_routcome ctx rst = Some (rout ris rfv) ->
   exists sis sfv, get_soutcome ctx st = Some (sout sis sfv) /\ ris_refines ctx ris sis /\ (ris_ok ctx ris -> rfv_refines ctx rfv sfv).
Proof.
  induction 1; simpl; intros lris lrfv ROUT; try_simplify_someHyps.
  rewrite RCOND.
  autodestruct.
  destruct b; simpl; auto.
Qed.

Lemma rst_refines_outcome_okpreserv input_init ctx rst st:
   rst_refines input_init ctx rst st ->
   forall sis sfv,
   get_soutcome ctx st = Some (sout sis sfv) ->
   exists ris rfv, get_routcome ctx rst = Some (rout ris rfv) /\ ris_refines ctx ris sis /\ (ris_ok ctx ris -> rfv_refines ctx rfv sfv).
Proof.
  induction 1; simpl; intros lris lrfv ROUT; try_simplify_someHyps.
  rewrite RCOND.
  autodestruct.
  destruct b; simpl; auto.
Qed.

Local Hint Resolve ris_simu_correct rvf_simu_correct: core.

(* NB: b1 and b2 are no relevant below, because there is already a similar condition in rst_simu *)
Lemma rst_simu_correct b1 b2 ctx rst1 rst2 st1 st2 
   (SIMU: rst_simu rst1 rst2)
   (REF1: forall sis sfv, get_soutcome ctx st1 = Some (sout sis sfv) -> sis_ok ctx sis -> rst_refines b1 ctx rst1 st1)
   (REF2: forall ris rfv, get_routcome ctx rst2 = Some (rout ris rfv) -> ris_ok ctx ris -> rst_refines b2 ctx rst2 st2)
   :match_sexec_live ctx st1 st2.
Proof.
  unfold match_sexec_live.
  intros sis1 sfv1 (SOUT & OK1).
  exploit REF1; eauto.
  clear REF1; intros REF1.
  exploit rst_refines_outcome_okpreserv; eauto. clear REF1 SOUT.
  intros (ris1 & rfv1 & ROUT1 & REFI1 & REFF1).
  rewrite OK_EQUIV in OK1; eauto. 
  exploit REFF1; eauto. clear REFF1; intros REFF1.
  exploit rst_simu_lroutcome; eauto.
  intros (ris2 & rfv2 & ROUT2 & SIMUI & SIMUF). clear ROUT1.
  exploit ris_simu_ok_preserv; eauto.
  intros OK2.
  exploit REF2; eauto. clear REF2; intros REF2.
  exploit rst_refines_outcome_up; eauto.
  intros (sis2 & sfv2 & SOUT & REFI2 & REFF2).
  exists sis2; exists sfv2; repeat (split; eauto).
  intros; eapply ris_simu_correct_build_frame; eauto.
Qed.

(*

(** * Properties of the (abstract) operators involved in symbolic execution *)

Lemma ok_set_mem ctx sm sis:
  sis_ok ctx (set_smem sm sis)
  <-> (sis_ok ctx sis /\ eval_smem ctx sm <> None).
Proof.
  split; destruct 1; econstructor; simpl in *; eauto.
  intuition eauto.
Qed.

Lemma ok_set_sreg ctx r sv sis:
  sis_ok ctx (set_sreg r sv sis)
  <-> (sis_ok ctx sis /\ eval_sval ctx sv <> None).
Proof.
  unfold set_sreg; split.
  + intros [(SVAL & PRE) SMEM SREG]; simpl in *; split.
    - econstructor; eauto.
      intros r0; generalize (SREG r0); destruct (Pos.eq_dec r r0);
      intuition subst. specialize (SVAL sv0); auto.
    - generalize (SREG r sv); destruct (Pos.eq_dec r r); auto.
  + intros ([PRE SMEM SREG] & SVAL).
    econstructor; simpl; eauto.
    intros r0; destruct (Pos.eq_dec r r0); try congruence.
    intros; specialize (SREG r0 sv0); auto.
Qed.

Lemma sis_ok_op_okpreserv ctx op args dest sis sis':
  sexec_op op args dest sis = Some sis' ->
  sis_ok ctx sis' -> sis_ok ctx sis.
Proof.
  unfold sexec_op. autodestruct.
  intros H1 H2; inv H2.
  rewrite ok_set_sreg. intuition.
Qed.

Lemma sis_ok_load_okpreserv ctx chunk addr args dest sis sis' trap:
  sexec_load trap chunk addr args dest sis = Some sis' ->
  sis_ok ctx sis' ->
  sis_ok ctx sis.
Proof.
  unfold sexec_load. autodestruct. 
  intros H1 H2; inv H2.
  rewrite ok_set_sreg. intuition.
Qed.

Lemma sis_ok_store_okpreserv ctx chunk addr args src sis sis':
  sexec_store chunk addr args src sis = Some sis' ->
  sis_ok ctx sis' ->
  sis_ok ctx sis.
Proof.
  unfold sexec_store. repeat autodestruct. 
  intros H1 H2 H3; inv H1; inv H3.
  rewrite ok_set_mem. intuition.
Qed.

(* These lemmas are very bad for eauto: we put them into a dedicated basis. *)
Local Hint Resolve sis_ok_op_okpreserv sis_ok_load_okpreserv sis_ok_store_okpreserv: sis_ok.

Lemma sexec_rec_okpreserv ctx ib: 
  forall k
  (CONT: forall sis lsis sfv, get_soutcome ctx (k sis) = Some (sout lsis sfv) ->  sis_ok ctx lsis -> sis_ok ctx sis)
  sis lsis sfv
  (SOUT: get_soutcome ctx (sexec_rec ib sis k) = Some (sout lsis sfv))
  (OK: sis_ok ctx lsis)
  ,sis_ok ctx sis.
Proof.
  induction ib; simpl.
  1-5: try_simplify_someHyps; try autodestruct; eauto with sis_ok; try discriminate.
  - simpl. intros; inv SOUT. eauto.
  - intros. eapply IHib1. 2-3: eauto.
    eapply IHib2; eauto.
  - intros k CONT sis lsis sfv.
    repeat (intros; try_simplify_someHyps; autodestruct).
    simpl; congruence.
Qed.

(** * Refinement of the symbolic execution (e.g. refinement of [sexec] into [rexec]).

TODO: Est-ce qu'on garde cette vision purement fonctionnelle de l'implementation ?
=> ça pourrait être pratique quand on va compliquer encore le vérificateur !

Du coup, on introduirait une version avec hash-consing qui serait en correspondance 
pour une relation d'equivalence sur les ristate ?

Attention toutefois, il est possible que certaines parties de l'execution soient pénibles à formuler 
en programmation fonctionnelle pure (exemple: usage de l'égalité de pointeur comme test d'égalité rapide!)


*)




Definition rexec_store chunk addr args src (ris: ristate): option ristate :=
  SOME args <- lmap_sv ris args IN
  SOME src <- ris_sreg_get ris src IN
  Some (rset_smem (fSstore ris.(ris_smem) chunk addr args src) ris).

Lemma rexec_store_correct ctx chunk addr args src ris sis ris' sis':
  ris_refines ctx ris sis ->
  rexec_store chunk addr args src ris = Some ris' ->
  sexec_store chunk addr args src sis = Some sis' ->
  ris_refines ctx ris' sis'.
Proof.
  intros REF. unfold rexec_store, sexec_store.
  repeat autodestruct; try_simplify_someHyps; intros.
  eapply rset_mem_correct; simpl; eauto.
  + intros X; rewrite X. repeat autodestruct; eauto.
  + intros OK.
    fold (eval_osv ctx (Some s)).
    fold (eval_osv ctx (Some s0)).
    rewrite <- EQ, <- EQ1.
    erewrite eval_list_sval_refpreserv, MEM_EQ, REG_EQ; eauto.
Qed.

(* TODO: reintroduire le "root_apply" ? *)

Definition rset_sreg r rsv (ris:ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris.(ris_input_init);
     ok_rsval := rsv::ris.(ok_rsval); (* TODO: A CHANGER ? *)
     ris_sreg:= PTree.set r rsv ris.(ris_sreg) (* TODO: A CHANGER *)
  |}.

Lemma ok_rset_sreg ctx r rsv ris:
  ris_ok ctx (rset_sreg r rsv ris)
  <-> (ris_ok ctx ris /\ eval_sval ctx rsv <> None).
Proof.
   split; destruct 1; econstructor; simpl in *; eauto.
   intuition subst; eauto.
   exploit OK_RREG; eauto.
Qed.

Lemma rset_reg_correct ctx r rsv sv ris sis:
  ris_refines ctx ris sis ->
  (ris_ok ctx ris -> eval_sval ctx rsv = eval_sval ctx sv) ->
  ris_refines ctx (rset_sreg r rsv ris) (set_sreg r sv sis).
Proof.
  destruct 1; intros.
  econstructor; eauto.
  + rewrite ok_set_sreg, ok_rset_sreg; intuition congruence.
  + rewrite ok_rset_sreg; intuition eauto.
  + rewrite ok_rset_sreg. intros; unfold rset_sreg, set_sreg, ris_sreg_get; simpl. intuition eauto.
    all:
      destruct (Pos.eq_dec _ _);
      [ subst; rewrite PTree.gss in *; discriminate
      | rewrite PTree.gso in *; auto;
        rewrite <- H5 in *; unfold ris_sreg_get; assumption ].
  + rewrite ok_rset_sreg. intros; unfold rset_sreg, set_sreg, ris_sreg_get; simpl. intuition eauto.
    destruct (Pos.eq_dec _ _).
    * subst; rewrite PTree.gss in *; eauto.
    * rewrite PTree.gso in *; eauto.
Qed.

Definition rexec_op op args dst (ris:ristate): option ristate :=
  SOME args <- lmap_sv ris args IN
  Some (rset_sreg dst (fSop op args) ris).

Lemma rexec_op_correct ctx op args dst ris sis ris' sis':
  ris_refines ctx ris sis ->
  rexec_op op args dst ris = Some ris' ->
  sexec_op op args dst sis = Some sis' ->
  ris_refines ctx ris' sis'.
Proof.
  intros REF; unfold rexec_op, sexec_op.
  repeat autodestruct; try_simplify_someHyps; intros.
  eapply rset_reg_correct; simpl; eauto.
  intros OK; erewrite eval_list_sval_refpreserv; eauto.
Qed.

Definition rexec_load trap chunk addr args dst (ris:ristate): option ristate :=
  SOME args <- lmap_sv ris args IN
  Some (rset_sreg dst (fSload ris.(ris_smem) trap chunk addr args) ris).

Lemma rexec_load_correct ctx trap chunk addr args dst ris sis ris' sis':
  ris_refines ctx ris sis ->
  rexec_load trap chunk addr args dst ris = Some ris' ->
  sexec_load trap chunk addr args dst sis = Some sis' ->
  ris_refines ctx ris' sis'.
Proof.
  intros REF; unfold rexec_load, sexec_load.
  repeat autodestruct; try_simplify_someHyps; intros.
  eapply rset_reg_correct; simpl; eauto.
  intros OK; erewrite eval_list_sval_refpreserv, MEM_EQ; eauto.
Qed.

Lemma eval_scondition_refpreserv ctx cond args ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall lsv lsv',
  lmap_sv ris args = Some lsv ->
  lamap_sv sis args = Some lsv' ->
  eval_scondition ctx cond lsv = eval_scondition ctx cond lsv'.
Proof.
  intros; unfold eval_scondition.
  erewrite eval_list_sval_refpreserv; eauto.
Qed.


(* transfer *)

Definition rseto_sreg r rsv (ris:ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris.(ris_input_init);
     ok_rsval := ris.(ok_rsval);
     ris_sreg:= PTree.set r rsv ris.(ris_sreg) (* TODO: A CHANGER *)
  |}.

Lemma ok_rseto_sreg ctx r rsv ris:
  ris_ok ctx (rseto_sreg r rsv ris)
  <-> (ris_ok ctx ris).
Proof.
   split; destruct 1; econstructor; simpl in *; eauto.
Qed.

Lemma rseto_reg_correct ctx r rsv sv ris sis:
  ris_refines ctx ris sis ->
  (ris_ok ctx ris -> eval_sval ctx rsv <> None) ->
  (ris_ok ctx ris -> eval_sval ctx rsv = eval_sval ctx sv) ->
  ris_refines ctx (rseto_sreg r rsv ris) (set_sreg r sv sis).
Proof.
  destruct 1; intros.
  econstructor; eauto.
  + rewrite ok_set_sreg, ok_rseto_sreg; intuition congruence.
  + rewrite ok_rseto_sreg; intuition eauto.
  + rewrite ok_rseto_sreg. intros; unfold rseto_sreg, set_sreg, ris_sreg_get; simpl. intuition eauto.
    all:
      destruct (Pos.eq_dec _ _);
      [ subst; rewrite PTree.gss in *; discriminate
      | rewrite PTree.gso in *; auto;
        rewrite <- H5 in *; unfold ris_sreg_get; assumption ].
  + rewrite ok_rseto_sreg. intros; unfold rseto_sreg, set_sreg, ris_sreg_get; simpl. intuition eauto.
    destruct (Pos.eq_dec _ _).
    * subst; rewrite PTree.gss in *; eauto.
    * rewrite PTree.gso in *; eauto.
Qed.

(** RAFFINEMENT EXEC SYMBOLIQUE **)

Notation "'RTBIND' X <- A 'IN' B" := (match A with Some X => B | None => Rabort end)
         (at level 200, X name, A at level 100, B at level 200)
         : option_monad_scope.

Fixpoint rexec_rec ib (ris: ristate) (k: ristate -> rstate): rstate := 
  match ib with
  | BF fin _ =>
      RTBIND sfv <- sexec_final_sfv fin ris IN
      Rfinal ris sfv
  (* basic instructions *)
  | Bnop _ => k ris
  | Bop op args res _ =>
      RTBIND ris' <- rexec_op op args res ris IN
      k ris'
  | Bload trap chunk addr args dst _ =>
      RTBIND ris' <- rexec_load trap chunk addr args dst ris IN
      k ris'
  | Bstore chunk addr args src _ =>
      RTBIND ris' <- rexec_store chunk addr args src ris IN
      k ris'
 (* composed instructions *)
  | Bseq ib1 ib2 =>
      rexec_rec ib1 ris (fun ris2 => rexec_rec ib2 ris2 k)
  | Bcond cond args ifso ifnot _ =>
      let ifso := rexec_rec ifso ris k in
      let ifnot := rexec_rec ifnot ris k in
      RTBIND args <- lmap_sv ris args IN
      Rcond cond args ifso ifnot
  end
  .

Definition rexec ib rinit := rexec_rec ib rinit (fun _ => Rabort).


Local Hint Resolve ris_init_correct exec_final_refpreserv
  rexec_op_correct rexec_load_correct rexec_store_correct: core.

Local Hint Constructors rst_refines: core.

Lemma rexec_rec_correct1 ctx ib: 
  forall rk k input_init
  (CONTh: forall sis lsis sfv, get_soutcome ctx (k sis) = Some (sout lsis sfv) ->  sis_ok ctx lsis -> sis_ok ctx sis)
  (CONT: forall ris sis lsis sfv st, ris_refines ctx ris sis -> k sis = st -> get_soutcome ctx (k sis) = Some (sout lsis sfv) -> sis_ok ctx lsis -> rst_refines input_init ctx (rk ris) (k sis))
  ris sis lsis sfv st
  (REF: ris_refines ctx ris sis)
  (EXEC: sexec_rec ib sis k = st)
  (SOUT: get_soutcome ctx st = Some (sout lsis sfv))
  (OK: sis_ok ctx lsis)
  , rst_refines input_init ctx (rexec_rec ib ris rk) st.
Proof.
  induction ib; simpl; try (intros; subst; eauto; fail).
Admitted.
(*
  - (* seq *)
    intros; subst.
    eapply IHib1. 3-6: eauto.
    + simpl. eapply sexec_rec_okpreserv; eauto.
    + intros; subst. eapply IHib2; eauto.
  - (* cond *)
    intros rk k CONTh CONT ris sis lsis sfv st REF EXEC OUT OK. subst.
    assert (rOK: ris_ok ctx ris). {
      erewrite <- OK_EQUIV. 2: eauto.
      eapply sexec_rec_okpreserv with (ib:=(Bcond cond args ib1 ib2 iinfo)); simpl; eauto.
    }
    generalize OUT; clear OUT; simpl.
    autodestruct.
    intros COND; generalize COND.
    erewrite <- eval_scondition_refpreserv; eauto.
    econstructor; try_simplify_someHyps.
   Qed.*)

Lemma rexec_correct1 ctx ib sis sfv rinit sinit input_init:
  get_soutcome ctx (sexec ib sinit) = Some (sout sis sfv) ->
  (sis_ok ctx sis) ->
  ris_refines ctx rinit sinit ->
  rst_refines input_init ctx (rexec ib rinit) (sexec ib sinit).
Proof.
  unfold sexec; intros; eapply rexec_rec_correct1; eauto; simpl; congruence.
Qed.

(** COPIER-COLLER ... Y a-t-il moyen de l'eviter ? **)
Lemma ris_ok_op_okpreserv ctx op args dest ris ris':
  rexec_op op args dest ris = Some ris' ->
  ris_ok ctx ris' -> ris_ok ctx ris.
Proof.
  unfold rexec_op. autodestruct.
  intros H1 H2; inv H2.
  rewrite ok_rset_sreg. intuition.
Qed.

Lemma ris_ok_load_okpreserv ctx chunk addr args dest ris ris' trap:
  rexec_load trap chunk addr args dest ris = Some ris' ->
  ris_ok ctx ris' ->
  ris_ok ctx ris.
Proof.
  unfold rexec_load. autodestruct. 
  intros H1 H2; inv H2.
  rewrite ok_rset_sreg. intuition.
Qed.

Lemma ris_ok_store_okpreserv ctx chunk addr args src ris ris':
  rexec_store chunk addr args src ris = Some ris' ->
  ris_ok ctx ris' ->
  ris_ok ctx ris.
Proof.
  unfold rexec_store. repeat autodestruct. 
  intros H1 H2 H3; inv H1; inv H3.
  rewrite ok_rset_mem. intuition.
  intros; simpl; rewrite H; repeat autodestruct.
Qed.

(* These lemmas are very bad for eauto: we put them into a dedicated basis. *)
Local Hint Resolve ris_ok_store_okpreserv ris_ok_op_okpreserv ris_ok_load_okpreserv: ris_ok.

Lemma rexec_rec_okpreserv ctx ib: 
  forall k
  (CONT: forall ris lris rfv, get_routcome ctx (k ris) = Some (rout lris rfv) ->  ris_ok ctx lris -> ris_ok ctx ris)
  ris lris rfv
  (ROUT: get_routcome ctx (rexec_rec ib ris k) = Some (rout lris rfv))
  (OK: ris_ok ctx lris)
  ,ris_ok ctx ris.
Proof.
  induction ib; simpl.
  1-5: try_simplify_someHyps; try autodestruct; eauto with ris_ok; try discriminate.
  - simpl. intros; inv ROUT. eauto.
  - intros. eapply IHib1. 2-3: eauto.
    eapply IHib2; eauto.
  - intros k CONT ris lris sfv.
    repeat (intros; try_simplify_someHyps; autodestruct).
    simpl; congruence.
Qed.

Lemma rexec_rec_correct2 ctx ib: 
  forall rk k input_init
  (CONTh: forall ris lris rfv, get_routcome ctx (rk ris) = Some (rout lris rfv) ->  ris_ok ctx lris -> ris_ok ctx ris)
  (CONT: forall ris sis lris rfv st, ris_refines ctx ris sis -> rk ris = st -> get_routcome ctx (rk ris) = Some (rout lris rfv) -> ris_ok ctx lris -> rst_refines input_init ctx (rk ris) (k sis))
  ris sis lris rfv st
  (REF: ris_refines ctx ris sis)
  (EXEC: rexec_rec ib ris rk = st)
  (SOUT: get_routcome ctx st = Some (rout lris rfv))
  (OK: ris_ok ctx lris)
  , rst_refines input_init ctx st (sexec_rec ib sis k).
Proof.
  induction ib; simpl; try (intros; subst; eauto; fail).
Admitted.
(*
  - (* seq *)
    intros; subst.
    eapply IHib1. 3-6: eauto.
    + simpl. eapply rexec_rec_okpreserv; eauto.
    + intros; subst. eapply IHib2; eauto.
  - (* cond *)
    intros rk k CONTh CONT ris sis lsis sfv st REF EXEC OUT OK. subst.
    assert (OK0: ris_ok ctx ris). {
      eapply rexec_rec_okpreserv with (ib:=(Bcond cond args ib1 ib2 iinfo)); simpl; eauto.
    }
    generalize OUT; clear OUT; simpl.
    autodestruct.
    intros COND; generalize COND.
    erewrite eval_scondition_refpreserv; eauto.
    econstructor; try_simplify_someHyps.
   Qed.*)

Lemma rexec_correct2 ctx ib ris rfv rinit sinit input_init:
  get_routcome ctx (rexec ib rinit) = Some (rout ris rfv) ->
  (ris_ok ctx ris) ->
  ris_refines ctx rinit sinit ->
  rst_refines input_init ctx (rexec ib rinit) (sexec ib sinit).
Proof.
  unfold rexec; intros; eapply rexec_rec_correct2; eauto; simpl; congruence.
Qed.

(*
Theorem rexec_simu_correct f1 f2 ib1 ib2 rinit1 pc:
  (*rst_refines ctx rinit sinit ->*)
  rst_simu (rexec ib1 rinit1) (rexec ib2 ris_init) ->
  symbolic_simu f1 f2 ib1 ib2 pc.
Proof.
  intros SIMU ctx si HGI.
  eapply rst_simu_correct; eauto.
  all: admit. Admitted.
(*
  + intros; eapply rexec_correct1; eauto.
    constructor.
  + intros; eapply rexec_correct2; eauto.
   Qed.*)
*)
*)
