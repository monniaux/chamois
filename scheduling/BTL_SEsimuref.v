(** Refinement of BTL_SEtheory data-structures
    in order to introduce (and prove correct) a lower-level specification of the simulation test.
*)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL BTL OptionMonad BTL_SEtheory.
Import AliveNotation.

Local Open Scope option_monad_scope.

Local Hint Resolve OK_PRE OK_SMEM OK_SREG: core.
Local Hint Constructors sis_ok: core.

(** refinement of (symbolic) internal state and abstract operators over states *)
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
    ris_sreg: PTree.t sval
  }.

Definition ris_sreg_get (ris: ristate) r: option sval :=
   match ris.(ris_sreg)!r with
   | None => ASSERT ris_input_init ris IN Some (fSinput r)
   | Some sv => Some sv
   end.

Coercion ris_sreg_get: ristate >-> Funclass.

Definition ris_sreg_set (ris: ristate) (sreg: PTree.t sval): ristate :=
  {| ris_smem := ris_smem ris;
     ris_input_init := ris_input_init ris;
     ok_rsval := ok_rsval ris;
     ris_sreg := sreg |}.

Definition ris_input_false (ris: ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := false;
     ok_rsval := ris.(ok_rsval);
     ris_sreg := ris_sreg ris |}.

Definition ris_tr_update (ris: ristate) sreg rsvals: ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris_input_init ris;
     ok_rsval := rsvals;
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

(** * refinement of (symbolic) internal states *)

(** NOTE that this refinement relation *cannot* be decomposed into a abstraction function of type 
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

Definition ris_empty := {| ris_smem:= fSinit; ris_input_init:=true; ok_rsval := nil; ris_sreg := PTree.empty _ |}.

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

Lemma eval_osv_match_sreg ctx si1 si2:
  (forall r, si1 r = None -> si2 r = None) ->
  (forall r, eval_osv ctx (si1 r) = eval_osv ctx (si2 r)) ->
  forall rs, match_sreg ctx si1 rs -> match_sreg ctx si2 rs.
Proof.
  unfold match_sreg; intros ALIVE EVAL rs MATCH r sv H.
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

Lemma ris_refines_match_sreg ctx ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  forall rs, match_sreg ctx ris rs <-> match_sreg ctx sis rs.
Proof.
  intros REF OK0 rs. split; eapply eval_osv_match_sreg.
  - intros; erewrite <- ALIVE_EQ; eauto.
  - intros; erewrite REG_EQ; eauto.
  - intros; erewrite ALIVE_EQ; eauto.
  - intros; erewrite REG_EQ; eauto.
Qed.

Lemma ris_refines_ok ctx ris sis:
  ris_refines ctx ris sis ->
  ris_ok ctx ris ->
  sreg_ok ctx ris.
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

(** * Properties of the (abstract) operators involved in symbolic execution *)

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

(** * refinement of (symbolic) final values *)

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

(** * Some preservation properties wrt theory *)
 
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
  map_builtin_arg_opt ris arg = Some ba ->
  map_builtin_arg_opt sis arg = Some ba' ->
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
  bamap_opt (map_builtin_arg_opt ris) args = Some lba ->
  bamap_opt (map_builtin_arg_opt sis) args = Some lba' ->
  bargs_refines ctx lba lba'.
Proof.
  unfold bargs_refines. intros REF OK.
  induction args; simpl; try_simplify_someHyps.
  repeat autodestruct; try_simplify_someHyps.
  intros; erewrite eval_builtin_sval_refpreserv, IHargs; eauto.
Qed.

Local Hint Resolve bargs_refpreserv refines_opt_sv: core.
Local Hint Constructors rfv_refines optrsv_refines rsvident_refines rsvident_refines: core.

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

(** * refinement of (symbolic) states *)

Inductive rstate :=
  | Rfinal (ris: ristate) (rfv: sfval)
  | Rcond (cond: condition) (rargs: list_sval) (rifso rifnot: rstate)
  | Rabort
  .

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
Local Hint Resolve rst_refines_trsis_final_preserved: core.

(** * Simulation properties on internal states *)

Record ris_simu ris1 ris2: Prop := {
  SIMU_FAILS: forall sv, List.In sv ris2.(ok_rsval) -> List.In sv ris1.(ok_rsval);
  SIMU_MEM: ris1.(ris_smem) = ris2.(ris_smem);
  SIMU_INIT: ris2.(ris_input_init) = false; (* simulation is only tested on targets !*)
  SIMU_REG: forall r, alive (ris1 r) -> ris1 r = ris2 r  (* simulation only on live variables *)
}.
Local Hint Resolve SIMU_FAILS SIMU_MEM SIMU_REG: core.
Local Hint Constructors ris_simu: core.
Local Hint Resolve sge_match: core.

(* NB: this lemma should only need to work on iblock_common_context, 
       because now, the simulation is tested only in the target context ! *)
Lemma ris_simu_ok_preserv ris1 ris2 ctx:
  ris_simu ris1 ris2 -> ris_ok ctx ris1 -> ris_ok ctx ris2.
Proof.
  intros SIMU OK; econstructor; eauto.
  erewrite <- SIMU_MEM; eauto.
Qed.

Lemma ris_simu_match_sreg_preserv ris1 ris2 ctx rs:
  ris_simu ris1 ris2 ->
  sreg_ok ctx ris2 ->
  match_sreg ctx ris1 rs -> 
  exists rs', match_sreg ctx ris2 rs' /\ eqlive_reg (build_frame ris1) rs rs'.
Proof.
  intros SIMU OK MATCH.
Admitted.
(* A REVOIR. Generalize eval_map_si in BTL_SEtheory ?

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
Qed. *)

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
  exploit ris_simu_match_sreg_preserv; eauto.
  { erewrite ris_refines_match_sreg; eauto. }
  intros (rs2 & MATCH & EQLIVE).
  exists rs2; unfold sem_sistate; repeat split.
  + eapply OK_EQUIV; eauto.
  + erewrite <- MEM_EQ, <- SIMU_MEM; eauto.
    erewrite MEM_EQ; eauto.
  + erewrite <- ris_refines_match_sreg; eauto.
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

(** * Simulation relation *)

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

(** si_ok preservation under [sexec] *)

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

(** This lemma is used in BTL_SEimpl.v *)
Lemma sexec_rec_okpreserv ctx ib: 
  forall k
  (CONT: forall sis lsis sfv,
    get_soutcome ctx (k sis) =  Some (sout lsis sfv) ->
    sis_ok ctx lsis ->
    sis_ok ctx sis)
  sis lsis sfv
  (SOUT: get_soutcome ctx (sexec_rec ib sis k) = Some (sout lsis sfv))
  (SOK: sis_ok ctx lsis),
  sis_ok ctx sis.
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

(* ################################################################## *)
(* TODO Try a intermediate refinement for invariant application *)

Fixpoint lsv_in_ref (sv: sval) lsv: bool :=
  match lsv with
  | nil => false
  | sv'::lsv =>
      if sveq_dec sv sv' then true
      else lsv_in_ref sv lsv
  end.

Lemma lsv_in_ref_correct lsv: forall sv,
  lsv_in_ref sv lsv = true ->
  In sv lsv.
Proof.
  induction lsv; simpl.
  - congruence.
  - intros sv; autodestruct; subst; auto.
Qed.

Fixpoint list_incl_ref l m :=
  match l with
  | nil => true
  | e::l =>
      if lsv_in_ref e m then list_incl_ref l m
      else false
  end.

Lemma list_incl_ref_correct l: forall m,
  list_incl_ref l m = true ->
  List.incl l m.
Proof.
  induction l; simpl; intros.
  - apply incl_nil_l.
  - generalize H; clear H; autodestruct; intros.
    apply incl_cons; auto.
    apply lsv_in_ref_correct; auto.
Qed.

Definition hrs_get_ir hrs hrs_old ir: option sval :=
  if force_input ir then ris_sreg_get hrs_old (regof ir) else
  ris_sreg_get hrs (regof ir).

Definition hrs_set_ival (hrs hrs_old: ristate) (r: reg) (iv: ival): option ristate :=
  match iv with
  | Ireg ir =>
      SOME sv <- hrs_get_ir hrs hrs_old ir IN
      Some (ris_sreg_set hrs (PTree.set r sv (ris_sreg hrs)))
  | Iop rop args => None (* XXX *)
  end.

Lemma hrs_set_ival_preserv_rinit (hrs hrs': ristate) (r: reg) (iv: ival)
  (RINIT: ris_input_init hrs = true)
  (SIVAL: hrs_set_ival hrs r iv = Some hrs')
  :ris_input_init hrs' = true.
Proof.
Admitted.

Lemma hrs_set_ival_incl (hrs hrs': ristate) (r: reg) (iv: ival)
  (SIVAL: hrs_set_ival hrs r iv = Some hrs')
  :incl (ok_rsval hrs) (ok_rsval hrs').
Proof.
  destruct iv; simpl in SIVAL.
  - generalize SIVAL; clear SIVAL; autodestruct.
    unfold hrs_get_ir; autodestruct; intros FINPUT H0 H1;
    inv H0; inv H1; simpl; apply incl_refl.
  - admit.
Admitted.

Lemma hrs_set_ival_correct ctx (hrs hrs': ristate) sis r iv
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (SIVAL: hrs_set_ival hrs r iv = Some hrs')
  :ris_ok ctx hrs'
  /\ ris_refines ctx hrs' (set_sreg r (iv_subst (ext sis) iv) sis).
  (*eval_osv ctx (hrs' r) = eval_sval ctx (iv_subst (ext sis) iv).*)
Proof.
  destruct iv; simpl in *.
  - generalize SIVAL; clear SIVAL; autodestruct; intros.
    inv SIVAL; split.
    + inv ROK; constructor; auto.
    + inv RR; constructor; auto.
      * split; intros OK_SET;
        [ inv ROK; constructor; auto |].
        rewrite ok_set_sreg; intuition auto.
        unfold ir_subst, ext in H.
        destruct (force_input ir); simpl in H; inv H.
        destruct (sis ir) eqn:SGET; inv H6.
        eapply OK_SREG in SGET; eauto.
      * intros; unfold ris_sreg_set, ris_sreg_get in *; simpl;
        destruct (Pos.eq_dec r r0); subst;
        [ rewrite PTree.gss; split; congruence |].
        rewrite PTree.gso; auto.
      * intros; unfold hrs_get_ir, ris_sreg_set, ris_sreg_get in *; simpl;
        destruct (Pos.eq_dec r r0); subst;
        rewrite PTree.gss || rewrite PTree.gso; auto;
        unfold ir_subst; autodestruct.
        rewrite <- EQ, REG_EQ0; auto.
        unfold eval_osv, ext; autodestruct.
        rewrite <- ALIVE_EQ0; congruence.
  - admit.
Admitted.

Fixpoint exec_seq_ref (hrs hrs_old: ristate) (l: list (reg*ival)): option ristate :=
  match l with
  | nil => Some hrs
  | (r,iv)::l =>
      SOME hrs' <- hrs_set_ival hrs hrs_old r iv IN
      exec_seq_ref hrs' hrs_old l
  end.

Fixpoint build_liveness_ptree (loutputs: list reg) (hrs: ristate): option (PTree.t sval) :=
  match loutputs with
  | nil => Some (PTree.empty sval)
  | r :: tl =>
      SOME sreg <- build_liveness_ptree tl hrs IN
      SOME hsv <- ris_sreg_get hrs r IN
      Some (PTree.set r hsv sreg)
  end.

Definition tr_hrs_single (hrs: ristate) (csi: csasv): option ristate :=
  SOME hrs' <- exec_seq_ref hrs csi.(BTL_GluingInvariants.seq) IN
  SOME sreg <- build_liveness_ptree (Regset.elements csi.(outputs)) hrs' IN
  Some (ris_sreg_set hrs' sreg).

Lemma exec_seq_gss lseq: forall (si: fpasv) r iv,
  ext (exec_seq (lseq ++ (r,iv)::nil) si) r = iv_subst (ext (exec_seq lseq si)) iv.
Proof.
  induction lseq; simpl; intros.
  - unfold ext; rewrite si_gss; auto.
  - autodestruct.
Qed.

(*
Lemma substitution_rule_1 lseq: forall ctx r r0 i (sis: sistate),
eval_sval ctx
  (sv_subst (si_smem (set_sreg r0 (iv_subst (ext sis) i) sis))
     (set_sreg r0 (iv_subst (ext sis) i) sis) (ext (exec_seq' lseq) r)) =
eval_sval ctx
  (sv_subst (si_smem sis) sis
     (ext (si_set r0 (iv_subst (ext (exec_seq' lseq)) i) (exec_seq' lseq)) r)).
Proof.
  induction lseq; simpl; intros.
  - autodestruct; subst.
    + unfold ext; rewrite si_gss.
  - destruct i; simpl.
    + unfold ir_subst. autodestruct.
      * 
Compute (exec_seq' (
  (1%positive,Ireg {| force_input := true; regof:=3%positive |})::
  (1%positive,Ireg {| force_input := true; regof:=3%positive |})::
  nil)).
 *)

Compute (exec_seq_ref ris_empty ((1%positive, Ireg {| force_input:=true; regof:=4%positive |})::
                                 (1%positive, Ireg {| force_input:=true; regof:=1%positive |})::
                                 nil)).

Lemma exec_seq_sv_subst lseq: forall ctx (hrs hrs': ristate) (sis: sistate) r
  (*(REG_EQ: eval_osv ctx (hrs (fst r)) = eval_osv ctx (sis (fst r)))*)
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (* XXX t0 ! r0 = Some sv1
H0 : (build_alive (ext (exec_seq (seq csi) si_empty))
     (Regset.elements (outputs csi))) ! r0 = Some sv2*)
  (*(RRNAMEME: forall r, eval_osv ctx (hrs r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))*)
  (RINIT: ris_input_init hrs = true)
  (EXSEQ_R: exec_seq_ref hrs lseq = Some hrs')
  (INCL: incl (ok_rsval hrs') (ok_rsval hrs)),
  eval_osv ctx (hrs' r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext (exec_seq' lseq) r)).
Proof.
  induction lseq; simpl; intros; inv RR.
  - inv EXSEQ_R.
    unfold eval_osv; intros; autodestruct.
    + autodestruct; eauto.
      rewrite <- ALIVE_EQ0; congruence.
    + unfold ris_sreg_get. rewrite RINIT.
      autodestruct.
  - generalize EXSEQ_R; clear EXSEQ_R; repeat autodestruct.
    intros; subst.
    exploit hrs_set_ival_correct; eauto.
    exploit hrs_set_ival_preserv_rinit; eauto.
    apply hrs_set_ival_incl in EQ as INCL'.
    apply incl_tran with (l:=(ok_rsval hrs')) in INCL'; auto.
    intros RINIT' (ROK' & RR'). inv RR'.
    erewrite IHlseq; eauto.
    destruct (Pos.eq_dec r0 r); subst; simpl.
    { 
      destruct i; simpl; unfold ir_subst.
      { autodestruct.
        - admit.
        - unfold ext. rewrite si_gss.

      { 
      destruct (exec_seq' lseq r) eqn:HEXSEQ.
      { assert (HTODO: hrs' r = Some s). admit.
        autodestruct; simpl in *; intros FINPUT.
        { generalize EQ; clear EQ; autodestruct.
          unfold hrs_get_ir, ris_sreg_set.
          rewrite FINPUT.
          intros H0 H1.
          inv H0. inv H1.

      (* exec_seq_ref preserve 
      rewrite <- REG_EQ0; intuition.
      2: {
    + intros. destruct (Pos.eq_dec p r1); subst.
      * exploit exec_seq_sv_subst_step; eauto.
        { admit. }
        intros. rewrite H.
    intros TODO.

    intros. destruct (Pos.eq_dec r0 r2); subst; unfold ext.
    + rewrite si_gss.
      { destruct i; simpl in *.
        * generalize EQ; clear EQ; autodestruct.
          unfold ris_sreg_set, ris_sreg_get, hrs_get_ir, ir_subst; intros.
          inv EQ0; simpl. rewrite PTree.gss.
          autodestruct. simpl in *.
          - inv EQ; simpl.
      admit.
      (*destruct i; simpl; unfold ir_subst, rop_subst.*)
      (** autodestruct; simpl.*)
(*+ rewrite si_gso; auto.*)*)*)

Lemma build_liveness_ptree_reg_eq loutputs: forall ctx (hrs: ristate) hrs' sis lseq r sv1 sv2
  (GETR: hrs'!r = sv1)
  (REG_EQ_REXEC: eval_osv ctx (hrs r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext (exec_seq' lseq) r)))
  (BA: (build_alive (ext (exec_seq' lseq)) loutputs) ! r = Some sv2)
  (NAMEME: build_liveness_ptree loutputs hrs = Some hrs'),
  eval_osv ctx hrs'!r = eval_sval ctx (sv_subst (si_smem sis) sis sv2).
Proof.
  induction loutputs; simpl; intros.
  - rewrite PTree.gEmpty in BA; congruence.
  - generalize NAMEME; clear NAMEME; repeat autodestruct; intros; inv NAMEME.
    destruct (Pos.eq_dec a r); subst.
    + rewrite PTree.gss in *; inv BA.
      rewrite <- REG_EQ_REXEC, EQ; reflexivity.
    + rewrite PTree.gso in *; auto.
      eapply IHloutputs; eauto.
Qed.

(** Grouping together properties about the consistency of invariants application. *)
Record tr_hrs_coherent ctx (hrs: ristate) (sis: sistate) (si: fpasv) : Prop := {
  ALIVE: forall r : positive, hrs r = None -> si r = None;
  REG: forall r sv1 sv2, hrs r = Some sv1 -> si r = Some sv2 ->
       eval_sval ctx sv1 = eval_sval ctx (sv_subst (si_smem sis) sis sv2);
  TRSOK: tr_sis_ok ctx sis si;
  RR: ris_refines ctx hrs (tr_sis sis si) }.

Theorem tr_hrs_single_correct ctx hrs hrs' sis csi
  (INIT1: ris_input_init hrs = true)
  (SOK1: sis_ok ctx sis)
  (RR1: ris_refines ctx hrs sis)
  (TR: tr_hrs_single hrs csi = Some hrs')
  (INCL: incl (ok_rsval hrs') (ok_rsval hrs))
  :tr_hrs_coherent ctx (ris_input_false hrs') sis csi.
Proof.
  inversion SOK1; inversion RR1; subst.
  apply OK_EQUIV0 in SOK1 as ROK1. unfold ris_input_false, ris_sreg_set.
  econstructor; simpl.
  - admit.
  (*- unfold ris_sreg_get, si_apply; simpl.*)
    (*intros r; autodestruct; intros GETR _.*)
    (*wlp_exploit build_liveness_ptree_alive_eq.*)
  - generalize TR; clear TR; unfold tr_hrs_single; repeat autodestruct.
    unfold ris_sreg_get, si_apply; simpl; intros ? ? ? r0 sv1 sv2; autodestruct; intros.
    inv H; fold (eval_osv ctx (Some sv1)). rewrite <- EQ1.
    inv TR; simpl in *.
    exploit exec_seq_sv_subst; eauto.
    intros ?.
    eapply build_liveness_ptree_reg_eq with (hrs':=t0); eauto.
    (*
    { instantiate (1:=si_empty); simpl.
      unfold eval_osv; intros; autodestruct.
      - autodestruct; eauto.
        rewrite <- ALIVE_EQ0; congruence.
      - unfold ris_sreg_get. rewrite INIT1.
        autodestruct. }
    rewrite exec_seq_equiv.
    intros ?.
    eapply build_liveness_ptree_reg_eq with (hrs':=t0); eauto.
     *)
   Admitted.
