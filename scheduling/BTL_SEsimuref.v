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

(** Notations to make lemmas more readable *)
Notation "'sval_refines' ctx sv1 sv2" := (eval_sval ctx sv1 = eval_sval ctx sv2)
  (only parsing, at level 0, ctx at next level, sv1 at next level, sv2 at next level): hse.

Local Open Scope hse.

Notation "'osval_refines' ctx osv1 osv2" := (eval_osv ctx osv1 = eval_osv ctx osv2)
  (only parsing, at level 0, ctx at next level, osv1 at next level, osv2 at next level): hse.

Notation "'list_sval_refines' ctx lsv1 lsv2" := (eval_list_sval ctx lsv1 = eval_list_sval ctx lsv2)
  (only parsing, at level 0, ctx at next level, lsv1 at next level, lsv2 at next level): hse.

Notation "'smem_refines' ctx sm1 sm2" := (eval_smem ctx sm1 = eval_smem ctx sm2)
  (only parsing, at level 0, ctx at next level, sm1 at next level, sm2 at next level): hse.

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
    si_mode: bool;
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
     si_mode := si_mode ris;
     ok_rsval := ok_rsval ris;
     ris_sreg := sreg |}.

Definition ris_input_false (ris: ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := false;
     si_mode := si_mode ris;
     ok_rsval := ris.(ok_rsval);
     ris_sreg := ris_sreg ris |}.

Definition ris_si_mode_false (ris: ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris_input_init ris;
     si_mode := false;
     ok_rsval := ris.(ok_rsval);
     ris_sreg := ris_sreg ris |}.

Definition ris_si_mode_true (ris: ristate): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris_input_init ris;
     si_mode := true;
     ok_rsval := ris.(ok_rsval);
     ris_sreg := ris_sreg ris |}.

Definition ris_tr_update (ris: ristate) sreg rsvals: ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris_input_init ris;
     si_mode := si_mode ris;
     ok_rsval := rsvals;
     ris_sreg := sreg |}.

Definition rset_smem rm (ris:ristate): ristate :=
  {| ris_smem := rm;
     ris_input_init := ris_input_init ris;
     si_mode := si_mode ris;
     ok_rsval := ok_rsval ris;
     ris_sreg := ris_sreg ris |}.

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

Lemma ris_ok_preserv_sim ctx ris:
  ris_ok ctx (ris_si_mode_true ris) <-> ris_ok ctx ris.
Proof.
  split; intros H; inv H; econstructor; eauto.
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

Definition ris_empty := {| ris_smem := fSinit;
                           ris_input_init := true;
                           si_mode := false;
                           ok_rsval := nil;
                           ris_sreg := PTree.empty _ |}.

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

Lemma ris_refines_preserv_sim ctx ris sis:
  ris_refines ctx (ris_si_mode_true ris) sis <-> ris_refines ctx ris sis.
Proof.
  intuition; econstructor; inv H; unfold ris_si_mode_true in *; simpl in *; auto.
  all: try rewrite <- ris_ok_preserv_sim in *; auto.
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
     si_mode := si_mode ris;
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

(* Intermediate refinement of invariant application *)

Definition ris_ir_get ris ris_old ir: option sval :=
  if force_input ir then ris_sreg_get ris_old (regof ir) else
  ris_sreg_get ris (regof ir).

Lemma ris_ir_get_subst ctx ris ris_old sis (si: fpasv) s ir
  (ROK: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (GETIR: ris_ir_get ris ris_old ir = Some s)
  (REG_SUBST: forall r, eval_osv ctx (ris r) =
    eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  :sval_refines ctx s (sv_subst (si_smem sis) sis (ir_subst (ext si) ir)).
Proof.
  inv RR; generalize GETIR; clear GETIR.
  unfold ris_ir_get, ir_subst.
  repeat autodestruct; intros FINPUT GETIR;
  fold (eval_osv ctx (Some s)); eauto.
  - rewrite <- GETIR, REG_EQ0; auto; simpl.
    autodestruct; rewrite <- ALIVE_EQ0; auto.
    congruence.
  - rewrite <- GETIR; auto.
Qed.

Fixpoint ris_lir_get ris ris_old (lir: list ireg): option list_sval :=
  match lir with
  | nil => Some fSnil
  | ir::lir =>
      SOME lsv <- ris_lir_get ris ris_old lir IN
      SOME sv <- ris_ir_get ris ris_old ir IN
      Some (fScons sv lsv)
  end.

Lemma ris_lir_get_subst args: forall ctx ris ris_old sis (si: fpasv) l
  (ROK: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (GETLIR: ris_lir_get ris ris_old args = Some l)
  (REG_SUBST: forall r, eval_osv ctx (ris r) =
    eval_sval ctx (sv_subst (si_smem sis) sis (ext si r))),
  list_sval_refines ctx l (lsv_subst (si_smem sis) sis (lsvof (ext si) args)).
Proof.
  induction args; simpl; intros.
  - inv GETLIR; simpl; auto.
  - generalize GETLIR; clear GETLIR; do 2 autodestruct.
    intros; inv GETLIR; simpl.
    erewrite ris_ir_get_subst; eauto. autodestruct; intros EVAL.
    erewrite IHargs; eauto.
Qed.

Lemma ris_lir_get_lmap_sv args: forall ctx ris ris_old sis (si: fpasv) l
  (ROK: ris_ok ctx ris)
  (ROK_OLD: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (GETLIR: ris_lir_get ris ris_old args = Some l)
  (REG_SUBST: forall r, eval_osv ctx (ris r) =
    eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) -> eval_sval ctx (sv_subst (si_smem sis) sis sv) <> None),
  lmap_sv (ir_subst_si sis si) args = Some (lsv_subst (si_smem sis) sis (lsvof (ext si) args))
  /\ eval_list_sval ctx (lsv_subst (si_smem sis) sis (lsvof (ext si) args)) <> None.
Proof.
  induction args; simpl; intros.
  - intuition congruence.
  - generalize GETLIR; clear GETLIR; do 2 autodestruct.
    inv RR. apply OK_EQUIV0 in ROK_OLD as SOK; inv SOK.
    intros; inv GETLIR; simpl.
    exploit ris_ir_get_subst; eauto; intros.
    unfold ir_subst_si at 1; unfold ris_ir_get in EQ. autodestruct.
    + autodestruct.
      * intros; exploit (IHargs ctx ris ris_old); eauto; unfold ir_subst.
        intros (LMAP & LSEVAL). rewrite LMAP.
        rewrite EQ2; simpl; rewrite EQ1. split; [ reflexivity |].
        apply OK_SREG in EQ1. repeat autodestruct.
      * rewrite <- ALIVE_EQ0; congruence.
    + intros; exploit (IHargs ctx ris ris_old); eauto; unfold ir_subst.
      intros (LMAP & LSEVAL). rewrite LMAP.
      rewrite EQ1; split; [ reflexivity |]; repeat autodestruct.
      unfold ext; autodestruct; simpl.
      * intros; destruct (is_input_dec s0).
        { inv i; simpl in *; destruct (sis r) eqn:EQSIS;
          [ apply OK_SREG in EQSIS; auto | simpl in *; congruence ]. }
        apply si_wf in EQ2; auto.
        apply OK_SUBST in EQ2; congruence.
      * autodestruct; simpl; try congruence.
        intros; apply OK_SREG in EQ2; auto.
Qed.

Definition root_sapply (rsv: root_op) (lir: list ireg) (sis: sistate) si: option sval :=
  SOME lsv <- lmap_sv (ir_subst_si sis si) lir IN
  let sm := si_smem sis in
  match rsv with
  | Rop op => Some (fSop op lsv)
  | Rload trap chunk addr => Some (fSload sm trap chunk addr lsv)
  end.

Coercion root_sapply: root_op >-> Funclass.

Definition root_rapply (rsv: root_op) (lir: list ireg) (ris ris_old: ristate): option sval :=
  SOME lsv <- ris_lir_get ris ris_old lir IN
  match rsv with
  | Rop op => Some (fSop op lsv)
  | Rload trap chunk addr => Some (fSload ris trap chunk addr lsv)
  end.

(* NB: return [false] if the rsv cannot fail *)
Definition may_trap {A} (rsv: root_op) (args: list A): bool :=
  match rsv with 
  | Rop op => is_trapping_op op ||| negb (Nat.eqb (length args) (args_of_operation op))  (* cf. lemma is_trapping_op_sound *)
  | Rload TRAP _ _  => true
  | _ => false
  end.

(* TODO move this *)
Lemma lazy_orb_negb_false (b1 b2:bool):
  (b1 ||| negb b2) = false <-> (b1 = false /\ b2 = true).
Proof.
  unfold negb. repeat autodestruct; simpl; intuition (try congruence).
Qed.

Lemma eval_list_sval_length ctx sis si (lir:list ireg):
  forall l,
  lmap_sv (ir_subst_si sis si) lir = Some l ->
  forall l', eval_list_sval ctx l = Some l' ->
  Datatypes.length lir = Datatypes.length l'.
Proof.
  induction lir; simplify_option.
  simpl. intros. inv H0. reflexivity.
Qed.

Lemma may_trap_correct ctx (rsv: root_op) (lir: list ireg) (sis: sistate) si:
  forall lsv sv,
  may_trap rsv lir = false -> 
  lmap_sv (ir_subst_si sis si) lir = Some lsv ->
  eval_list_sval ctx lsv <> None ->
  eval_smem ctx (si_smem sis) <> None ->
  rsv lir sis si = Some sv ->
  eval_sval ctx sv <> None.
Proof.
  destruct rsv; unfold root_rapply; simpl; try congruence; intros lsv sv.
  - rewrite lazy_orb_negb_false. intros (TRAP1 & LEN) LMAP OK1 OK2.
    unfold root_sapply; rewrite LMAP.
    intros H; inv H.
    simpl; autodestruct; intros.
    eapply is_trapping_op_sound; eauto.
    erewrite <- eval_list_sval_length; eauto.
    apply Nat.eqb_eq in LEN.
    eassumption.
  - intros X LMAP OK1 OK2.
    unfold root_sapply.
    rewrite LMAP. intros H; inv H; simpl.
    repeat autodestruct; try congruence.
Qed.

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

Definition ris_rsv_set r (args: list ireg) (rsv: root_op)
  (ris ris_old: ristate) : option ristate :=
  SOME sv <- root_rapply rsv args ris ris_old IN
  SOME ok_lsv <- if may_trap rsv args then (
      if (negb ris.(si_mode)) ||| (lsv_in_ref sv (ok_rsval ris)) then
        Some (sv::(ok_rsval ris)) else None
    ) else (
      Some (ok_rsval ris))
  IN
  Some {| ris_smem := ris.(ris_smem);
          ris_input_init := ris.(ris_input_init);
          si_mode := ris.(si_mode);
          ok_rsval := ok_lsv;
          ris_sreg:= PTree.set r sv ris.(ris_sreg) |}.

Definition ris_ival_set (ris ris_old: ristate) (r: reg) (iv: ival): option ristate :=
  match iv with
  | Ireg ir =>
      SOME sv <- ris_ir_get ris ris_old ir IN
      Some (ris_sreg_set ris (PTree.set r sv (ris_sreg ris)))
  | Iop rop args => ris_rsv_set r args rop ris ris_old
  end.

Lemma ris_ival_set_preserv_rinit (ris ris_old ris': ristate) (r: reg) (iv: ival)
  (RINIT: ris_input_init ris = true)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :ris_input_init ris' = true.
Proof.
  destruct iv; simpl in SIVAL;
  unfold ris_rsv_set in SIVAL;
  generalize SIVAL; clear SIVAL; repeat autodestruct;
  intros; inv SIVAL; simpl; auto.
Qed.

Lemma ris_ival_set_preserv_sim (ris ris_old ris': ristate) (r: reg) (iv: ival)
  (SIM: si_mode ris = true)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :si_mode ris' = true.
Proof.
  destruct iv; simpl in SIVAL;
  unfold ris_rsv_set in SIVAL;
  generalize SIVAL; clear SIVAL; repeat autodestruct;
  intros; inv SIVAL; simpl; auto.
Qed.

(* TODO useless? *)
Lemma ris_ival_set_incl (ris ris_old ris': ristate) (r: reg) (iv: ival)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :incl (ok_rsval ris) (ok_rsval ris').
Proof.
  destruct iv; simpl in SIVAL;
  unfold ris_rsv_set, ris_sreg_set in SIVAL;
  generalize SIVAL; clear SIVAL; repeat autodestruct;
  intros; inv SIVAL; simpl; try apply incl_refl.
  all: apply incl_tl; apply incl_refl.
Qed.

Lemma ris_ival_set_incl_rev ris ris_old ris' r iv
  (SIM: si_mode ris = true)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :incl (ok_rsval ris') (ok_rsval ris).
Proof.
  destruct iv; simpl in SIVAL;
  unfold ris_rsv_set, ris_sreg_set in SIVAL;
  generalize SIVAL; clear SIVAL; repeat autodestruct;
  intros; inv SIVAL; simpl; try apply incl_refl.
  - rewrite SIM in EQ; discriminate.
  - apply lsv_in_ref_correct in EQ.
    apply incl_cons; auto. apply incl_refl.
Qed.

Lemma ris_ival_set_preserv_smem (ris ris_old ris': ristate) (r: reg) (iv: ival)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :(ris_smem ris_old) = (ris_smem ris').
Proof.
  destruct iv; simpl in SIVAL;
  unfold ris_rsv_set in SIVAL;
  generalize SIVAL; clear SIVAL; repeat autodestruct;
  intros; inv SIVAL; simpl; auto.
Qed.

Lemma ris_ival_set_preserv_rok ctx (ris ris_old ris': ristate) r iv
  (ROK: ris_ok ctx ris)
  (SIM: si_mode ris = true)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  :ris_ok ctx ris'.
Proof.
  destruct iv; simpl in *.
  - generalize SIVAL; clear SIVAL; autodestruct; intros.
    inv SIVAL; inv ROK; constructor; auto.
  - generalize SIVAL; clear SIVAL; unfold ris_rsv_set;
    repeat autodestruct; intros; inv SIVAL; inv ROK; constructor; auto.
    + rewrite SIM in EQ; discriminate.
    + simpl; intros sv [CUR|HIN]; auto; subst.
      apply lsv_in_ref_correct in EQ; auto.
Qed.

Ltac destruct_sreg_si_set r r0 :=
  unfold ris_sreg_set, ris_sreg_get, ext in *; simpl;
  destruct (Pos.eq_dec r r0); subst;
  rewrite PTree.gss || rewrite PTree.gso; auto;
  rewrite si_gss || rewrite si_gso; auto.

Lemma ris_ival_set_sv_subst ctx ris ris_old ris' sis (si: fpasv) r r0 iv
  (ROK: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (SIVAL: ris_ival_set ris ris_old r0 iv = Some ris')
  (REG_SUBST: forall r, eval_osv ctx (ris r) =
    eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  :eval_osv ctx (ris' r) = eval_sval ctx (sv_subst (si_smem sis) sis
    (ext (si_set r0 (iv_subst (ext si) iv) si) r)).
Proof.
  inv RR; destruct iv; subst; simpl;
  generalize SIVAL; clear SIVAL; simpl.
  - autodestruct; intros; inv SIVAL.
    destruct_sreg_si_set r r0.
    eapply ris_ir_get_subst; eauto.
  - unfold ris_rsv_set, root_rapply; repeat autodestruct;
    intros; inv SIVAL; destruct_sreg_si_set r r0;
    simpl; erewrite ris_lir_get_subst; eauto; try reflexivity;
    rewrite MEM_EQ, MEM_EQ0; auto.
Qed.

Lemma ris_ival_set_tr_sis_ok ctx ris ris_old ris' sis (si: fpasv) r iv
  (SOK: sis_ok ctx sis)
  (ROK_OUT: ris_ok ctx ris')
  (ROK_OLD: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (SIM: si_mode ris = true)
  (SIVAL: ris_ival_set ris ris_old r iv = Some ris')
  (REG_SUBST: forall r, eval_osv ctx (ris r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) -> eval_sval ctx (sv_subst (si_smem sis) sis sv) <> None)
  :forall sv : sval,
  In sv (fpa_ok (si_set r (iv_subst (ext si) iv) si)) ->
  eval_sval ctx (sv_subst (si_smem sis) sis sv) <> None.
Proof.
  inv SOK; destruct iv; subst; simpl;
  generalize SIVAL; clear SIVAL; simpl.
   -intros; destruct H as [CUR|HIN]; auto.
    generalize CUR; clear CUR; unfold ir_subst.
    autodestruct; intros FINPUT H; inv H; simpl.
    + autodestruct; simpl; try congruence; apply OK_SREG.
    + destruct ((fpa_reg si)!(regof ir)) eqn:HSI;
      unfold ext, si_apply; rewrite HSI.
      1: destruct (s); try (apply fpa_wf in HSI; auto; intros CONTRA; inv CONTRA; fail).
      all: simpl; autodestruct; simpl; try congruence; apply OK_SREG.
  - inv ROK_OUT; unfold ris_rsv_set, root_rapply; do 2 autodestruct;
    intros; destruct H as [CUR|HIN]; auto; generalize SIVAL; clear SIVAL;
    repeat autodestruct.
    1,4: rewrite SIM; discriminate.
    2,4:
      intros; inv SIVAL;
      eapply ris_lir_get_lmap_sv in EQ0 as LMAP; eauto;
      eapply may_trap_correct; intuition eauto;
      simpl; unfold root_sapply; rewrite H; reflexivity.
      all: intros; inv SIVAL; simpl; inv RR.
      * erewrite <- ris_lir_get_subst; eauto; intros.
        specialize (OK_RREG0 (fSop op l)); simpl in OK_RREG0;
        apply OK_RREG0; auto.
      * erewrite <- ris_lir_get_subst, <- MEM_EQ0, <- MEM_EQ; eauto; intros;
        specialize (OK_RREG0 (fSload ris trap chunk addr l)); simpl in OK_RREG0;
        apply OK_RREG0; auto.
Qed.

Fixpoint exec_seq_ref (ris ris_old: ristate) (l: list (reg*ival)): option ristate :=
  match l with
  | nil => Some ris
  | (r,iv)::l =>
      SOME ris' <- ris_ival_set ris ris_old r iv IN
      exec_seq_ref ris' ris_old l
  end.

Lemma exec_seq_ref_tr_sis_ok lseq: forall ctx (ris ris_old ris': ristate) (sis: sistate) (si: fpasv)
  (SOK: sis_ok ctx sis)
  (ROK: ris_ok ctx ris)
  (ROK_OLD: ris_ok ctx ris_old)
  (RR: ris_refines ctx ris_old sis)
  (SIM: si_mode ris = true)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (REG_SUBST: forall r, eval_osv ctx (ris r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) -> eval_sval ctx (sv_subst (si_smem sis) sis sv) <> None)
  (EXSEQ: exec_seq_ref ris ris_old lseq = Some ris'),
  tr_sis_ok ctx sis (exec_seq lseq si).
Proof.
  induction lseq; simpl; intros.
  - intros sv _ HIN; apply OK_SUBST; auto.
  - generalize EXSEQ; clear EXSEQ; repeat autodestruct.
    intros; subst.
    apply (ris_ival_set_preserv_rok ctx ris ris_old r0) in EQ as ROK_OUT; auto.
    apply (ris_ival_set_preserv_sim ris ris_old r0) in EQ as SIM_OUT; auto.
    apply (ris_ival_set_preserv_smem ris ris_old r0) in EQ as MEM_EQ_OUT; auto.
    eapply (IHlseq ctx r0 ris_old ris'); eauto; intros.
    + eapply ris_ival_set_sv_subst in EQ; eauto.
    + eapply (ris_ival_set_tr_sis_ok ctx ris ris_old r0); eauto.
Qed.

Lemma exec_seq_preserv_sim_smem lseq: forall (ris ris_old ris': ristate)
  (SIM: si_mode ris = true)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (EXSEQ: exec_seq_ref ris ris_old lseq = Some ris'),
  si_mode ris' = true /\ (ris_smem ris) = (ris_smem ris').
Proof.
  induction lseq; simpl.
  - intros; inv EXSEQ; auto.
  - intros until ris';  repeat autodestruct; intros; subst.
    apply ris_ival_set_preserv_smem in EQ as MEM_EQ_OUT; auto.
    apply ris_ival_set_preserv_sim in EQ as SIM_OUT; auto.
    rewrite MEM_EQ0, MEM_EQ_OUT.
    apply (IHlseq r0 ris_old ris'); auto.
Qed.

Lemma exec_seq_ref_incl_rev lseq: forall (ris ris_old ris': ristate)
  (SIM: si_mode ris = true)
  (EXSEQ: exec_seq_ref ris ris_old lseq = Some ris'),
  incl (ok_rsval ris') (ok_rsval ris).
Proof.
  induction lseq; simpl.
  - intros; inv EXSEQ. apply incl_refl.
  - intros until ris';  repeat autodestruct; intros; subst.
    apply ris_ival_set_incl_rev in EQ as INCL; auto.
    eapply incl_tran with (l:=(ok_rsval ris')); eauto.
    apply ris_ival_set_preserv_sim in EQ as SIM_OUT; auto.
    apply (IHlseq r0 ris_old ris'); auto.
Qed.

Lemma exec_seq_ref_sv_subst lseq: forall ctx (ris ris_old ris': ristate) (sis: sistate) (si: fpasv) r
  (ROK_OLD: ris_ok ctx ris_old)
  (RR_OLD: ris_refines ctx ris_old sis)
  (MEM_EQ: (ris_smem ris) = (ris_smem ris_old))
  (REG_SUBST: forall r, eval_osv ctx (ris r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext si r)))
  (RINIT: ris_input_init ris = true)
  (SIM: si_mode ris = true)
  (EXSEQ: exec_seq_ref ris ris_old lseq = Some ris'),
  eval_osv ctx (ris' r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext (exec_seq lseq si) r)).
Proof.
  induction lseq; simpl; intros; inv RR_OLD.
  - inv EXSEQ; eauto.
  - generalize EXSEQ; clear EXSEQ; repeat autodestruct.
    intros; subst.
    apply (ris_ival_set_preserv_rinit ris ris_old r1) in EQ as RINIT_OUT; auto.
    apply (ris_ival_set_preserv_sim ris ris_old r1) in EQ as SIM_OUT; auto.
    apply (ris_ival_set_preserv_smem ris ris_old r1) in EQ as MEM_EQ_OUT; auto.
    eapply IHlseq with (ris:=r1); eauto.
    clear r; intros r.
    eapply ris_ival_set_sv_subst; eauto.
Qed.

Fixpoint build_alive_ref (loutputs: list reg) (ris: ristate): option (PTree.t sval) :=
  match loutputs with
  | nil => Some (PTree.empty sval)
  | r :: tl =>
      SOME sreg <- build_alive_ref tl ris IN
      SOME hsv <- ris_sreg_get ris r IN
      Some (PTree.set r hsv sreg)
  end.

Lemma build_alive_ref_sv_subst loutputs: forall ctx (ris: ristate) ris' sis lseq r sv1 sv2
  (GETR: ris'!r = sv1)
  (REG_SUBST: eval_osv ctx (ris r) = eval_sval ctx (sv_subst (si_smem sis) sis (ext (exec_seq lseq si_empty) r)))
  (BA: (build_alive (ext (exec_seq lseq si_empty)) loutputs) ! r = Some sv2)
  (BA_REF: build_alive_ref loutputs ris = Some ris'),
  eval_osv ctx ris'!r = eval_sval ctx (sv_subst (si_smem sis) sis sv2).
Proof.
  induction loutputs; simpl; intros.
  - rewrite PTree.gEmpty in BA; congruence.
  - generalize BA_REF; clear BA_REF; repeat autodestruct; intros; inv BA_REF.
    destruct (Pos.eq_dec a r); subst.
    + rewrite PTree.gss in *; inv BA.
      rewrite <- REG_SUBST, EQ; reflexivity.
    + rewrite PTree.gso in *; auto.
      eapply IHloutputs; eauto.
Qed.

Lemma build_alive_ref_alive_eq lseq loutputs: forall (ris: ristate) hsreg r
  (BA_REF: build_alive_ref loutputs ris = Some hsreg),
  hsreg!r = None <-> (build_alive (ext (exec_seq lseq si_empty)) loutputs)!r = None.
Proof.
  induction loutputs; simpl; intros.
  - inv BA_REF; intuition auto.
  - generalize BA_REF; clear BA_REF; repeat autodestruct.
    intros; inv BA_REF.
    destruct (Pos.eq_dec a r); subst; intros.
    + rewrite !PTree.gss. split; congruence.
    + rewrite !PTree.gso; eauto.
Qed.

Lemma build_alive_ref_nofail loutputs sreg_subst: forall ris sreg r sv
  (BA_REF: (build_alive_ref loutputs ris = Some sreg))
  (BA: (sreg ! r = Some sv
       /\ (build_alive sreg_subst loutputs) ! r = None)
    \/ (sreg ! r = None
       /\ (build_alive sreg_subst loutputs) ! r = Some sv)),
  False.
Proof.
  induction loutputs; simpl.
  - intros; intuition; congruence.
  - intros until sv; repeat autodestruct; intros;
    destruct (Pos.eq_dec a r); subst;
    destruct BA as [[HL1 HL2]|[HR1 HR2]];
    try (try_simplify_someHyps; rewrite PTree.gss in *; congruence);
    try (try_simplify_someHyps; rewrite PTree.gso in *; eauto).
Qed.

Definition tr_ris_single (ris: ristate) (csi: csasv): option ristate :=
  SOME ris' <- exec_seq_ref ris ris csi.(BTL_GluingInvariants.seq) IN
  SOME sreg <- build_alive_ref (Regset.elements csi.(outputs)) ris' IN
  Some (ris_sreg_set ris' sreg).

(** Grouping together properties about the consistency of invariants application. *)
Record tr_ris_coherent ctx (ris: ristate) (sis: sistate) (si: fpasv) : Prop := {
  ALIVE: forall r : positive, ris r = None -> si r = None;
  REG: forall r sv1 sv2, ris r = Some sv1 -> si r = Some sv2 ->
       eval_sval ctx sv1 = eval_sval ctx (sv_subst (si_smem sis) sis sv2);
  TRSOK: tr_sis_ok ctx sis si;
  RR: ris_refines ctx ris (tr_sis sis si) }.

Lemma substitution_rule_si_empty ctx (ris: ristate) sis r
  (RR: ris_refines ctx ris sis)
  (ROK: ris_ok ctx ris)
  (RINIT: ris_input_init ris = true)
  :eval_osv ctx (ris r) =
  eval_sval ctx (sv_subst (si_smem sis) sis (ext si_empty r)).
Proof.
  inversion RR; simpl;
  unfold eval_osv; intros; autodestruct.
  - autodestruct; eauto.
    rewrite <- ALIVE_EQ0; congruence.
  - unfold ris_sreg_get. rewrite RINIT.
    autodestruct. 
Qed.
Hint Resolve substitution_rule_si_empty: core.

Theorem tr_ris_single_correct ctx ris ris' sis csi
  (RINIT: ris_input_init ris = true)
  (SIM: si_mode ris = true)
  (SOK: sis_ok ctx sis)
  (RR: ris_refines ctx ris sis)
  (TR: tr_ris_single ris csi = Some ris')
  :tr_ris_coherent ctx (ris_input_false ris') sis csi.
Proof.
  inversion SOK; inversion RR; subst.
  apply OK_EQUIV0 in SOK as ROK. unfold ris_input_false, ris_sreg_set.
  generalize TR; clear TR; unfold tr_ris_single; repeat autodestruct.
  intros BA EXSEQ H; inv H.
  assert (TRSOK: tr_sis_ok ctx sis csi) by (eapply (exec_seq_ref_tr_sis_ok (seq csi) ctx ris ris r); eauto).
  constructor; simpl; auto.
  - unfold ris_sreg_get, si_apply; simpl.
    intros r0; autodestruct; intros GETR _.
    erewrite <- build_alive_ref_alive_eq; eauto.
  - unfold ris_sreg_get, si_apply; simpl; intros r0 sv1 sv2; autodestruct; intros.
    inv H; fold (eval_osv ctx (Some sv1)). rewrite <- EQ.
    exploit exec_seq_ref_sv_subst; eauto.
    intros HSUBST_EMPTY.
    eapply build_alive_ref_sv_subst with (ris':=t0); eauto.
  - apply exec_seq_preserv_sim_smem in EXSEQ as PRES; auto.
    destruct PRES as [SIM_OUT MEM_EQ_OUT]. constructor.
    + set (ris' := {| ris_smem := r;
                      ris_input_init := false;
                      si_mode := si_mode r;
                      ok_rsval := ok_rsval r;
                      ris_sreg := t0 |}).
      apply (exec_seq_ref_incl_rev (seq csi) ris ris r) in EXSEQ as INCL; auto.
      assert(OK_TR_HRS: ris_ok ctx ris' <-> ris_ok ctx ris) by
      ( split; intros OK; inv OK; econstructor; eauto; simpl;
        rewrite <- MEM_EQ_OUT; auto).
      rewrite OK_TR_HRS, <- OK_EQUIV; eauto.
      apply ok_tr_sis; auto. 
    + simpl; rewrite <- MEM_EQ_OUT; auto.
    + intros; unfold ris_sreg_get, tr_sis, siof.
      exploit (build_alive_ref_alive_eq (seq csi) (Regset.elements (outputs csi))); eauto; simpl.
      replace (SOME sv <- t0 ! r0 IN Some sv) with (t0 ! r0) by autodestruct.
      intros ALIVE_EQ; rewrite ALIVE_EQ.
      split; autodestruct; intros BA1 BA2.
      exploit build_alive_nofail; eauto;
      contradiction.
    + intros; unfold ris_sreg_get, tr_sis, siof; simpl.
      replace (SOME sv <- t0 ! r0 IN Some sv) with (t0 ! r0) by autodestruct.
      unfold eval_osv. repeat autodestruct; unfold si_apply; simpl.
      2,3: intros; exploit build_alive_ref_nofail; eauto; contradiction.
      exploit (exec_seq_ref_sv_subst (seq csi) ctx ris ris r); eauto.
      intros HSUBST_EMPTY BA_OUT GETR.
      exploit build_alive_ref_sv_subst; eauto.
      unfold eval_osv. rewrite GETR; auto.
Qed.

(*
Definition tr_sreg_union (sreg1 sreg2: PTree.t sval): option (PTree.t sval) :=
  PTree.combine_mostdef most_defined_sv sreg1 sreg2.

(** ** Updating an hashed refined state by applying the invariant
       NOTE that unlike in theory, here we use the same function for
       every final value.
*)

Fixpoint tr_ris_rec (ris: ristate) (lcsi: list csasv) {struct lcsi}: option ristate :=
  match lcsi with
  | nil => SOME ris' <- tr_ris_single ris csi_empty IN Some (ris_input_false ris')
  | csi :: nil => SOME ris' <- tr_ris_single ris csi IN Some (ris_input_false ris')
  | csi :: lcsi' =>
      SOME ris_r <- tr_ris_rec ris lcsi' IN
      SOME ris_l <- tr_ris_single ris csi IN
      SOME sreg <- tr_sreg_union (ris_l.(ris_sreg)) (ris_r.(ris_sreg)) IN
      let ok_rsval_u := ris_l.(ok_rsval) ++ ris_r.(ok_rsval) in
      Some (ris_tr_update ris_r sreg ok_rsval_u)
  end.

Definition tr_ris (ris: ristate) (lcsi: list csasv): option ristate :=
  SOME _ <- if ris_input_init ris then Some tt else None IN
  SOME ris' <- tr_ris_rec ris lcsi IN
  Some ris'.

Lemma combine_tr_sis_ok_preserv siL siR si
  (UNION2SI: union2_si siL siR = Some si): forall ctx sis
  (TRSIS_R : tr_sis_ok ctx sis siR)
  (TRSIS_L : tr_sis_ok ctx sis siL),
  tr_sis_ok ctx sis si.
Proof.
  unfold tr_sis_ok, union2_si in *.
  destruct (union2_si_gen siL siR); simpl in *; subst.
  destruct y as [FPAOK FPAREG].
  induction (fpa_reg siL) using PTree.tree_ind; induction (fpa_reg siR) using PTree.tree_ind; simpl.
  all:
    intros ctx sis A B sv SOK HIN; rewrite FPAOK in HIN;
    apply in_app_or in HIN; destruct HIN; auto.
Qed.

Lemma combine_ris_sis_none (siL siR si: fpasv) (hrsR hrsL: ristate) r
  (RINIT_R: ris_input_init hrsR = false)
  (ALIVE_R : forall r : positive, hrsR r = None -> siR r = None)
  (ALIVE_L : forall r : positive, ris_input_false hrsL r = None -> siL r = None)
  (UNION2SI: union2_si siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  sreg ! r = None ->
  si r = None.
Proof.
  wlp_simplify. exploit PTree.gcombine_imp_mostdef_none_rev; eauto; intros (HNL & HNR).
  specialize ALIVE_R with r; specialize ALIVE_L with r; unfold si_apply in *.
  replace (hrsR r) with ((ris_sreg hrsR)!r) in ALIVE_R by
  (unfold ris_sreg_get; rewrite HNR, RINIT_R; auto).
  replace (ris_input_false hrsL r) with ((ris_sreg hrsL)!r) in ALIVE_L by
  ( unfold ris_sreg_get, ris_input_false; simpl; rewrite HNL; auto).
  apply ALIVE_R in HNR; apply ALIVE_L in HNL.
  unfold union2_si in UNION2SI. destruct (union2_si_gen siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  exploit PTree.gcombine_mostdef; eauto; rewrite HNL, HNR; simpl; auto.
Qed.

Theorem tr_sreg_union_correct ctx risL risR sis (siL siR si: fpasv) sreg
  (SOK: sis_ok ctx sis)
  (RINIT: ris_input_init risR = false)
  (TRCR: tr_ris_coherent ctx risR sis siR)
  (TRCL: tr_ris_coherent ctx (ris_input_false risL) sis siL)
  (COMBINE: union2_si siL siR = Some si)
  (TR: tr_sreg_union (ris_sreg risL) (ris_sreg risR) = Some sreg)
  :tr_ris_coherent ctx (ris_tr_update risR sreg (ok_rsval risL ++ ok_rsval risR)) sis si.
Proof.
  inversion TRCR; inversion TRCL.
  eapply combine_tr_sis_ok_preserv in COMBINE as TRSIS; eauto.
  unfold tr_sreg_union; wlp_simplify; inversion RR0; subst; inversion RR1; subst.
  apply (ok_tr_sis ctx sis siR) in SOK as SOKR; auto.
  apply (ok_tr_sis ctx sis siL) in SOK as SOKL; auto.
  apply OK_EQUIV0 in SOKR as ROKR.
  apply OK_EQUIV1 in SOKL as ROKL.
  constructor; auto.
  - intros; eapply combine_ris_sis_none; eauto.
    generalize H; clear H; unfold ris_tr_update, ris_sreg_get; simpl.
    rewrite RINIT; autodestruct.
  - intros; eapply combine_imp_eval_eq; eauto.
    generalize H; clear H; unfold ris_tr_update, ris_sreg_get; simpl.
    rewrite RINIT; autodestruct.
  - constructor.
    + split; [| rewrite ok_tr_sis; auto ]. intros TRSOK.
      rewrite OK_EQUIV in SOKR; rewrite OK_EQUIV0 in SOKL; inv SOKR; inv SOKL.
      apply ris_ok_tr_update_app; econstructor; simpl; eauto.
    + simpl; intros ROKLR; apply MEM_EQ.
      rewrite <- OK_EQUIV, ok_tr_sis; auto.
    + intros _.
      split; unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT; autodestruct; intros SIR _.
      * exploit combine_ris_sis_none; eauto.
        intros; rewrite H; reflexivity.
      * autodestruct; exploit combine_sis_ris_none; eauto; congruence.  
    + intros ROKLR.
      unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT; intros; repeat autodestruct.
      * unfold eval_osv.
        intros. eapply combine_imp_eval_eq; eauto.
      * intros; exploit combine_sis_ris_none; eauto; congruence.
      * intros; exploit combine_ris_sis_none; eauto; congruence.
Qed.
   Global Opaque tr_sreg_union.*)
