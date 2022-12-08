(** * A theory of symbolic simulation (i.e. simulation of symbolic executions) on BTL blocks.
*)

Require Import Coqlib Maps RelationClasses.
Require Import AST Integers Values Events Memory Globalenvs.
Require Import Op Registers.
Require Import RTL BTL OptionMonad.
Require Export BTL_Invariants.
Require Import ValueDomain.
Import HConsing.

(** * Semantics of Symbolic Values *)

(** The semantics of symbolic execution is parametrized
    by the context of the execution of a block *)
Record iblock_common_context := Bcctx {
  cge: BTL.genv;   (** usual environment for identifiers *)
  csp: val;        (** stack pointer *)
  crs0: regset;    (** initial state of registers (at the block entry) *)
  cmbc: mem * block_classification;
  (** initial memory state and block classification (constant on the block). *)
}.

Definition cm0 ctx : mem := fst (cmbc ctx).
Definition ctx_bc ctx : block_classification := snd (cmbc ctx).
Arguments cm0 !_/.
Arguments ctx_bc !_/.


Local Open Scope option_monad_scope.

Import ListNotations.

(** Semantics *)

Fixpoint eval_sval ctx (sv: sval): option val :=
  match sv with
  | Sinput r _ => Some ((crs0 ctx)#r)
  | Sop op l _ =>
     SOME args <- eval_list_sval ctx l IN
     eval_operation (cge ctx) (csp ctx) op args (cm0 ctx)
  | Sfoldr op l sv0 _ =>
     SOME args <- eval_list_sval ctx l IN
     SOME v0 <- eval_sval ctx sv0 IN
     fold_right (fun a ob => SOME b <- ob IN
       eval_operation (cge ctx) (csp ctx) op [a;b] (cm0 ctx)) (Some v0) args
  | Sload sm trap chunk addr lsv _ =>
      SOME args <- eval_list_sval ctx lsv IN
      SOME m <- eval_smem ctx sm IN
      match trap with
      | TRAP =>
          SOME a <- eval_addressing (cge ctx) (csp ctx) addr args IN
          Mem.loadv chunk m a
      | NOTRAP =>
          match eval_addressing (cge ctx) (csp ctx) addr args with
          | None => Some Vundef
          | Some a =>
              match Mem.loadv chunk m a with
              | Some val => Some val
              | _ => Some Vundef
              end
          end
      end
  | SmayUndef cond sv _ =>
      SOME v <- eval_sval ctx sv IN
      Some (if eval_okclauseb ctx cond then v else Vundef)
  end
with eval_list_sval ctx (lsv: list_sval): option (list val) :=
  match lsv with
  | Snil _ => Some nil
  | Scons sv lsv' _ => 
    SOME v <- eval_sval ctx sv IN
    SOME lv <- eval_list_sval ctx lsv' IN
    Some (v::lv)
  end
with eval_smem ctx (sm: smem): option mem :=
  match sm with
  | Sinit _ => Some (cm0 ctx)
  | Sstore sm chunk addr lsv sinfo srce _ =>
     SOME args <- eval_list_sval ctx lsv IN
     SOME a <- eval_addressing (cge ctx) (csp ctx) addr args IN
     ASSERT (if_Some_dec (store_aaddr sinfo) (vmatch_dec (ctx_bc ctx) a)) IN
     SOME m <- eval_smem ctx sm IN
     SOME sv <- eval_sval ctx srce IN
     Mem.storev chunk m a sv
  end
with eval_okclauseb ctx (okc : okclause) : bool :=
  match okc with
  | OKfalse _ => false
  | OKalive sv _ =>
      match eval_sval ctx sv with
      | Some _ => true
      | None   => false
      end
  | OKpromotableOp op prom sargs _ =>
      match eval_list_sval ctx sargs with
      | Some vargs =>
          adp_op_promotable_dec (cge ctx) (csp ctx) (cm0 ctx) op prom vargs
      | None => false
      end
  | OKpromotableCond cond prom sargs _ =>
      match eval_list_sval ctx sargs with
      | Some vargs =>
          adp_cond_promotable_dec (cm0 ctx) cond prom vargs
      | None => false
      end
  | OKaddrMatch addr lsv av _ =>
      if_Some_dec (eval_list_sval ctx lsv) (fun vargs =>
      adp_addr_match_dec (cge ctx) (ctx_bc ctx) (csp ctx) addr vargs av)
  | OKloadRange chk addr lsv _ =>
      ex_Some_dec (eval_list_sval ctx lsv) (fun args =>
      ex_Some_dec (eval_addressing (cge ctx) (csp ctx) addr args) (fun a =>
      alive_dec (Mem.loadv chk (cm0 ctx) a)))
  end.

Lemma eval_list_sval_eq ctx lsv:
  eval_list_sval ctx lsv = map_opt (eval_sval ctx) (list_of_lsv lsv).
Proof.
  induction lsv. reflexivity.
  simpl. rewrite IHlsv. reflexivity.
Qed.

Lemma eval_list_sval_length ctx lsv lv
  (EVAL : eval_list_sval ctx lsv = Some lv):
  lsv_length lsv = Datatypes.length lv.
Proof.
  rewrite lsv_length_eq.
  rewrite eval_list_sval_eq in EVAL.
  apply map_opt_length in EVAL; auto.
Qed.


(** Wrapping the evaluation in the option monad *)
Definition eval_osv ctx (osv: option sval): option val :=
  SOME sv' <- osv IN eval_sval ctx sv'.

(** Notations to make lemmas more readable *)
Module SvalNotations.
Notation "'sval_equiv' ctx sv1 sv2" := (eval_sval ctx sv1 = eval_sval ctx sv2)
  (only parsing, at level 0, ctx at next level, sv1 at next level, sv2 at next level).

Notation "'osval_equiv' ctx osv1 osv2" := (eval_osv ctx osv1 = eval_osv ctx osv2)
  (only parsing, at level 0, ctx at next level, osv1 at next level, osv2 at next level).

Notation "'list_sval_equiv' ctx lsv1 lsv2" := (eval_list_sval ctx lsv1 = eval_list_sval ctx lsv2)
  (only parsing, at level 0, ctx at next level, lsv1 at next level, lsv2 at next level).

Notation "'smem_equiv' ctx sm1 sm2" := (eval_smem ctx sm1 = eval_smem ctx sm2)
  (only parsing, at level 0, ctx at next level, sm1 at next level, sm2 at next level).

Notation "'alive' o" := (o = None -> False) (at level 0).

End SvalNotations.
Import SvalNotations.

Lemma elim_alive [A] [x : option A] (H : alive x):
  exists y, x = Some y.
Proof.
  destruct x. eauto. congruence.
Qed.

Lemma map_opt_alive [A B] (f : A -> option B) l:
  alive (map_opt f l) <-> Forall (fun x => alive (f x)) l.
Proof.
  induction l.
  - simpl. rewrite Forall_nil_iff; split; auto; congruence.
  - simpl. rewrite Forall_cons_iff, <- IHl.
    repeat autodestruct; intuition congruence.
Qed.

(** Evaluation of [okclause] as a predicate *)

Definition eval_okclause ctx (c : okclause) : Prop :=
  match c with
  | OKfalse _ =>
      False
  | OKalive sv _ =>
      alive (eval_sval ctx sv)
  | OKpromotableOp op prom sargs _ =>
      exists args : list val,
        eval_list_sval ctx sargs = Some args /\
        adp_op_promotable (cge ctx) (csp ctx) (cm0 ctx) op prom args
  | OKpromotableCond cond prom sargs _ =>
      exists args : list val,
        eval_list_sval ctx sargs = Some args /\
        adp_cond_promotable (cm0 ctx) cond prom args
  | OKaddrMatch addr lsv av _ =>
      if_Some (eval_list_sval ctx lsv) (fun vargs =>
      adp_addr_match (cge ctx) (ctx_bc ctx) (csp ctx) addr vargs av)
  | OKloadRange chk addr lsv _ =>
      ex_Some (eval_list_sval ctx lsv) (fun args =>
      ex_Some (eval_addressing (cge ctx) (csp ctx) addr args) (fun a =>
      alive (Mem.loadv chk (cm0 ctx) a)))
  end.

Lemma proj_sumbool_true_iff [P] (p : {P}+{~P}):
  proj_sumbool p = true <-> P.
Proof.
  case p; simpl; split; auto; congruence.
Qed.

Lemma eval_okclauseb_iff ctx c:
  eval_okclauseb ctx c = true <-> eval_okclause ctx c.
Proof.
  destruct c; simpl;
    try (split; solve [congruence | tauto]);
    let intro_dc :=
      intro H; decompose [Logic.ex Logic.and] H in
    repeat (autodestruct; first [split; intro_dc; congruence | intro]);
    rewrite proj_sumbool_true_iff; split; intro_dc; do 2 try_simplify_someHyps.
Qed.

Lemma eval_okclauseb_spec ctx c:
  BoolSpec (eval_okclause ctx c) (~eval_okclause ctx c) (eval_okclauseb ctx c).
Proof.
  specialize (eval_okclauseb_iff ctx c) as E.
  destruct eval_okclauseb; constructor.
  - apply E; reflexivity.
  - intro H. apply E in H. congruence.
Qed.

(** Semantics of partial affine forms with [Sfoldr] *)

(** Scaling affine forms *)

Section Scale.

Variable scalev: val -> val.
Variable select_op: operation -> bool.

Hypothesis scalev_distr: forall ctx op v1 scv1 v2,
  select_op op = true ->
  scalev v1 = scv1 ->
  eval_operation (cge ctx) (csp ctx) op [scv1; scalev v2] (cm0 ctx) =
  SOME r <- eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm0 ctx) IN Some (scalev r).

Lemma scalev_distr_list ctx op v0 scv0
  (SCALE_v0: scalev v0 = scv0)
  (OK_op: select_op op = true)
  :forall l scl
  (SCALE_l: fold_right (fun a l0 => scalev a::l0) nil l = scl),
  fold_right (fun a ob => SOME b <- ob IN
    eval_operation (cge ctx) (csp ctx) op [a;b] (cm0 ctx)) (Some scv0) scl = 
  SOME r <- fold_right (fun a ob => SOME b <- ob IN
      eval_operation (cge ctx) (csp ctx) op [a;b] (cm0 ctx)) (Some v0) l IN 
  Some (scalev r).
Proof.
  induction l; simpl.
  - intros; subst; simpl; auto.
  - intros lsc. clear SCALE_v0.
    intros ACC0; inv ACC0; simpl.
    rewrite IHl; clear IHl; auto.
    autodestruct. auto.
Qed.

Variable scale: sval -> sval.

Hypothesis scale_correct: forall ctx sv,
  eval_sval ctx (scale sv) = SOME v <- eval_sval ctx sv IN Some (scalev v).

Fixpoint scale_l (lsv: list_sval): list_sval :=
  match lsv with
  | Snil _ => fSnil 
  | Scons sv lsv' _ => fScons (scale sv) (scale_l lsv')
  end.

Lemma scale_l_correct: forall ctx lsv,
  eval_list_sval ctx (scale_l lsv) = SOME lv <- eval_list_sval ctx lsv IN
  Some (fold_right (fun a l0 => scalev a::l0) nil lv).
Proof.
  induction lsv; simpl; auto.
  rewrite scale_correct with (sv:=sv); auto.
  autodestruct. rewrite IHlsv; auto.
  simplify_option.
Qed.

Definition rescale (sv: sval): sval :=
  match sv with
  | Sfoldr op l sv0 _ =>
      if select_op op then fSfoldr op (scale_l l) (scale sv0)
      else scale sv
  | _ => scale sv
  end.

Theorem rescale_correct ctx sv v:
  eval_sval ctx (scale sv) = Some v ->
  eval_sval ctx (rescale sv) = Some v.
Proof.
  unfold rescale. do 2 autodestruct.
  intros OP _ ; simpl.
  rewrite !scale_correct; auto.
  rewrite scale_l_correct with (lsv:=lsv); auto.
  simpl; do 3 autodestruct; intros FOLD ESV ELSV HI; inv HI.
  erewrite scalev_distr_list; auto.
  rewrite FOLD; reflexivity.
Qed.

End Scale.

Import Datatypes.

(** Accumulating and merging affine forms *)

Section Accumulate.

Variable accv: val -> val -> val.
Variable select_op: operation -> bool.

Hypothesis accv_eval: forall ctx v1 v2 op,
    select_op op = true ->
    eval_operation (cge ctx) (csp ctx) op [v1; v2] (cm0 ctx) = Some (accv v1 v2).

Hypothesis accv_commut: forall v1 v2, accv v1 v2 = accv v2 v1.

Hypothesis accv_assoc: forall v1 v2 v3, accv v1 (accv v2 v3) = accv (accv v1 v2) v3.

Lemma accv_assoc_list ctx op vl v0 accv0
  (ACC_vr: accv vl v0 = accv0)
  (OK_op: select_op op = true)
  :forall l vr
  (ACC_l: fold_right (fun a ob => SOME b <- ob IN
    eval_operation (cge ctx) (csp ctx) op [a;b] (cm0 ctx)) (Some v0) l = Some vr),
  fold_right (fun a ob => SOME b <- ob IN
    eval_operation (cge ctx) (csp ctx) op [a;b] (cm0 ctx)) (Some accv0) l =
  Some (accv vl vr).
Proof.
  induction l; simpl.
  - try_simplify_someHyps.
  - intros vr. autodestruct.
    intros FOLD. erewrite IHl; eauto.
    rewrite !accv_eval; auto.
    intros HI; inv HI.
    rewrite !accv_assoc, (accv_commut a vl); reflexivity.
Qed.

Variable merge1: sval -> sval -> option sval.
Variable acc0: sval -> sval -> sval.
Variable compare: sval -> sval -> comparison. (* typiquement définie à l'aide "ImpHCons.PureComparisons.fast_cmp" *)

Hypothesis compare_correct: forall ctx sv1 sv2 sv3,
  compare sv1 sv2 = Eq ->
  merge1 sv1 sv2 = Some sv3 ->
  eval_sval ctx sv3 =
  SOME v1 <- eval_sval ctx sv1 IN
  SOME v2 <- eval_sval ctx sv2 IN Some (accv v1 v2).

Hypothesis acc0_correct: forall ctx (sv1 sv2: sval),
  eval_sval ctx (acc0 sv1 sv2) =
  SOME v1 <- eval_sval ctx sv1 IN
  SOME v2 <- eval_sval ctx sv2 IN Some (accv v1 v2).

Fixpoint merge (l1 l2: list_sval) {struct l1}: list_sval :=
  match l1 with
  | Snil _ => l2
  | Scons sv1 l1' _ =>
     (fix merge_in l2 { struct l2 } :=
     match l2 with
     | Snil _ => l1
     | Scons sv2 l2' _ =>
       match compare sv1 sv2 with
       | Lt => fScons sv1 (merge l1' l2)
       | Eq => match merge1 sv1 sv2 with
               | Some sv3 => fScons sv3 (merge l1' l2')
               | None => fScons sv1 (fScons sv2 (merge l1' l2'))
               end
       | Gt => fScons sv2 (merge_in l2')
       end
    end) l2
  end.

Theorem merge_correct ctx l1 op
  (OK_op: select_op op = true): forall l2 v1 v2 sv0_1 sv0_2 h1 h2,
  eval_sval ctx (Sfoldr op l1 sv0_1 h1) = Some v1 -> 
  eval_sval ctx (Sfoldr op l2 sv0_2 h2) = Some v2 ->
  eval_sval ctx (fSfoldr op (merge l1 l2) (acc0 sv0_1 sv0_2)) = Some (accv v1 v2).
Proof.
  induction l1; simpl.
  - intros until sv0_2; intros _ _.
    autodestruct; intros EV01 HI; inv HI.
    do 2 autodestruct. rewrite acc0_correct.
    intros EV02 ELV2 FOLD. rewrite EV01, EV02.
    intros; eapply accv_assoc_list; eauto.
  - do 2 autodestruct. intros ELV1 ESV l2.
    induction l2; simpl; intros until sv0_2; intros _ _.
    + do 3 autodestruct; intros EV02 FOLD EV01 ACC0 HI; inv HI.
      rewrite ESV, ELV1, acc0_correct, EV01, EV02; trivial.
      simpl. set (vacc:=accv v0 v2).
      erewrite accv_assoc_list with (accv0:=vacc) (v0:=v0); eauto.
      rewrite accv_eval in *; auto. inv ACC0.
      rewrite <- !accv_assoc, (accv_commut v2 v3); reflexivity.
    + do 5 autodestruct; intros EV02 ELV2 ESV0 FOLD0 EV01 ACC0 FOLD1.
      revert FOLD1; simpl; autodestruct; intros FOLD1 ACC1.
      autodestruct; intros COMP.
      * generalize (IHl1 l2 v3 v6 sv0_1 sv0_2).
        simpl. rewrite ELV1, ELV2, EV01, EV02.
        intros IHl1S; exploit IHl1S; eauto; clear IHl1S.
        do 2 autodestruct.
        intros ACC2 ELVM IHl1S. autodestruct.
        -- intros MERGE1; simpl. erewrite compare_correct; eauto.
           rewrite ESV, ESV0, ELVM; simpl. rewrite IHl1S.
           erewrite accv_eval in *; eauto. inv ACC0; inv ACC1.
           rewrite !accv_assoc; do 2 f_equal.
           rewrite <- !accv_assoc, (accv_commut v3 v4); reflexivity.
        -- intros; simpl. rewrite ESV, ESV0, ELVM; simpl. rewrite IHl1S.
           erewrite !accv_eval in *; eauto. inv ACC0; inv ACC1.
           rewrite !accv_assoc; do 2 f_equal.
           rewrite <- !accv_assoc, (accv_commut v3 v4); reflexivity.
      * generalize (IHl1 (Scons sv0 l2 hid1) v3 v2 sv0_1 sv0_2).
        simpl. rewrite ELV1, ELV2, !acc0_correct, ESV, ESV0, EV01, EV02; trivial.
        intros IHl1S; exploit IHl1S; eauto; clear IHl1S.
        { simpl; rewrite FOLD1; auto. } autodestruct.
        simpl. intros ELVM IHl1S. rewrite IHl1S.
        erewrite accv_eval in *; eauto. inv ACC0; inv ACC1.
        rewrite !accv_assoc; reflexivity.
      * generalize (IHl2 v1 v6 sv0_1 sv0_2).
        simpl. rewrite !acc0_correct, ESV0, EV01, EV02; trivial.
        intros IHl2S; exploit IHl2S; eauto; clear IHl2S.
        { rewrite FOLD0; auto. }
        autodestruct.
        simpl. intros ELVM IHl2S. rewrite IHl2S.
        erewrite accv_eval in *; eauto. inv ACC0; inv ACC1.
        rewrite !accv_assoc; do 2 f_equal.
        rewrite <- accv_assoc, accv_commut; reflexivity.
Qed.

End Accumulate.

(** End of semantics of partial affine forms *)

(* The evaluation of [root_apply] only depends on the evaluation of its arguments *)
Lemma root_apply_morph_equiv o args0 args1 sm0 sm1 ctx
  (EARGS: list_sval_equiv ctx args0 args1)
  (EMEM:  smem_equiv ctx sm0 sm1):
  sval_equiv ctx (root_apply o args0 sm0) (root_apply o args1 sm1).
Proof.
  destruct o; [|destruct aaddr]; simpl; rewrite ?EARGS, ?EMEM; reflexivity.
Qed.

(* Equivalence relation on [option sval] *)
Inductive optsv_simu ctx: option sval -> option sval -> Prop :=
  | Ssome_simu sv1 sv2
      (SIMU: sval_equiv ctx sv1 sv2)
     :optsv_simu ctx (Some sv1) (Some sv2)
  | Snone_simu: optsv_simu ctx None None
.

Global Instance optsv_simu_Equivalence {ctx} : Equivalence (optsv_simu ctx).
Proof.
  constructor.
  - intros []; constructor; reflexivity.
  - intros ? ? []; constructor; auto.
  - intros ? ? ?; do 2 inversion 1; try constructor; auto.
    rewrite SIMU. apply SIMU0.
Qed.

Lemma eval_osv_morph [ctx osv0 osv1]
  (EQ : optsv_simu ctx osv0 osv1):
  eval_osv ctx osv0 = eval_osv ctx osv1.
Proof.
  case EQ; simpl; auto.
Qed.

Definition eval_scondition ctx (cond: condition) (lsv: list_sval): option bool :=
  SOME args <- eval_list_sval ctx lsv IN
  eval_condition cond args (cm0 ctx).

(** The symbolic memory preserves predicate [Mem.valid_pointer] with respect to initial memory. 
    Hence, arithmetic operations and Boolean conditions do not depend on the current memory
   of the block (their semantics only depends on the initial memory of the block).

    The correctness of this idea is proved on lemmas [sexec_op_correct] and [eval_scondition_eq].
*)
Lemma mem_perm_preserv ctx sm m b ofs k p
  (EVAL : eval_smem ctx sm = Some m):
  Mem.perm (cm0 ctx) b ofs k p <-> Mem.perm m b ofs k p.
Proof.
  revert m EVAL; induction sm; simpl; try_simplify_someHyps.
  - reflexivity.
  - unfold Mem.storev; repeat autodestruct; intros.
    erewrite IHsm by reflexivity.
    split; [eapply Mem.perm_store_1|eapply Mem.perm_store_2]; eassumption.
Qed.

Lemma valid_pointer_preserv ctx sm m b ofs
  (EVAL : eval_smem ctx sm = Some m):
  Mem.valid_pointer (cm0 ctx) b ofs = Mem.valid_pointer m b ofs.
Proof.
  apply rew_proj_sumbool_dec.
  eapply mem_perm_preserv; exact EVAL.
Qed.
Local Hint Resolve valid_pointer_preserv: core.

Lemma loadRange_preserved ctx sm m chk a
  (EVAL : eval_smem ctx sm = Some m):
  alive (Mem.loadv chk (cm0 ctx) a) <-> alive (Mem.loadv chk m a).
Proof.
  unfold Mem.loadv; autodestruct; try reflexivity.
  split;
  intro LOAD; apply elim_alive in LOAD as (m' & LOAD);
  apply Mem.load_valid_access in LOAD; unfold Mem.valid_access, Mem.range_perm in LOAD;
  (* FIXME: setoid_rewrite fails in Coq 8.14 *)
  (eapply and_iff_compat_r in LOAD; [|
    do 2 (eapply Morphisms_Prop.all_iff_morphism; intro);
    (idtac + symmetry); solve [eapply mem_perm_preserv; eauto]]);
  apply Mem.valid_access_load in LOAD as (? & ->);
  congruence.
Qed.

(** Map [reg -> option sval] *)

Definition sreg_ok ctx (sreg: reg -> option sval): Prop :=
  forall r sv, sreg r = Some sv -> eval_sval ctx sv <> None.

Definition match_sreg ctx (sreg: reg -> option sval) (rs: regset): Prop :=
  forall r sv, sreg r = Some sv -> eval_sval ctx sv = Some (rs#r).

Lemma match_sreg_ok ctx sreg rs:
  match_sreg ctx sreg rs -> sreg_ok ctx sreg.
Proof.
  intros MATCH r sv H; erewrite MATCH; eauto. congruence.
Qed.
Local Hint Resolve match_sreg_ok: core.

Definition sreg_eq ctx : Relation_Definitions.relation (reg -> option sval) :=
  Morphisms.pointwise_relation reg (optsv_simu ctx).

Lemma sreg_ok_morph ctx:
  forall sr0 sr1 (H : sreg_eq ctx sr0 sr1),
  sreg_ok ctx sr0 <-> sreg_ok ctx sr1.
Proof.
  symmetric_iff.
  intros sr0 sr1 H OK r sv R1.
  specialize (H r); rewrite R1 in H; inv H.
  rewrite <- SIMU.
  eapply OK; eauto.
Qed.

Definition total_sreg [A B] (rs : A -> option B) :=
  forall r, alive (rs r).

(** The semantics of SIs. *)

Section SI_Semantics.

Local Hint Resolve si_wf: core.

Definition si_ok ctx (si: fpasv): Prop := 
  forall sv, List.In sv (fpa_ok si) -> eval_sval ctx sv <> None.

Lemma si_ok_eval si r sv ctx:
  si_ok ctx si -> si r=Some sv -> eval_sval ctx sv <> None.
Proof.
   intros OK H H0; destruct (is_input_dec sv) as [H1|H1]. { inv H1; simpl in *; congruence. }
   intros; destruct (OK sv); eauto.
Qed.

Lemma si_ok_sreg ctx (si: fpasv): si_ok ctx si -> sreg_ok ctx si.
Proof.
  unfold si_ok, not; intros H r sv H0 H1.
  destruct (is_input_dec sv) as [X|X]; eauto.
  inv X; simpl in *; congruence.
Qed.

Definition match_si ctx (si: fpasv) (rs: regset): Prop :=
  si_ok ctx si /\ match_sreg ctx si rs.

Lemma match_si_ok ctx si rs:
  match_si ctx si rs -> si_ok ctx si.
Proof.
  destruct 1; auto.
Qed.
Local Hint Resolve match_si_ok si_ok_sreg: core.

Definition match_invs ctx (csix: invariants) (rs: regset): Prop :=
  match_si ctx (history csix) (crs0 ctx) 
  /\ match_si ctx (glue csix) rs.

Lemma only_liveness_match_si ctx si: 
  only_liveness si -> match_si ctx si (crs0 ctx).
Proof.
  intros (ONLYok & ONLY); split.
  - intros sv. rewrite ONLYok; simpl. intuition.
  - intros r sv EQ. exploit ONLY; eauto.
    intros; subst; simpl; auto.
Qed.
Local Hint Resolve only_liveness_match_si: core.

Lemma only_liveness_match_invs ctx csix:
  only_liveness (history csix) ->
  only_liveness (glue csix) ->
  match_invs ctx csix (crs0 ctx).
Proof.
  unfold match_invs; intuition eauto.
Qed.

(* The evaluation of a symbolic value [sv] only depends on the registers that appear in its expression *)
Lemma svfree_preserv ge sp rs1 rs2 m r sv
  (EQREGS: forall r0, r0 <> r -> rs1#r0 = rs2#r0):
  svfree sv r -> 
  eval_sval (Bcctx ge sp rs1 m) sv = eval_sval (Bcctx ge sp rs2 m) sv.
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => lsvfree lsv r ->
      eval_list_sval (Bcctx ge sp rs1 m) lsv = eval_list_sval (Bcctx ge sp rs2 m) lsv)
    (P1 := fun sm => smfree sm r ->
      eval_smem (Bcctx ge sp rs1 m) sm = eval_smem (Bcctx ge sp rs2 m) sm)
    (P2 := fun ok => okclausefree ok r ->
      eval_okclauseb (Bcctx ge sp rs1 m) ok = eval_okclauseb (Bcctx ge sp rs2 m) ok);
    simpl in *; auto;
    try solve [ intro H; decompose [ Logic.and ] H;
                try rewrite IHsv; try rewrite IHsv0; try rewrite IHsv1;
                auto ].
  intros. rewrite EQREGS; auto.
Qed.

(* TODO move elsewhere? *)
Lemma fold_right_ext {A B} (f1 f2: A -> B -> B) b l:
  (forall x y, f1 x y = f2 x y) ->
  fold_right f1 b l = fold_right f2 b l.
Proof.
  intros EQ; induction l; simpl; auto.
  rewrite IHl, EQ; reflexivity.
Qed.

Lemma svfreem_preserv ge sp rs m1 m2 sv:
  svfreem sv -> 
  eval_sval (Bcctx ge sp rs m1) sv = eval_sval (Bcctx ge sp rs m2) sv.
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => lsvfreem lsv ->
      eval_list_sval (Bcctx ge sp rs m1) lsv = eval_list_sval (Bcctx ge sp rs m2) lsv)
    (P1 := fun sm => True)
    (P2 := fun ok => okclausefreem ok ->
      eval_okclauseb (Bcctx ge sp rs m1) ok = eval_okclauseb (Bcctx ge sp rs m2) ok);
    simpl in *;
    try solve [ tauto
              | intro H; decompose [ Logic.and ] H;
                try rewrite IHsv; try rewrite IHsv0; try rewrite IHsv1;
                auto ].
  + intros (SMF & LSVF). rewrite IHsv; auto.
    autodestruct.
    intros; eapply op_depends_on_memory_correct; eauto.
  + intros (SMF & LSVF & SVF). rewrite IHsv, IHsv0; auto.
    do 2 autodestruct.
    intros; eapply fold_right_ext.
    intros; destruct y; auto.
    eapply op_depends_on_memory_correct; eauto.
Qed.

Lemma matchsi_update_r ge sp rs1 rs2 m res (csi: csasv)
  (FREE: sifree csi res)
  (ONLYLIVEr: forall sv, csi res = Some sv -> sv = fSinput res)
  (MATCH: match_si (Bcctx ge sp rs1 m) (csi_remove res csi) rs2)
  :forall v, match_si (Bcctx ge sp (rs1#res <- v) m) csi (rs2#res <- v).
Proof.
  destruct FREE as (FREE_In & FREE).
  unfold match_si, sifree.
  intros v; split.
  * intros sv H H0.
    exploit match_si_ok; eauto.
    erewrite svfree_preserv; eauto.
    intros; rewrite PMap.gso; eauto.
  * intros r; destruct (Pos.eq_dec res r) as [EQ|DIFF].
    + subst.
      rewrite PMap.gss.
      intros sv EQ; exploit ONLYLIVEr; simpl; eauto.
      intros X; inv X; simpl in *.
      rewrite PMap.gss; eauto.
    + rewrite PMap.gso; eauto.
      intros sv EQ.
      generalize EQ. erewrite <- csi_gro; eauto.
      intros EQr.
      destruct MATCH as (MATCH_In & MATCH).
      erewrite <- MATCH; eauto.
      destruct (only_live_input_dec r sv) as [H|H].
      { inv H; simpl. rewrite PMap.gso; eauto. }
      intros; erewrite svfree_preserv; eauto.
      intros; rewrite PMap.gso; eauto.
Qed.

Lemma matchsi_update_m ge sp rs1 rs2 m1 m2 (si: fpasv)
  (FREEm: sifreem si)
  (MATCH: match_si (Bcctx ge sp rs1 m1) si rs2)
  :match_si (Bcctx ge sp rs1 m2) si rs2.
Proof.
  unfold sifreem in *.
  destruct MATCH as (MATCH_In & MATCH); split.
  * intros sv H H0; eapply MATCH_In; eauto.
    erewrite svfreem_preserv; eauto.
  * intros r sv H.
    erewrite svfreem_preserv; eauto.
    destruct (is_input_dec sv) as [H1|H1]; eauto.
    inv H1; simpl; auto.
Qed.
Local Hint Resolve matchsi_update_m: core.

Lemma matchinvs_update_m ge sp rs1 rs2 m1 m2 csix:
  sifreem (history csix) ->
  sifreem (glue csix) ->
  match_invs (Bcctx ge sp rs1 m1) csix rs2 ->
  match_invs (Bcctx ge sp rs1 m2) csix rs2.
Proof.
  unfold match_invs; simpl; intuition eauto.
Qed.

Lemma clobbered_compat_sifreem csi res: clobbered_compat csi res -> sifreem csi.
Proof.
  intros [_ FREEm _]; auto.
Qed.

Lemma clobbered_compat_sifreem_remove csi res:
  clobbered_compat csi res -> sifreem (csi_remove res csi).
Proof.
  intros [_ FREEm _]; auto.
Qed.

Local Hint Resolve clobbered_compat_sifreem clobbered_compat_sifreem_remove: core.

Lemma clobbered_compat_matchsi_preserv ge sp rs1 rs2 m1 csi res:
  clobbered_compat csi res ->
  match_si (Bcctx ge sp rs1 m1) (csi_remove res csi) rs2 ->
  forall v m2, match_si (Bcctx ge sp (rs1#res <- v) m2) csi (rs2#res <- v).
Proof.
  intros COMPAT MATCHSI v m2; eapply matchsi_update_m; eauto.
  destruct COMPAT. eapply matchsi_update_r; eauto.
Qed.

Local Hint Resolve clobbered_compat_matchsi_preserv: core.

Lemma clobbered_compat_matchinvs_preserv ge sp rs1 rs2 m1 (csix: invariants) res:
  clobbered_compat (history csix) res ->
  clobbered_compat (glue csix) res ->
  match_invs (Bcctx ge sp rs1 m1) (csix_remove res csix) rs2 ->
  forall v m2, match_invs (Bcctx ge sp (rs1#res <- v) m2) csix (rs2#res <- v).
Proof.
  unfold csix_remove, match_invs; simpl; intuition eauto.
Qed.

End SI_Semantics.

(** * Auxiliary definitions on Builtins *)

Section Builtins.

Section EVAL_BUILTIN_SARG. (* adapted from Events.v *)

Variable ctx: iblock_common_context.
Variable m: mem.

Inductive eval_builtin_sarg: builtin_arg sval -> val -> Prop :=
  | seval_BA: forall x v,
      eval_sval ctx x = Some v ->
      eval_builtin_sarg (BA x) v
  | seval_BA_int: forall n,
      eval_builtin_sarg (BA_int n) (Vint n)
  | seval_BA_long: forall n,
      eval_builtin_sarg (BA_long n) (Vlong n)
  | seval_BA_float: forall n,
      eval_builtin_sarg (BA_float n) (Vfloat n)
  | seval_BA_single: forall n,
      eval_builtin_sarg (BA_single n) (Vsingle n)
  | seval_BA_loadstack: forall chunk ofs v,
      Mem.loadv chunk m (Val.offset_ptr (csp ctx) ofs) = Some v ->
      eval_builtin_sarg (BA_loadstack chunk ofs) v
  | seval_BA_addrstack: forall ofs,
      eval_builtin_sarg (BA_addrstack ofs) (Val.offset_ptr (csp ctx) ofs)
  | seval_BA_loadglobal: forall chunk id ofs v,
      Mem.loadv chunk m (Senv.symbol_address (cge ctx) id ofs) = Some v ->
      eval_builtin_sarg (BA_loadglobal chunk id ofs) v
  | seval_BA_addrglobal: forall id ofs,
      eval_builtin_sarg (BA_addrglobal id ofs) (Senv.symbol_address (cge ctx) id ofs)
  | seval_BA_splitlong: forall hi lo vhi vlo,
      eval_builtin_sarg hi vhi -> eval_builtin_sarg lo vlo ->
      eval_builtin_sarg (BA_splitlong hi lo) (Val.longofwords vhi vlo)
  | seval_BA_addptr: forall a1 a2 v1 v2,
      eval_builtin_sarg a1 v1 -> eval_builtin_sarg a2 v2 ->
      eval_builtin_sarg (BA_addptr a1 a2)
                       (if Archi.ptr64 then Val.addl v1 v2 else Val.add v1 v2)
.

Definition eval_builtin_sargs (al: list (builtin_arg sval)) (vl: list val) : Prop :=
  list_forall2 eval_builtin_sarg al vl.

End EVAL_BUILTIN_SARG.

(* Relation between [eval_builtin_sarg] and [eval_builtin_arg]:*)

Lemma eval_builtin_sarg_iff [A B : Type] ctx (fs : A -> option sval) (fb : A -> option B) (fv : B -> val)
  (arg : builtin_arg A) (sarg : builtin_arg sval) (barg : builtin_arg B) (m : mem) (v : val)
  (MATCH: forall (x : A) (y : B) (sv : sval),
            fs x = Some sv -> fb x = Some y ->
            eval_sval ctx sv = Some (fv y))
  (MAP0: map_builtin_arg_opt fs arg = Some sarg)
  (MAP1: map_builtin_arg_opt fb arg = Some barg):
  eval_builtin_sarg ctx m sarg v <-> eval_builtin_arg (cge ctx) fv (csp ctx) m barg v.
Proof.
  split; intro EVAL.
  - revert arg barg MAP0 MAP1. induction EVAL; intros arg barg;
      set (g := eval_builtin_arg _ _ _ _ _ _); (* avoid the destruction of the if-then-else in [eval_BA_addptr] *)
      case arg as []; simpl; repeat autodestruct; intros; simplify_someHyps;
      subst g.
    all:try solve [econstructor; eauto].
    intros EVAL FB FS. rewrite (MATCH _ _ _ FS FB) in EVAL. injection EVAL as <-.
    apply eval_BA.
  - revert arg sarg MAP0 MAP1. induction EVAL; intros arg sarg; simpl;
      set (g := eval_builtin_sarg _ _ _ _);
      case arg as []; simpl; repeat autodestruct; intros; simplify_someHyps;
      subst g.
    all:solve [econstructor; eauto].
Qed.

(* Under a [match_sreg ctx sreg rs] assumption, the following diagram commutes:

   arg : builtin_arg reg   -------------------------
         |                                         |
         | map_builtin_arg(_opt) sreg              | eval_builtin_arg rs
         V                                         V
   b : builtin_arg sval  ------------------->  varg : val
                          eval_builtin_sarg
 *)

Lemma map_builtin_arg_opt_id A (f : A -> option A) b
  (FID: forall x, f x = Some x):
  map_builtin_arg_opt f b = Some b.
Proof.
  induction b; simpl; rewrite ?FID, ?IHb1, ?IHb2; reflexivity.
Qed.

Lemma builtin_arg_opt_map_eval_iff ctx rs m arg varg
  (sreg : reg -> option sval) (b: builtin_arg sval)
  (MAP : map_builtin_arg_opt sreg arg = Some b)
  (MATCH : match_sreg ctx sreg rs):
  eval_builtin_sarg ctx m b varg <->
  eval_builtin_arg (cge ctx) (fun r => rs # r) (csp ctx) m arg varg.
Proof.
  eapply eval_builtin_sarg_iff with (fb := fun r => Some r); try eassumption.
  - injection 2 as ->. eauto.
  - apply map_builtin_arg_opt_id. reflexivity.
Qed.

Definition eval_builtin_sval ctx : builtin_arg sval -> option (builtin_arg val) :=
  map_builtin_arg_opt (eval_sval ctx).

Definition eval_list_builtin_sval ctx : list (builtin_arg sval) -> option (list (builtin_arg val)) :=
  map_opt (eval_builtin_sval ctx).

(*
   bs : builtin_arg sval   -------------------------
         |                                         |
         | eval_builtin_sval                       | eval_builtin_sarg
         V                                         V
   b : builtin_arg val   ------------------->  varg : val
                          eval_builtin_arg
 *)

Lemma eval_builtin_sval_arg ctx bs:
  forall ba m v, 
  eval_builtin_sval ctx bs = Some ba ->
  eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m ba v ->
  eval_builtin_sarg ctx m bs v.
Proof.
  unfold eval_builtin_sval;
  intros ba m v MAP EVAL.
  eapply eval_builtin_sarg_iff with (fs := fun id => Some id) (fb := eval_sval ctx) in EVAL. exact EVAL.
  - injection 1 as ->. auto.
  - apply map_builtin_arg_opt_id. reflexivity.
  - assumption.
Qed.

Lemma eval_builtin_sarg_sval ctx m v: forall bs,
  eval_builtin_sarg ctx m bs v ->
  exists ba,
    eval_builtin_sval ctx bs = Some ba
    /\ eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m ba v.
Proof.
  intros bs EVAL.
  assert (E: eval_builtin_sval ctx bs <> None). {
    unfold eval_builtin_sval; induction EVAL; simpl; repeat autodestruct; congruence.
  }
  case (eval_builtin_sval ctx bs) as [ba|] eqn:BA. 2:congruence.
  exists ba. split. reflexivity.
  eapply eval_builtin_sarg_iff with (fs := fun id => Some id) (fb := eval_sval ctx) in EVAL. exact EVAL.
  - injection 1 as ->. auto.
  - apply map_builtin_arg_opt_id. reflexivity.
  - assumption.
Qed.

Lemma eval_builtin_sval_args ctx lbs:
  forall lba m v, 
  eval_list_builtin_sval ctx lbs = Some lba ->
  list_forall2 (eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m) lba v ->
  eval_builtin_sargs ctx m lbs v.
Proof.
  unfold eval_builtin_sargs, eval_list_builtin_sval; induction lbs; simpl; intros lba m v.
  - injection 1 as <-. inversion 1. econstructor.
  - repeat autodestruct. injection 3 as <-. inversion 1.
    econstructor.
    + eapply eval_builtin_sval_arg; eauto.
    + eapply IHlbs; eauto.
Qed.

Lemma eval_builtin_sargs_sval ctx m lv: forall lbs,
  eval_builtin_sargs ctx m lbs lv ->
  exists lba,
    eval_list_builtin_sval ctx lbs = Some lba
    /\ list_forall2 (eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m) lba lv.
Proof.
  unfold eval_list_builtin_sval. induction 1.
  - eexists. constructor.
    + simpl. reflexivity.
    + constructor.
  - destruct IHlist_forall2 as (lba & A & B).
    apply eval_builtin_sarg_sval in H. destruct H as (ba & A' & B').
    eexists. constructor.
    + simpl. rewrite A'. rewrite A. reflexivity.
    + constructor; assumption.
Qed.

Lemma eval_builtin_sval_correct ctx m: forall bs1 v bs2,
  eval_builtin_sarg ctx m bs1 v ->
  (eval_builtin_sval ctx bs1) = (eval_builtin_sval ctx bs2) ->
  eval_builtin_sarg ctx m bs2 v.
Proof.
  intros. exploit eval_builtin_sarg_sval; eauto.
  intros (ba & X1 & X2).
  eapply eval_builtin_sval_arg; eauto.
  congruence.
Qed.

Lemma eval_list_builtin_sval_correct ctx m vargs: forall lbs1,
  eval_builtin_sargs ctx m lbs1 vargs ->
  forall lbs2, (eval_list_builtin_sval ctx lbs1) = (eval_list_builtin_sval ctx lbs2) ->
  eval_builtin_sargs ctx m lbs2 vargs.
Proof.
  intros. exploit eval_builtin_sargs_sval; eauto.
  intros (ba & X1 & X2).
  eapply eval_builtin_sval_args; eauto.
  congruence.
Qed.

End Builtins.

(** * Symbolic (final) value of a block *)

Inductive sfval :=
  | Sgoto (pc: exit)
  | Scall (sig:signature) (svos: sval + ident) (lsv:list_sval) (res:reg) (pc:exit)
  | Stailcall: signature -> sval + ident -> list_sval -> sfval
  | Sbuiltin (ef:external_function) (sargs: list (builtin_arg sval)) (res: builtin_res reg) (pc:exit)
  | Sjumptable (sv: sval) (tbl: list exit)
  | Sreturn: option sval -> sfval
.

Definition sfind_function ctx (svos : sval + ident): option fundef :=
  match svos with
  | inl sv => SOME v <- eval_sval ctx sv IN Genv.find_funct (cge ctx) v
  | inr symb => SOME b <- Genv.find_symbol (cge ctx) symb IN Genv.find_funct_ptr (cge ctx) b
  end.

(** We encapsulate the context of execution of a block in order
   to specify it with the associated function *)
Record iblock_function_context := Bfctx {
  cf: function;
  cc:> iblock_common_context
}.

Import ListNotations.
Local Open Scope list_scope.

Inductive sem_sfval ctx stk : sfval -> regset -> mem -> trace -> state -> Prop :=
  | exec_Sgoto pc rs m:
      sem_sfval ctx stk (Sgoto pc) rs m E0 (State stk (cf ctx) (csp ctx) pc rs m (ctx_bc ctx))
  | exec_Sreturn pstk osv rs m m' bc' v:
      (csp ctx) = (Vptr pstk Ptrofs.zero) ->
      Mem.free m pstk 0 (cf ctx).(fn_stacksize) = Some m' ->
      match osv with Some sv => eval_sval ctx sv | None => Some Vundef end = Some v ->
      sem_sfval ctx stk (Sreturn osv) rs m
         E0 (Returnstate stk v m' bc')
  | exec_Scall rs m sig svos lsv args res pc fd bc':
      sfind_function ctx svos = Some fd ->
      funsig fd = sig ->
      eval_list_sval ctx lsv = Some args ->
      sem_sfval ctx stk (Scall sig svos lsv res pc) rs m
        E0 (Callstate (Stackframe res (cf ctx) (csp ctx) pc rs::stk) fd args m bc')
  | exec_Stailcall pstk rs m sig svos args fd m' bc' lsv:
      sfind_function ctx svos = Some fd ->
      funsig fd = sig ->
      (csp ctx) = Vptr pstk Ptrofs.zero ->
      Mem.free m pstk 0 (cf ctx).(fn_stacksize) = Some m' ->
      eval_list_sval ctx lsv = Some args ->
      sem_sfval ctx stk (Stailcall sig svos lsv) rs m
        E0 (Callstate stk fd args m' bc')
  | exec_Sbuiltin m' bc' rs m vres res pc t sargs ef vargs:
      eval_builtin_sargs ctx m sargs vargs ->
      external_call ef (cge ctx) vargs m t vres m' ->
      sem_sfval ctx stk (Sbuiltin ef sargs res pc) rs m
        t (State stk (cf ctx) (csp ctx) pc (regmap_setres res vres rs) m' bc')
  | exec_Sjumptable sv tbl pc' n rs m:
      eval_sval ctx sv = Some (Vint n) ->
      list_nth_z tbl (Int.unsigned n) = Some pc' ->
      sem_sfval ctx stk (Sjumptable sv tbl) rs m
        E0 (State stk (cf ctx) (csp ctx) pc' rs m (ctx_bc ctx))
.

(** * Preservation properties under a [simu_proof_context] *)

Record simu_proof_context := Sctx {
  sge1: BTL.genv;
  sge2: BTL.genv;
  sge_match: forall s, Genv.find_symbol sge1 s = Genv.find_symbol sge2 s;
  ssp: val;
  srs0: regset;
  smbc: mem * block_classification
}.

Definition sm0 ctx : mem := fst (smbc ctx).

Definition bcctx1 (ctx: simu_proof_context) := Bcctx ctx.(sge1) ctx.(ssp) ctx.(srs0) ctx.(smbc).
Definition bcctx2 (ctx: simu_proof_context) := Bcctx ctx.(sge2) ctx.(ssp) ctx.(srs0) ctx.(smbc).

Definition okpred := 
  {p : iblock_common_context -> Prop | forall pctx : simu_proof_context, p (bcctx1 pctx) <-> p (bcctx2 pctx)}.

Lemma okpred_preserved (p : okpred) (pctx : simu_proof_context):
  `p (bcctx1 pctx) <-> `p (bcctx2 pctx).
Proof.
  apply (proj2_sig p).
Qed.

Program Definition okConst (P : Prop) : okpred := fun _ => P.
Next Obligation. reflexivity. Qed.

Section SymbValPreserved.

Hypothesis ctx: simu_proof_context.
Local Hint Resolve sge_match: core.

Lemma eval_sval_preserved_comb:
  (forall sv,  eval_sval (bcctx1 ctx) sv = eval_sval (bcctx2 ctx) sv) /\
  (forall lsv, eval_list_sval (bcctx1 ctx) lsv = eval_list_sval (bcctx2 ctx) lsv) /\
  (forall sm,  eval_smem (bcctx1 ctx) sm = eval_smem (bcctx2 ctx) sm) /\
  (forall ok,  eval_okclauseb (bcctx1 ctx) ok = eval_okclauseb (bcctx2 ctx) ok).
Proof.
  apply sval_mut_comb;
    simpl in *; auto; unfold if_Some, ex_Some; simpl;
    repeat first [intros ->|intro]; 
    try solve [ repeat (
      try erewrite ?eval_addressing_preserved, ?eval_operation_preserved,
                   ?adp_addr_match_preserved, ?adp_op_promotable_preserved
                by eauto;
      first [ reflexivity | apply rew_proj_sumbool_dec
            | autodestruct; intro ] )].
Qed.

Lemma eval_sval_preserved sv:
  eval_sval (bcctx1 ctx) sv = eval_sval (bcctx2 ctx) sv.
Proof. apply eval_sval_preserved_comb. Qed.

Lemma list_sval_eval_preserved lsv: 
  eval_list_sval (bcctx1 ctx) lsv = eval_list_sval (bcctx2 ctx) lsv.
Proof. apply eval_sval_preserved_comb. Qed.

Lemma smem_eval_preserved sm: 
  eval_smem (bcctx1 ctx) sm = eval_smem (bcctx2 ctx) sm.
Proof. apply eval_sval_preserved_comb. Qed.

Lemma eval_okclauseb_preserved ok:
  eval_okclauseb (bcctx1 ctx) ok = eval_okclauseb (bcctx2 ctx) ok.
Proof. apply eval_sval_preserved_comb. Qed.

Lemma eval_okclause_preserved ok:
  eval_okclause (bcctx1 ctx) ok <-> eval_okclause (bcctx2 ctx) ok.
Proof.
  rewrite <-!eval_okclauseb_iff, eval_okclauseb_preserved.
  reflexivity.
Qed.

Lemma optsv_simu_preserved sv0 sv1:
  optsv_simu (bcctx1 ctx) sv0 sv1 <-> optsv_simu (bcctx2 ctx) sv0 sv1.
Proof.
  split; inversion 1; constructor; revert SIMU;
  rewrite !eval_sval_preserved; auto.
Qed.

Lemma eval_builtin_sval_preserved sv:
  eval_builtin_sval (bcctx1 ctx) sv = eval_builtin_sval (bcctx2 ctx) sv.
Proof.
  unfold eval_builtin_sval; induction sv; simpl in *; auto.
  all: try (erewrite eval_sval_preserved by eauto); trivial.
  all: erewrite IHsv1, IHsv2 by eauto; reflexivity.
Qed.

Lemma eval_list_builtin_sval_preserved lsv:
  eval_list_builtin_sval (bcctx1 ctx) lsv = eval_list_builtin_sval (bcctx2 ctx) lsv.
Proof.
  unfold eval_list_builtin_sval; induction lsv; simpl in *; auto.
  erewrite eval_builtin_sval_preserved, IHlsv.
  reflexivity.
Qed.

Lemma eval_scondition_preserved cond lsv:
  eval_scondition (bcctx1 ctx) cond lsv = eval_scondition (bcctx2 ctx) cond lsv.
Proof.
  unfold eval_scondition.
  rewrite list_sval_eval_preserved. destruct eval_list_sval; auto.
Qed.

Lemma match_sreg_preserved sreg rs:
  match_sreg (bcctx1 ctx) sreg rs <-> match_sreg (bcctx2 ctx) sreg rs.
Proof.
  unfold match_sreg; setoid_rewrite eval_sval_preserved; reflexivity.
Qed.
Local Hint Resolve match_sreg_preserved: core.

Lemma match_si_preserved si rs:
  match_si (bcctx1 ctx) si rs <-> match_si (bcctx2 ctx) si rs.
Proof.
  unfold match_si, si_ok.
  setoid_rewrite eval_sval_preserved.
  rewrite match_sreg_preserved.
  reflexivity.
Qed.
Local Hint Resolve match_si_preserved: core.

Lemma match_invs_preserved csix rs:
  match_invs (bcctx1 ctx) csix rs <-> match_invs (bcctx2 ctx) csix rs.
Proof.
  unfold match_invs.
  rewrite !match_si_preserved.
  reflexivity.
Qed.

(* additional preservation properties under this additional hypothesis *)
Hypothesis senv_preserved_BTL: Senv.equiv (sge1 ctx) (sge2 ctx).

Lemma senv_find_symbol_preserved id:
  Senv.find_symbol (sge1 ctx) id = Senv.find_symbol (sge2 ctx) id.
Proof.
  destruct senv_preserved_BTL as (A & B & C). congruence.
Qed.

Lemma senv_symbol_address_preserved id ofs:
  Senv.symbol_address (sge1 ctx) id ofs = Senv.symbol_address (sge2 ctx) id ofs.
Proof.
  unfold Senv.symbol_address. rewrite senv_find_symbol_preserved.
  reflexivity.
Qed.

Lemma eval_builtin_sarg_preserved m: forall bs varg,
  eval_builtin_sarg (bcctx1 ctx) m bs varg ->
  eval_builtin_sarg (bcctx2 ctx) m bs varg.
Proof.
  induction 1; simpl.
  all: try (constructor; auto).
  - rewrite <- eval_sval_preserved. assumption.
  - rewrite <- senv_symbol_address_preserved. assumption.
  - rewrite senv_symbol_address_preserved. eapply seval_BA_addrglobal.
Qed.

Lemma eval_builtin_sargs_preserved m lbs vargs:
  eval_builtin_sargs (bcctx1 ctx) m lbs vargs ->
  eval_builtin_sargs (bcctx2 ctx) m lbs vargs.
Proof.
  induction 1; constructor; eauto.
  eapply eval_builtin_sarg_preserved; auto.
Qed.

End SymbValPreserved.

(** * Syntax and Semantics of symbolic internal states *)

(** [sis_hyp] and [sis_pre] are precondition on the initial context with the following meaning:
    - [sis_hyp] is a condition on the validity of the symbolic execution.
      There is no relation between the SE and the BTL semantics if this predicate is false.
    - [sis_pre] is used to defines [sis_ok] with is true if and only if there is an execution of the BTL iblock
      (that is, if the execution of the iblock does not fail). *)
Record sistate := {
  sis_hyp  :  okpred;
  sis_pre  :  okpred;
  sis_sreg :> reg -> option sval;
  sis_smem :  smem;
}.

(** OK property for internal states: predicate on which there exists an execution of [sis]. *)
Record sis_ok ctx (sis: sistate): Prop := {
  OK_PRE  : `sis.(sis_pre) ctx;
  OK_SMEM : eval_smem ctx sis.(sis_smem) <> None;
  OK_SREG : sreg_ok ctx sis
}.

Record sistate_eq ctx (si0 si1 : sistate) : Prop := {
  EQ_SIS_HYP : `si0.(sis_hyp) ctx <-> `si1.(sis_hyp) ctx;
  EQ_SIS_OK  : sis_ok ctx si0 <-> sis_ok ctx si1;
  EQ_SIS_SREG: sreg_eq ctx si0.(sis_sreg) si1.(sis_sreg);
  EQ_SIS_SMEM: smem_equiv ctx (si0.(sis_smem)) (si1.(sis_smem))
}.

Global Instance sistate_Equivalence {ctx : iblock_common_context} : Equivalence (sistate_eq ctx).
Proof.
  constructor.
  - intros ?; constructor; reflexivity.
  - intros ? ? []; constructor; symmetry; auto.
  - intros ? ? ? [] []; constructor; etransitivity; eauto.
Qed.

Lemma intro_sistate_eq_eq_pre ctx (si0 si1 : sistate)
  (EQ_SIS_HYP : `si0.(sis_hyp) ctx <-> `si1.(sis_hyp) ctx)
  (EQ_SIS_PRE:  `si0.(sis_pre) ctx <-> `si1.(sis_pre) ctx)
  (EQ_SIS_SREG: sreg_eq ctx si0.(sis_sreg) si1.(sis_sreg))
  (EQ_SIS_SMEM: smem_equiv ctx (si0.(sis_smem)) (si1.(sis_smem))):
  sistate_eq ctx si0 si1.
Proof.
  constructor; try assumption.
  split; intros [ ]; constructor; try solve [tauto | congruence];
  eapply sreg_ok_morph; eauto; symmetry; auto.
Qed.

Lemma sis_ok_morph [ctx si0 si1]:
  sistate_eq ctx si0 si1 ->
  sis_ok ctx si0 <-> sis_ok ctx si1.
Proof.
  intro E. apply E.
Qed.

Lemma sis_ok_preserved ctx sis:
  sis_ok (bcctx1 ctx) sis <-> sis_ok (bcctx2 ctx) sis.
Proof.
  split; intros H; inv H; econstructor;
  solve [ apply okpred_preserved; assumption
        | revert OK_SMEM0; rewrite smem_eval_preserved; auto
        | revert OK_SREG0; unfold sreg_ok;
          setoid_rewrite eval_sval_preserved; auto].
Qed.

(** Predicate on which (rs, m) is a possible final state after evaluating [ss]
    on ((crs0 ctx), (cm0 ctx)) *)
Definition sem_sistate ctx (sis: sistate) (rs: regset) (m: mem): Prop :=
  `sis.(sis_pre) ctx
  /\ eval_smem ctx sis.(sis_smem) = Some m
  /\ match_sreg ctx sis rs
.

Lemma sem_sistate_preserved ctx sis rs m:
  sem_sistate (bcctx1 ctx) sis rs m <-> sem_sistate (bcctx2 ctx) sis rs m.
Proof.
  unfold sem_sistate.
  rewrite okpred_preserved, smem_eval_preserved, match_sreg_preserved.
  reflexivity.
Qed.

Lemma sem_sis_ok ctx sis rs m:
  sem_sistate ctx sis rs m -> sis_ok ctx sis.
Proof.
  intros (PRE&MEM&REG).
  econstructor; solve [eauto | congruence].
Qed.

Lemma sem_sistate_determ_mem ctx sis rs1 m1 rs2 m2:
  sem_sistate ctx sis rs1 m1 ->
  sem_sistate ctx sis rs2 m2 ->
  m1 = m2.
Proof.
  intros H1 H2.
  destruct H1 as (_&MEM1&REG1), H2 as (_&MEM2&REG2); simpl in *.
  congruence.
Qed.


(* relation between the initial and resulting symbolic states of the operations *)
Record sis_rel (sis0 sis1 : sistate) : Prop := {
  SRL_HY: forall ctx, `sis1.(sis_hyp) ctx -> `sis0.(sis_hyp) ctx;
  SRL_OK: forall ctx, sis_ok ctx sis1 -> sis_ok ctx sis0;
  SRL_HY_SIS: forall ctx, `sis0.(sis_hyp) ctx -> ~sis_ok ctx sis0 -> `sis1.(sis_hyp) ctx;
}.

Global Instance sis_rel_PreOrder: PreOrder sis_rel.
Proof.
  constructor.
  - constructor; tauto.
  - intros ? ? ? [?] [?]; constructor; eauto.
    intro ctx.
    repeat match goal with H: forall (_ : iblock_common_context), _ |- _ => specialize (H ctx) end.
    tauto.
Qed.

Section SIS_OPERATIONS.

Local Ltac sis_rel_tac :=
  constructor; simpl; [tauto | inversion 1; try tauto; constructor; simpl in *; tauto | tauto].

Definition sis_empty: sistate :=
  {|
    sis_hyp  := okConst True;
    sis_pre  := okConst True;
    sis_sreg := fun r => Some (fSinput r);
    sis_smem := fSinit 
  |}.

Lemma sis_ok_empty ctx:
  sis_ok ctx sis_empty.
Proof.
  unfold sis_empty; constructor; simpl; try congruence; auto.
  inversion 1; simpl; congruence.
Qed.

Lemma sem_sistate_empty ctx:
  sem_sistate ctx sis_empty (crs0 ctx) (cm0 ctx).
Proof.
  repeat split.
  inversion 1; reflexivity.
Qed.

Lemma empty_total_sreg:
  total_sreg sis_empty.
Proof.
  discriminate 1.
Qed.


Program Definition add_hyp (hy : okpred) (sis : sistate) : sistate :=
  {|
    sis_hyp  := fun ctx => sis.(sis_hyp) ctx /\ (sis_ok ctx sis -> hy ctx);
    sis_pre  := sis.(sis_pre);
    sis_sreg := sis.(sis_sreg);
    sis_smem := sis.(sis_smem);
  |}.
Next Obligation.
  rewrite !okpred_preserved, sis_ok_preserved. reflexivity.
Qed.

Lemma ok_add_hyp ctx hy sis:
  sis_ok ctx (add_hyp hy sis) <-> sis_ok ctx sis.
Proof.
  split; intros []; constructor; simpl in *; assumption.
Qed.

Lemma sem_sistate_add_hyp ctx hy sis rs m:
  sem_sistate ctx (add_hyp hy sis) rs m <->
  sem_sistate ctx sis rs m.
Proof.
  unfold sem_sistate; simpl; tauto.
Qed.

Lemma add_hyp_rel sis hy:
  sis_rel sis (add_hyp hy sis).
Proof. sis_rel_tac. Qed.


Definition abort_sis := add_hyp (okConst False).

Lemma abort_sis_not_hyp ctx sis
  (SOK : sis_ok ctx sis):
  ~proj1_sig (abort_sis sis).(sis_hyp) ctx.
Proof.
  intro HYP; apply HYP; auto.
Qed.

Lemma abort_sis_rel sis:
  sis_rel sis (abort_sis sis).
Proof. apply add_hyp_rel. Qed.


Definition fset [A B : Type] (e : forall (x y : A), {x=y}+{x<>y}) (x : A) (y : B) (f : A -> B) : A -> B :=
  fun x' => if e x' x then y else f x'.

Lemma fset_gs [A B] e x y (f : A -> B):
  fset e x y f x = y.
Proof.
  unfold fset; case e; congruence.
Qed.

Lemma fset_go [A B] e x y (f : A -> B) x'
  (O : x' <> x):
  fset e x y f x' = f x'.
Proof.
  unfold fset; case e; congruence.
Qed.

Program Definition set_sreg (r:reg) (sv:sval) (sis:sistate): sistate :=
  {|
    sis_hyp  := sis.(sis_hyp);
    sis_pre  := fun ctx => sis_ok ctx sis;
      (* Compensate the fact that we remove the old value of [r] from [sis_sreg]. *)
    sis_sreg := fset Reg.eq r (Some sv) sis.(sis_sreg);
    sis_smem := sis.(sis_smem)
  |}.
Next Obligation.
  apply sis_ok_preserved.
Qed.

Lemma set_sreg_correct ctx dst sv sis (rs rs': regset) m
  (SIS : sem_sistate ctx sis rs m)
  (NEW : eval_sval ctx sv = Some rs' # dst)
  (OLD : forall r, r <> dst -> rs'#r = rs#r):
  sem_sistate ctx (set_sreg dst sv sis) rs' m.
Proof.
  apply sem_sis_ok in SIS as OK.
  case SIS as (PRE & MEM & REG); unfold sem_sistate; simpl.
  intuition.
  intros r' sv'; unfold fset; autodestruct; intros _; try_simplify_someHyps.
  intros; rewrite OLD; eauto.
Qed.

Lemma ok_set_sreg ctx r sv sis:
  sis_ok ctx (set_sreg r sv sis) <-> sis_ok ctx sis /\ alive (eval_sval ctx sv).
Proof.
  unfold set_sreg; split.
  - intros [OK SMEM SREG]; simpl in *; split; auto.
    apply SREG with (r:=r). apply fset_gs.
  - intros (OK & SVAL); pose proof (OK' := OK); case OK' as [PRE SMEM SREG].
    constructor; simpl; auto.
    intros r' sv'; unfold fset; autodestruct; try_simplify_someHyps.
Qed.

Lemma set_sreg_rel sis r sv:
  sis_rel sis (set_sreg r sv sis).
Proof. sis_rel_tac. Qed.

Lemma set_sreg_morph ctx r sv0 sv1 sis0 sis1
  (SIS_EQ : sistate_eq ctx sis0 sis1)
  (SV_EQ  : sval_equiv ctx sv0 sv1):
  sistate_eq ctx (set_sreg r sv0 sis0) (set_sreg r sv1 sis1).
Proof.
  constructor; try apply SIS_EQ.
  - erewrite !ok_set_sreg, SV_EQ, sis_ok_morph by eassumption.
    reflexivity.
  - intros r'; simpl; unfold fset.
    case Reg.eq as [|].
    + constructor; simpl; tauto.
    + apply SIS_EQ.
Qed.

Lemma set_sreg_total (sis : sistate) r sv
  (TOT : total_sreg sis):
  total_sreg (set_sreg r sv sis).
Proof.
  intro; unfold set_sreg, fset; simpl; autodestruct.
Qed.


Program Definition set_smem (sm:smem) (sis:sistate): sistate :=
  {|
    sis_hyp  := sis.(sis_hyp);
    sis_pre  := fun ctx => sis_ok ctx sis;
    sis_sreg := sis.(sis_sreg);
    sis_smem := sm
  |}.
Next Obligation.
  apply sis_ok_preserved.
Qed.

Lemma set_smem_correct ctx sm sis rs m m'
  (SIS : sem_sistate ctx sis rs m)
  (MEM : eval_smem ctx sm = Some m'):
  sem_sistate ctx (set_smem sm sis) rs m'.
Proof.
  apply sem_sis_ok in SIS as OK.
  case SIS as (_ & _ & REG).
  unfold sem_sistate; simpl; intuition.
Qed.

Lemma ok_set_smem ctx sm sis:
  sis_ok ctx (set_smem sm sis) <-> sis_ok ctx sis /\ alive (eval_smem ctx sm).
Proof.
  split; [intros SIS; split|intros (SIS & EMEM)]; pose proof (SIS' := SIS); destruct SIS';
  try assumption; try constructor; simpl in *; tauto.
Qed.

Lemma set_smem_rel sis sm:
  sis_rel sis (set_smem sm sis).
Proof. sis_rel_tac. Qed.


Program Definition add_pre (p : okpred) (sis : sistate): sistate :=
  {|
    sis_hyp  := sis.(sis_hyp);
    sis_pre  := fun ctx => sis.(sis_pre) ctx /\ p ctx;
    sis_sreg := sis.(sis_sreg);
    sis_smem := sis.(sis_smem)
  |}.
Next Obligation.
  rewrite !okpred_preserved; reflexivity.
Qed.

Lemma ok_add_pre ctx p sis:
  sis_ok ctx (add_pre p sis) <-> sis_ok ctx sis /\ `p ctx.
Proof.
  split; [intros []|intros [[] ?]]; simpl in *; intuition; constructor; simpl; auto.
Qed.

Lemma sem_sistate_add_pre ctx p sis rs m:
  sem_sistate ctx (add_pre p sis) rs m <->
  sem_sistate ctx sis rs m /\ `p ctx.
Proof.
  unfold sem_sistate; simpl; tauto.
Qed.

Lemma add_pre_rel sis p:
  sis_rel sis (add_pre p sis).
Proof. sis_rel_tac. Qed.

Lemma add_pre_morph ctx (p0 p1 : okpred) (sis0 sis1 : sistate)
  (PRE_EQ : `p0 ctx <-> `p1 ctx)
  (SIS_EQ : sistate_eq ctx sis0 sis1):
  sistate_eq ctx (add_pre p0 sis0) (add_pre p1 sis1).
Proof.
  constructor; try apply SIS_EQ.
  rewrite !ok_add_pre, PRE_EQ.
  apply EQ_SIS_OK in SIS_EQ as ->.
  tauto.
Qed.


Definition error_sis (sis : sistate) : sistate :=
  {|
    sis_hyp  := sis.(sis_hyp);
    sis_pre  := okConst False;
    sis_sreg := sis.(sis_sreg);
    sis_smem := sis.(sis_smem);
  |}.

Lemma error_sis_not_ok ctx sis:
  ~sis_ok ctx (error_sis sis).
Proof.
  intros [PRE _ _]. exact PRE.
Qed.

Lemma error_sis_rel sis:
  sis_rel sis (error_sis sis).
Proof. sis_rel_tac. Qed.

End SIS_OPERATIONS.

(** * Symbolic final states *)

(** outcome of a symbolic execution path *)

Record poutcome (istate : Type) := sout {
   _sis: istate;
   _sfv: sfval;
}.
Arguments sout {_}.
Arguments _sis [_].
Arguments _sfv [_].

Definition soutcome := poutcome sistate.

(** symbolic state *)

Definition sstate := {f : iblock_common_context -> soutcome
                     | forall pctx : simu_proof_context, f (bcctx1 pctx) = f (bcctx2 pctx)}.

Definition get_soutcome (ctx : iblock_common_context) (s : sstate) : soutcome :=
  let (f, _) := s in
  f ctx.

Lemma get_soutcome_preserved ctx s:
  get_soutcome (bcctx1 ctx) s = get_soutcome (bcctx2 ctx) s.
Proof.
  case s as [? P]. apply P.
Qed.

Definition abort_soutcome (sis : sistate) : soutcome := sout (abort_sis sis) (Sreturn None).
Program Definition abort_sstate (sis : sistate) : sstate := fun _ => abort_soutcome sis.
Definition error_soutcome (sis : sistate) : soutcome := sout (error_sis sis) (Sreturn None).
Program Definition error_sstate (sis : sistate) : sstate := fun _ => error_soutcome sis.

(** transition (t,cs) produced by a sstate in initial context ctx *)
Definition sem_sstate (ctx: iblock_function_context) stk t cs (ss : sstate) : Prop :=
  let (sis, sfv) := get_soutcome ctx ss in
  exists rs m,
    sem_sistate ctx sis rs m /\
    sem_sfval ctx stk sfv rs m t cs.

Lemma run_sem_sstate (ctx: iblock_function_context) (ss : sstate) sis sfv:
  get_soutcome ctx ss = sout sis sfv ->
  forall rs m stk cs t, 
  sem_sistate ctx sis rs m ->
  sem_sfval ctx stk sfv rs m t cs ->
  sem_sstate ctx stk t cs ss.
Proof.
  unfold sem_sstate; intros ->; eauto.
Qed.


(** Function to transform a list of reg into a list of symbolic values
   (i.e. the [list_sval] type). It may fail if the register does not evaluate correctly. *)
Fixpoint lmap_sv {A} (sreg: A -> option sval) (l: list A): option list_sval :=
  match l with
  | nil => Some (fSnil)
  | r::l' =>
     SOME sv <- sreg r IN 
     SOME lsv <- lmap_sv sreg l' IN
     Some (fScons sv lsv)
  end.

Lemma lmap_sv_eq {A} sreg (l : list A):
  lmap_sv sreg l = SOME lsv <- map_opt sreg l IN Some (lsv_of_list lsv).
Proof.
  induction l; simpl. reflexivity.
  rewrite IHl. repeat autodestruct.
Qed.
(** Function to transform a list of builtin args
    reg in a list of symbolic values builtin args, it may fail.
    We use it to traduce the BTL [list (builtin_arg reg)] into a [list (builtin_arg sval)] *)
Definition bamap_opt {A B}:
  (builtin_arg A -> option (builtin_arg B)) -> list (builtin_arg A) -> option (list (builtin_arg B)) :=
  map_opt.

Lemma eval_lmap_sv ctx sreg l rs lsv
  (MATCH : match_sreg ctx sreg rs)
  (LMAP   : lmap_sv sreg l = Some lsv):
  eval_list_sval ctx lsv = Some (rs ## l).
Proof.
  revert lsv LMAP; induction l as [|r l]; simpl; intro.
  - try_simplify_someHyps.
  - repeat (autodestruct; simpl; intro).
    try_simplify_someHyps; simpl; auto.
    intros; erewrite MATCH, IHl; eauto.
Qed.

Lemma eval_bamap_opt_iff [ctx sreg args rs m sargs]
  (MATCH : match_sreg ctx sreg rs)
  (BAMAP : bamap_opt (map_builtin_arg_opt sreg) args = Some sargs)
  vargs:
  eval_builtin_sargs ctx m sargs vargs <->
  eval_builtin_args (cge ctx) (fun r : reg => rs # r) (csp ctx) m args vargs.
Proof.
  revert sargs vargs BAMAP; unfold bamap_opt.
  induction args as [|a l]; simpl; do 2 intro.
  - try_simplify_someHyps; split; inversion 1; constructor.
  - repeat autodestruct; try_simplify_someHyps; intros.
    case vargs as [|v0 vs]. { split; inversion 1. }
    unfold eval_builtin_sargs, eval_builtin_args in *; rewrite !list_forall2_cons_iff.
    erewrite builtin_arg_opt_map_eval_iff; eauto.
    erewrite IHl by eauto.
    reflexivity.
Qed.

(** Symbolic execution of BTL blocks *)

Section SEXEC.

(** * Symbolic execution of final step *)

Definition sum_left_optmap {A B C} (f : A -> option B) (x : A + C): option (B + C) :=
  match x with
  | inl y => SOME r <- f y IN Some (inl r)
  | inr z => Some (inr z)
  end.

Definition sexec_final_sfv (i: final) (sreg: reg -> option  sval): option sfval := 
  match i with
  | Bgoto pc => Some (Sgoto pc)
  | Bcall sig ros args res pc => 
    SOME svos <- sum_left_optmap sreg ros IN
    SOME sargs <- lmap_sv sreg args IN
    Some (Scall sig svos sargs res pc)
  | Btailcall sig ros args =>
    SOME svos <- sum_left_optmap sreg ros IN
    SOME sargs <- lmap_sv sreg args IN
    Some (Stailcall sig svos sargs)
  | Bbuiltin ef args res pc =>
    SOME sargs <- bamap_opt (map_builtin_arg_opt sreg) args IN
    Some (Sbuiltin ef sargs res pc)
  | Breturn None => Some (Sreturn None)
  | Breturn (Some r) =>
    SOME sv <- sreg r IN
    Some (Sreturn (Some sv))
  | Bjumptable reg tbl =>
    SOME sv <- sreg reg IN
    Some (Sjumptable sv tbl)
  end.

Local Hint Constructors sem_sfval: core.

Lemma sexec_final_sfv_correct (ctx: iblock_function_context) stk i sis t rs m s sfv:
  sem_sistate ctx sis rs m ->
  final_step (cge ctx) stk (cf ctx) (csp ctx) rs m (ctx_bc ctx) i t s ->
  sexec_final_sfv i sis = Some sfv ->
  sem_sfval ctx stk sfv rs m t s.
Proof.
  intros (PRE&MEM&REG).
  destruct 1; subst; simpl; intros; intuition eauto;
  try_simplify_someHyps; repeat autodestruct; try_simplify_someHyps.
  + (* Bcall *) 
     intros; eapply exec_Scall; auto.
    - unfold sum_left_optmap in *; try_simplify_someHyps; repeat autodestruct; try_simplify_someHyps.
      intros; erewrite REG; eauto.
    - erewrite eval_lmap_sv; simpl; intuition eauto.
  + (* Btailcall *) intros. eapply exec_Stailcall; eauto.
    - unfold sum_left_optmap in *; try_simplify_someHyps; repeat autodestruct; try_simplify_someHyps.
      intros; erewrite REG; eauto.
    - erewrite eval_lmap_sv; simpl; intuition eauto.
  + (* Bbuiltin *) intros. eapply exec_Sbuiltin; eauto.
    eapply eval_bamap_opt_iff; eauto.
  + (* Bjumptable *) intros. eapply exec_Sjumptable; eauto.
    erewrite REG; eauto. congruence.
Qed.

Local Hint Constructors final_step: core.

Lemma sexec_final_sfv_exact (ctx: iblock_function_context) stk i sis t rs m s sfv:
  sem_sistate ctx sis rs m ->
  sexec_final_sfv i sis = Some sfv ->
  sem_sfval ctx stk sfv rs m t s
  -> final_step (cge ctx) stk (cf ctx) (csp ctx) rs m (ctx_bc ctx) i t s.
Proof.
  intros (PRE&MEM&REG) SEXEC LAST.
  destruct i; simpl in *; try_simplify_someHyps;
  repeat autodestruct; try_simplify_someHyps; intros; inv LAST; eauto.
  + (* Breturn Some *)
     erewrite REG in *; eauto. try_simplify_someHyps.
     intros; fold (regmap_optget (Some r) Vundef rs).
     eapply exec_Breturn; eauto.
  + (* Breturn None *)
    try_simplify_someHyps.
    intros; fold (regmap_optget None Vundef rs).
    eapply exec_Breturn; eauto.
  + (* Bcall *)
    erewrite eval_lmap_sv in *; simpl; eauto.
    try_simplify_someHyps.
    intros; eapply exec_Bcall; eauto.
    destruct fn; simpl in * |- *; try_simplify_someHyps.
    autodestruct. try_simplify_someHyps.
    intros; erewrite REG in *; eauto.
  + (* Btailcall *)
    erewrite eval_lmap_sv in *; simpl; eauto.
    try_simplify_someHyps.
    intros; eapply exec_Btailcall; eauto.
    destruct fn; simpl in * |- *; try_simplify_someHyps.
    autodestruct. try_simplify_someHyps.
    intros; erewrite REG in *; eauto.
  + (* Bbuiltin *)
    eapply exec_Bbuiltin; eauto.
    eapply eval_bamap_opt_iff; eauto.
  + (* Bjumptable *)
    eapply exec_Bjumptable; eauto.
    erewrite REG in *; try_simplify_someHyps.
Qed.

(** * symbolic execution of basic instructions *)

(* The property the symbolic execution of basic instructions must satisfy:
   correctness + exactness *)
Definition istep_correct ctx (sem0 : regset -> mem -> Prop) (sis1 : sistate) : Prop :=
  (* `sis1.(sis_hyp) ctx -> -- We could add this condition *)
  (forall rs1 m1, sem0 rs1 m1 -> sem_sistate ctx sis1 rs1 m1) /\
  (sis_ok ctx sis1 -> exists rs1 m1, sem0 rs1 m1).

(* Op *)

Program Definition adp_op_okpred (op : operation) (sargs : list_sval) (iinfo : inst_info) : okpred :=
  fun ctx =>
    ex_Some (eval_list_sval ctx sargs) (fun args =>
    adp_op (cge ctx) (csp ctx) (cm0 ctx) op args iinfo).
Next Obligation.
  rewrite list_sval_eval_preserved.
  setoid_rewrite ex_Some_iff.
  setoid_rewrite adp_op_preserved at 1. reflexivity.
  apply (sge_match pctx).
Qed.

Lemma adp_op_okpred_correct ctx sis rs m op args sargs iinfo
  (SIS  : sem_sistate ctx sis rs m) (* for [valid_pointer_preserv] *)
  (ARGS : eval_list_sval ctx sargs = Some rs##args):
  proj1_sig (adp_op_okpred op sargs iinfo) ctx <->
  adp_op (cge ctx) (csp ctx) m op rs##args iinfo.
Proof.
  case SIS as (_ & MEM & _); simpl.
  rewrite ARGS; simpl.
  apply adp_op_valid_pointer_eq; eauto.
Qed.

Definition sexec_op op args dst iinfo (sis: sistate): option sistate :=
   SOME args <- lmap_sv sis args IN
   Some (set_sreg dst (fSop op args) (add_pre (adp_op_okpred op args iinfo) sis)).

Lemma sexec_op_correct ctx op args dst iinfo sis rs m sis1
  (SIS : sem_sistate ctx sis rs m):
  sexec_op op args dst iinfo sis = Some sis1 ->
  istep_correct ctx
    (fun rs1 m1 => iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m
                          (Bop op args dst iinfo) rs1 m1 None)
    sis1.
Proof.
  pose proof (SIS' := SIS); case SIS' as (_ & EMEM & EREG).
  unfold sexec_op.
  destruct lmap_sv as [sargs|] eqn:ARGS; [injection 1 as <-|discriminate 1].
  eapply eval_lmap_sv in ARGS; eauto.
  set (sis1 := add_pre _ sis).
  set (sis2 := set_sreg _ _ sis1).
  assert (ESV : eval_sval ctx (fSop op sargs) = eval_operation (cge ctx) (csp ctx) op rs##args m). {
    simpl; rewrite ARGS.
    apply op_valid_pointer_eq; eauto.
  }
  split.
  - inversion 1; subst.
    assert (sem_sistate ctx sis1 rs m1). {
      apply sem_sistate_add_pre.
      rewrite adp_op_okpred_correct; eauto.
    }
    eapply set_sreg_correct; eauto.
    + erewrite PMap.gss, ESV; auto.
    + intro. apply PMap.gso.
  - unfold sis2, sis1.
    rewrite ok_set_sreg, ok_add_pre, adp_op_okpred_correct, ESV; eauto.
    intros ((_ & ADP) & OP).
    apply elim_alive in OP as (res & OP).
    do 3 econstructor; eauto.
Qed.

Lemma sexec_op_rel op args dst iinfo sis sis1:
  sexec_op op args dst iinfo sis = Some sis1 ->
  sis_rel sis sis1.
Proof.
  unfold sexec_op; repeat autodestruct; try_simplify_someHyps; intros.
  rewrite <- set_sreg_rel, <- add_pre_rel.
  reflexivity.
Qed.

(* Load *)

Definition sexec_load trap chunk addr args dst iinfo (sis: sistate): option sistate :=
   SOME args <- lmap_sv sis args IN
   Some (set_sreg dst (root_apply (Rload trap chunk addr iinfo.(addr_aval)) args sis.(sis_smem)) sis).

Lemma eval_mayundef_opt_iff ctx okc U sv v
  (OK : if_Some okc (eval_okclause ctx) <-> U (ctx_bc ctx)):
  eval_sval ctx (fSmayUndef_opt okc sv) = Some v <->
  ex_Some (eval_sval ctx sv) (fun v0 => may_undef_prop U v0 (Some (ctx_bc ctx)) v).
Proof.
  destruct okc as [okc|]; simpl in *;
    (destruct eval_sval; simpl;
     [ etransitivity; [split; [injection 1 as E; exact E | intros <-; reflexivity] |]
     | split; first [tauto | congruence]]).
  - case (eval_okclauseb_spec ctx okc) as [E|E]; rewrite OK in E.
    + split; [intros ->; constructor; auto | inversion 1; tauto].
    + split.
      * intros <-; constructor; auto.
      * inversion 1; tauto.
  - pose proof (E := proj1 OK Logic.I).
    split; [intros ->; constructor; auto | inversion 1; tauto].
Qed.

Lemma root_apply_load_correct ctx rs m trap chunk addr args iinfo sargs sm v
  (ARGS : eval_list_sval ctx sargs = Some rs##args)
  (MEM : eval_smem ctx sm = Some m):
  let U := fun bc => udp_load (cge ctx) bc (csp ctx) addr rs##args iinfo in
  eval_sval ctx (root_apply (Rload trap chunk addr iinfo.(addr_aval)) sargs sm) = Some v <->
  exists v0,
    has_loaded (cge ctx) (csp ctx) rs m chunk addr args v0 trap /\
    may_undef_prop U v0 (Some (ctx_bc ctx)) v.
Proof.
  intro; simpl.
  rewrite eval_mayundef_opt_iff with (U := U); unfold U;
  cycle 1.
  - unfold udp_load.
    destruct addr_aval; simpl. 2:reflexivity.
    rewrite ARGS. reflexivity.
  - simpl.
    rewrite ARGS, MEM.
    split.
    + case trap; unfold ex_Some; repeat (autodestruct; simpl; intro; try tauto);
      (intro UDP; eexists; split; [|exact UDP]);
      solve [ eapply has_loaded_normal; eauto
            | eapply has_loaded_default; eauto; intros; congruence ].
    + intros (? & HLOAD & UDP).
      inv HLOAD.
      * rewrite EVAL, LOAD. autodestruct.
      * do 2 autodestruct. rewrite LOAD; congruence.
Qed.

Local Opaque root_apply.

Lemma sexec_load_correct ctx trap chk addr args dst iinfo sis rs m sis1
  (SIS : sem_sistate ctx sis rs m):
  sexec_load trap chk addr args dst iinfo sis = Some sis1 ->
  istep_correct ctx
    (fun rs1 m1 => iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m
                          (Bload trap chk addr args dst iinfo) rs1 m1 None)
    sis1.
Proof.
  pose proof (SIS' := SIS); case SIS' as (_ & EMEM & EREG).
  unfold sexec_load.
  destruct lmap_sv as [sargs|] eqn:ARGS; [injection 1 as <-|discriminate 1].
  eapply eval_lmap_sv in ARGS; eauto.
  split.
  - inversion 1; subst.
    eapply set_sreg_correct; eauto.
    + rewrite PMap.gss.
      rewrite root_apply_load_correct; eauto.
    + intro; apply PMap.gso.
  - rewrite ok_set_sreg.
    intros (_ & LOAD).
    apply elim_alive in LOAD as (res & LOAD).
    eapply root_apply_load_correct in LOAD as (? & ? & ?); eauto.
    do 3 econstructor; eauto.
Qed.

Local Transparent root_apply.

Lemma sexec_load_rel trap chk addr args dst iinfo sis sis1:
  sexec_load trap chk addr args dst iinfo sis = Some sis1 ->
  sis_rel sis sis1.
Proof.
  unfold sexec_load; repeat autodestruct; try_simplify_someHyps; intros.
  apply set_sreg_rel.
Qed.

(* Store *)

Definition sexec_store chunk addr args src iinfo (sis: sistate): option sistate :=
   SOME args <- lmap_sv sis args IN
   SOME src  <- sis src IN
   Some (set_smem (fSstore sis.(sis_smem) chunk addr args (store_info_of_iinfo iinfo) src) sis).

Lemma sexec_store_correct ctx chk addr args src iinfo sis rs m sis1
  (SIS : sem_sistate ctx sis rs m):
  sexec_store chk addr args src iinfo sis = Some sis1 ->
  istep_correct ctx
    (fun rs1 m1 => iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m
                          (Bstore chk addr args src iinfo) rs1 m1 None)
    sis1.
Proof.
  pose proof (SIS' := SIS); case SIS' as (_ & EMEM & EREG).
  unfold sexec_store.
  destruct lmap_sv   as [sargs|] eqn:ARGS; [|discriminate 1].
  destruct (sis src) as [ssrc |] eqn:SRC;  [injection 1 as <-|discriminate 1].
  eapply eval_lmap_sv in ARGS; eauto.
  eapply EREG in SRC.
  set (sm := fSstore _ _ _ _ _ _).
  assert (ESV : forall m1,
      eval_smem ctx sm = Some m1 <->
      ex_Some (eval_addressing (cge ctx) (csp ctx) addr rs##args) (fun a =>
        adp_store (cge ctx) (ctx_bc ctx) (csp ctx) addr rs##args iinfo /\
        Mem.storev chk m a rs#src = Some m1)). {
    intro; unfold sm, adp_store, adp_addr_match; simpl.
    rewrite ARGS, EMEM, SRC; autodestruct; simpl. 2:solve [intuition].
    case if_Some_dec; intuition.
  }
  setoid_rewrite ex_Some_iff in ESV.
  split.
  - inversion 1; subst; simpl in *.
    eapply set_smem_correct; eauto.
    apply ESV; eauto.
  - rewrite ok_set_smem.
    intros (_ & STORE).
    apply elim_alive in STORE as (m1 & STORE).
    apply ESV in STORE as (? & ? & ? & ?).
    do 3 econstructor; eauto.
Qed.

Lemma sexec_store_rel chk addr args src iinfo sis sis1:
  sexec_store chk addr args src iinfo sis = Some sis1 ->
  sis_rel sis sis1.
Proof.
  unfold sexec_store; repeat autodestruct; try_simplify_someHyps; intros.
  apply set_smem_rel.
Qed.

(* Condition *)

Program Definition adp_cond_okpred (cond : condition) (sargs : list_sval) (iinfo : inst_info) : okpred :=
  fun ctx =>
    ex_Some (eval_list_sval ctx sargs) (fun args =>
    adp_cond (cm0 ctx) cond args iinfo).
Next Obligation.
  rewrite list_sval_eval_preserved. reflexivity.
Qed.

Lemma adp_cond_okpred_correct ctx sis rs m cond sargs vargs iinfo
  (SIS: sem_sistate ctx sis rs m)
  (ARGS: eval_list_sval ctx sargs = Some vargs):
  proj1_sig (adp_cond_okpred cond sargs iinfo) ctx <->
  adp_cond m cond vargs iinfo.
Proof.
  case SIS as (_ & MEM & REG); simpl.
  rewrite ARGS; simpl.
  apply adp_cond_valid_pointer_eq; eauto.
Qed.

Lemma eval_scondition_eq ctx cond vargs sis rs m lsv
  (SIS : sem_sistate ctx sis rs m)
  (ARGS: eval_list_sval ctx lsv = Some vargs)
  :eval_scondition ctx cond lsv = eval_condition cond vargs m.
Proof.
  destruct SIS as (_&MEM&_); unfold eval_scondition; simpl.
  rewrite ARGS.
  eapply cond_valid_pointer_eq; eauto.
Qed.

(** Model of Symbolic Execution with Continuation Passing Style 

Parameter [k] is the continuation, i.e. the [sstate] construction that will be applied in
each execution branch.
Its input parameter is the symbolic internal state of the branch.

*)
Notation "'STBIND' X 'IN' S <- A 'IN' B" :=
  (match A with Some X => B | None => abort_sstate S end)
  (at level 200, X name, S at level 100, A at level 100, B at level 200)
  : option_monad_scope.

Program Definition sstate_final (sis : sistate) (sfv : sfval) : sstate :=
  fun _ => sout sis sfv.

Definition sstate_cond_f (cond : condition) (args : list_sval)
  (sis : sistate) (ifso : sstate) (ifnot : sstate) ctx : soutcome :=
  match eval_scondition ctx cond args with
  | Some b => if b then get_soutcome ctx ifso else get_soutcome ctx ifnot
  | None   => error_soutcome sis
  end.

Program Definition sstate_cond cond args sis ifso ifnot : sstate :=
  Eval unfold sstate_cond_f in sstate_cond_f cond args sis ifso ifnot.
Next Obligation.
  unfold sstate_cond_f.
  rewrite !get_soutcome_preserved, eval_scondition_preserved.
  reflexivity.
Qed.

Fixpoint sexec_rec ib (sis:sistate) (k: sistate -> sstate): sstate := 
  match ib with
  | BF fin _ =>
    STBIND sfv IN sis <- sexec_final_sfv fin sis IN
    sstate_final sis sfv
  (** basic instructions *)
  | Bnop _ => k sis
  | Bop op args res iinfo => 
     STBIND sis' IN sis <- sexec_op op args res iinfo sis IN
     k sis'
  | Bload trap chunk addr args dst iinfo => 
     STBIND sis' IN sis <- sexec_load trap chunk addr args dst iinfo sis IN
     k sis'
  | Bstore chunk addr args src iinfo => 
     STBIND sis' IN sis <- sexec_store chunk addr args src iinfo sis IN
     k sis'
  (** composed instructions *)
  | Bseq ib1 ib2 =>
      sexec_rec ib1 sis (fun sis2 => sexec_rec ib2 sis2 k) 
  | Bcond cond args ifso ifnot iinfo =>
      STBIND args IN sis <- lmap_sv sis args IN
      let sis'  := add_pre (adp_cond_okpred cond args iinfo) sis in
      let ifso  := sexec_rec ifso  sis' k in
      let ifnot := sexec_rec ifnot sis' k in
      sstate_cond cond args sis' ifso ifnot
  end
  .

Definition sexec ib sinit := sexec_rec ib sinit error_sstate.

Lemma sstate_cond_rel ctx cond sargs sis ifso ifnot sisf sfv
  (K  : forall (b : bool), get_soutcome ctx (if b then ifso else ifnot) = sout sisf sfv ->
                           sis_rel sis sisf)
  (SE : get_soutcome ctx (sstate_cond cond sargs sis ifso ifnot) = sout sisf sfv):
  sis_rel sis sisf.
Proof.
  revert SE; simpl.
  case eval_scondition as [b|].
  - specialize (K b); destruct b; exact K.
  - injection 1 as <-. apply error_sis_rel.
Qed.

Lemma sexec_rec_rel ctx ib sis k sisf sfv
  (K  : forall sis1, get_soutcome ctx (k sis1) = sout sisf sfv -> sis_rel sis1 sisf)
  (SE : get_soutcome ctx (sexec_rec ib sis k) = sout sisf sfv):
  sis_rel sis sisf.
Proof.
  revert sis k K SE; induction ib; do 3 intro; simpl;
  repeat autodestruct; try_simplify_someHyps; intros;
  try (injection SE as ?; subst; auto using abort_sis_rel).
  - reflexivity.
  - apply sexec_op_rel    in EQ as ->; auto.
  - apply sexec_load_rel  in EQ as ->; auto.
  - apply sexec_store_rel in EQ as ->; auto.
  - eapply IHib1. 2:exact SE.
    intros. eapply IHib2; eauto.
  - apply sstate_cond_rel in SE as <-.
    + apply add_pre_rel.
    + intros [|]; [apply IHib1|apply IHib2]; apply K.
Qed.

Lemma sexec_rel ctx ib sis sisf sfv:
  get_soutcome ctx (sexec ib sis) = sout sisf sfv ->
  sis_rel sis sisf.
Proof.
  apply sexec_rec_rel.
  injection 1 as <-. apply error_sis_rel.
Qed.

Lemma sexec_rec_total_sreg ctx ib (sis : sistate) k sisf sfv
  (K   : forall (sis1 : sistate), total_sreg sis1 -> get_soutcome ctx (k sis1) = sout sisf sfv -> total_sreg sisf)
  (TOT : total_sreg sis)
  (SE  : get_soutcome ctx (sexec_rec ib sis k) = sout sisf sfv):
  total_sreg sisf.
Proof.
  revert sis TOT k K SE; induction ib; do 4 intro;
  simpl; unfold sexec_op, sexec_load, sexec_store;
  repeat (autodestruct; intro);
  try solve [ injection 1 as <- <-; apply TOT
            | apply K; try apply set_sreg_total; apply TOT ].
  - apply IHib1; auto.
    do 2 intro; apply IHib2; auto.
  - simpl.
    case eval_scondition as [[|]|].
    + apply IHib1; auto.
    + apply IHib2; auto.
    + injection 1 as <- <-; apply TOT.
Qed.

Lemma sexec_total_sreg ctx ib (sis : sistate) sisf sfv
  (TOT : total_sreg sis)
  (SE  : get_soutcome ctx (sexec ib sis) = sout sisf sfv):
  total_sreg sisf.
Proof.
  eapply sexec_rec_total_sreg; eauto.
  injection 2 as <- <-; assumption.
Qed.

Section SEXEC_CORRECT. 
  Variables (ctx : iblock_function_context) (sisf : sistate) (sfv : sfval).

  Hypothesis HYPF : `sisf.(sis_hyp) ctx.

  Definition sfv_equiv rsf mf fin : Prop :=
    forall stk t sf,
      sem_sfval ctx stk sfv rsf mf t sf <->
      final_step (cge ctx) stk (cf ctx) (csp ctx) rsf mf (ctx_bc ctx) fin t sf.

  Lemma sisf_not_abort sis
    (SOK : sis_ok ctx sis):
    ~get_soutcome ctx (abort_sstate sis) = sout sisf sfv.
  Proof.
    injection 1 as SISF. rewrite <- SISF in HYPF. apply HYPF; auto.
  Qed.

  Local Ltac abort_absurd :=
    solve [intros; exfalso; eapply sisf_not_abort; eauto using sem_sis_ok].

  Local Ltac autodestruct_STBIND :=
    autodestruct; try abort_absurd.

  Definition step_correct (sem : regset -> mem -> final -> Prop) : Prop :=
    (forall rsf mf fin, sem rsf mf fin -> sem_sistate ctx sisf rsf mf /\ sfv_equiv rsf mf fin) /\
    (sis_ok ctx sisf -> exists rsf mf fin, sem rsf mf fin).

  Lemma step_correct_intro_under (H : Prop) (sem : regset -> mem -> final -> Prop)
    (H0 : forall rsf mf fin, sem rsf mf fin -> H)
    (H1 : sis_ok ctx sisf -> H)
    (C : H -> step_correct sem):
    step_correct sem.
  Proof.
    split; intros; apply C; auto.
    eapply H0; eauto.
  Qed.

  Definition sexec_specP (sem : regset -> mem -> final -> Prop) sis rs m : Prop :=
    forall (SIS: sem_sistate ctx sis rs m),
    step_correct sem.

  Lemma step_correct_rew_sem sem0 sem1
    (H: forall rsf mf fin, sem1 rsf mf fin <-> sem0 rsf mf fin):
    step_correct sem0 ->
    step_correct sem1.
  Proof.
    unfold step_correct; setoid_rewrite H. auto.
  Qed.

  Lemma istep_correct_elim_exact sem0 sis1
    (E  : istep_correct ctx sem0 sis1)
    (HY : `sis1.(sis_hyp) ctx)
    (OK : sis_ok ctx sis1) :
    exists rs1 m1, sem0 rs1 m1 /\ sem_sistate ctx sis1 rs1 m1.
  Proof.
    case E as (E0 & E1); auto.
    case (E1 OK) as (rs1 & m1 & ?).
    eauto.
  Qed.

  Lemma sexec_specP_istep istep sis1 k_sem
    (IE : istep_correct ctx istep sis1)
    (KS : sis_rel sis1 sisf)
    (KE : forall (rs1 : regset) (m1 : mem), sexec_specP (k_sem rs1 m1) sis1 rs1 m1):
    step_correct (fun (rsf : regset) (mf : mem) (fin : final) =>
      exists (rs1 : regset) (m1 : mem),
        istep rs1 m1 /\ k_sem rs1 m1 rsf mf fin).
  Proof.
    assert (HY: `sis1.(sis_hyp) ctx) by (apply KS; auto).
    assert (OK: sis_ok ctx sisf -> sis_ok ctx sis1) by (intro; apply KS; auto).
    split.
    + intros rsf mf fin (rs1 & m1 & ISTEP & KSTEP).
      apply IE in ISTEP as SIS1; auto.
      apply (KE _ _ SIS1); assumption.
    + intros SF.
      apply istep_correct_elim_exact in IE as (rs1 & m1 & ISTEP & SIS1); auto.
      case (KE rs1 m1) as (_ & (rsf & mf & fin & ?)); eauto.
      exists rsf, mf, fin, rs1, m1; tauto.
  Qed.

  Definition sem_cont (sem : regset -> mem -> option final -> Prop)
                      (k : regset -> mem -> regset -> mem -> final -> Prop)
                      (rsf : regset) (mf : mem) (fin : final) : Prop :=
    sem rsf mf (Some fin) \/ (exists rs m, sem rs m None /\ k rs m rsf mf fin).

  Lemma sem_cont_only_right (sem : regset -> mem -> option final -> Prop) k rs2 m2 fin
    (H : sem rs2 m2 (Some fin) -> False):
    sem_cont sem k rs2 m2 fin <-> (exists rs m, sem rs m None /\ k rs m rs2 m2 fin).
  Proof.
    unfold sem_cont; tauto.
  Qed.

  Lemma sem_cont_morph sem0 sem1 k rsf mf fin
    (H : forall rs m fin, sem0 rs m fin <-> sem1 rs m fin):
    sem_cont sem0 k rsf mf fin <-> sem_cont sem1 k rsf mf fin.
  Proof.
    unfold sem_cont; setoid_rewrite H; reflexivity.
  Qed.

  Lemma sem_cont_seq ge sp bc rs m ib1 ib2 k_sem rsf mf fin:
    let istep := iblock_istep ge sp bc in
    sem_cont (istep rs m (Bseq ib1 ib2)) k_sem rsf mf fin <->
    sem_cont (istep rs m ib1) (fun rs1 m1 => sem_cont (istep rs1 m1 ib2) k_sem) rsf mf fin.
  Proof.
    intro; unfold sem_cont.
    split.
    + intros [IB|(? & ? & IB & ?)]; inversion IB; subst;
      repeat (solve [left; auto] || right; repeat esplit; eauto).
    + intros [|(? & ? & ? & [|(? & ? & ? & ?)])];
      solve [(left + (right; repeat esplit; eauto)); econstructor; eauto].
  Qed.

  Theorem sexec_rec_correct ib:
    forall (k : sistate -> sstate) k_sem sis rs m
    (K : forall sis1 (GET : get_soutcome ctx (k sis1) = sout sisf sfv) rs1 m1,
                sexec_specP (k_sem rs1 m1) sis1 rs1 m1)
    (K_REL: forall sis1, get_soutcome ctx (k sis1) = sout sisf sfv -> sis_rel sis1 sisf)
    (GET : get_soutcome ctx (sexec_rec ib sis k) = sout sisf sfv),
    let m_sem := sem_cont (iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m ib) k_sem in
    sexec_specP m_sem sis rs m.
  Proof.
    induction ib; intros; unfold sexec_specP; intro SIS; revert GET; simpl.
 
    - (* BF *)
      autodestruct_STBIND.
      injection 2 as ?; subst sis s.
      apply (step_correct_rew_sem (fun rsf mf fin => fin = fi /\ rsf = rs /\ mf = m)). {
        split.
        - intros [IB|(? & ? & IB & _)]; inversion IB; tauto.
        - intros (? & ? & ?); subst. left; constructor.
      }
      unfold step_correct.
      split.
      + intros ? ? ? (? & ? & ?); subst.
        split; auto.
        intros stk t sf.
        split; intro.
        * eapply sexec_final_sfv_exact; eauto.
        * eapply sexec_final_sfv_correct; eauto.
      + repeat esplit.

    - (* Bnop *)
      intro GET.
      apply (step_correct_rew_sem (k_sem rs m)). {
        split.
        - intros [IB|(? & ? & IB & ?)]; inversion IB; subst; tauto.
        - eright; repeat econstructor; assumption.
      }
      exact (K _ GET _ _ SIS).
    - (* Bop *)
      autodestruct_STBIND.
      intros OP GET.
      eapply sexec_op_correct in OP; eauto.
      eapply step_correct_rew_sem. { intros; apply sem_cont_only_right; inversion 1. }
      eapply sexec_specP_istep; eauto.
    - (* Bload *)
      autodestruct_STBIND.
      intros LOAD GET.
      eapply sexec_load_correct in LOAD; eauto.
      eapply step_correct_rew_sem. { intros; apply sem_cont_only_right; inversion 1. }
      eapply sexec_specP_istep; eauto.
    - (* Bstore *)
      autodestruct_STBIND.
      intros STORE GET.
      eapply sexec_store_correct in STORE; eauto.
      eapply step_correct_rew_sem. { intros; apply sem_cont_only_right; inversion 1. }
      eapply sexec_specP_istep; eauto.

    - (* Bseq *)
      intro GET.
      eapply IHib1 in GET as IH; cycle 1.
      { intros. eapply IHib2; eassumption. }
      { intros ? GET2. apply sexec_rec_rel in GET2; auto. }
      eapply step_correct_rew_sem. 2:apply IH; eassumption.
      intros; apply sem_cont_seq.

    - (* Bcond *)
      case lmap_sv as [sargs|] eqn:ARGS. 2:abort_absurd.
      set (sis1 := add_pre _ sis).
      intro GET.
      eapply eval_lmap_sv in ARGS. 2:apply SIS.
      apply sstate_cond_rel in GET as RL.
        2:{ intros [|]; apply sexec_rec_rel; apply K_REL. }
      simpl in GET.
      erewrite eval_scondition_eq in GET; eauto.

      apply (step_correct_intro_under
              (exists b, eval_condition cond rs##args m = Some b /\
                         adp_cond m cond rs##args iinfo)).
      { intros ? ? ? [IB|(? & ? & IB & ?)]; inversion IB; subst; eauto. }
      { intro SOKF. destruct eval_condition as [b|].
        - eexists; split. reflexivity.
          eapply SRL_OK in RL as SOK2. 2:eauto.
          apply ok_add_pre in SOK2 as (_ & SOK2).
          eapply adp_cond_okpred_correct in SOK2; eauto.
        - exfalso.
          injection GET as <-.
          apply error_sis_not_ok in SOKF as []. }

      intros (b & EVAL & ADP). rewrite EVAL in GET.
      assert (SIS1 : sem_sistate ctx sis1 rs m). {
        apply sem_sistate_add_pre; split; auto.
        eapply adp_cond_okpred_correct; eauto.
      }
      eapply (step_correct_rew_sem _). {
        intros.
        eapply sem_cont_morph
          with (sem1 := iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m
                                     (if b then ib1 else ib2)).
        intros; split.
        - inversion 1; subst.
          assert (b0 = b) by congruence; subst.
          assumption.
        - econstructor; eauto.
      }
      destruct b; [eapply IHib1 | eapply IHib2]; eauto.
  Qed.
  
  Corollary sexec_correct0 ib sis rs m
    (GET : get_soutcome ctx (sexec ib sis) = sout sisf sfv):
    let m_sem := fun rs1 m1 fin =>
      iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) rs m ib rs1 m1 (Some fin) in
    sexec_specP m_sem sis rs m.
  Proof.
    eapply sexec_rec_correct with (k_sem := fun _ _ _ _ _ => False) in GET.
      2,3:unfold sexec_specP, step_correct; injection 1 as <- <-.
    - intros m_sem SIS.
      eapply step_correct_rew_sem. 2:apply (GET SIS).
      intros; unfold m_sem, sem_cont.
      intuition. case H0 as (_ & _ & _ & []).
    - split.
      + tauto.
      + intros [[]].
    - apply error_sis_rel.
  Qed.

End SEXEC_CORRECT.

(** NB: each concrete execution can be executed on the symbolic state (produced from [sexec]) 
    (sexec is a correct over-approximation)
*)
Theorem sexec_correct (ctx: iblock_function_context) sinit ri mi ib rf mf fin sisf sfv
  (SE    : get_soutcome ctx (sexec ib sinit) = sout sisf sfv)
  (HYP   : `sisf.(sis_hyp) ctx)
  (ISTEP : iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) ri mi ib rf mf (Some fin))
  (SIS   : sem_sistate ctx sinit ri mi):
  sem_sistate ctx sisf rf mf /\
  sfv_equiv ctx sfv rf mf fin.
Proof.
  ecase sexec_correct0 as (? & _); eauto.
Qed.

(** NB: each execution of a symbolic state (produced from [sexec]) represents a concrete execution
  (sexec is exact).
*)
Theorem sexec_exact (ctx:iblock_function_context) ri mi ib sinit sisf sfv
  (SE  : get_soutcome ctx (sexec ib sinit) = sout sisf sfv)
  (HYP : `sisf.(sis_hyp) ctx)
  (SIS : sem_sistate ctx sinit ri mi)
  (OKF : sis_ok ctx sisf):
  exists rf mf fin,
    iblock_istep (cge ctx) (csp ctx) (Some (ctx_bc ctx)) ri mi ib rf mf (Some fin) /\
    sem_sistate ctx sisf rf mf /\
    sfv_equiv ctx sfv rf mf fin.
Proof.
  ecase sexec_correct0 as (_ & (rf & mf & fin & ISTEP)); eauto.
  exists rf, mf, fin; split; auto.
  eapply sexec_correct; eauto.
Qed.

End SEXEC.

(** * Simulation properties on internal states *)

Inductive svident_simu ctx: (sval + ident) -> (sval + ident) -> Prop :=
  | Sleft_simu sv1 sv2
      (SIMU: sval_equiv ctx sv1 sv2)
      :svident_simu ctx (inl sv1) (inl sv2)
  | Sright_simu id1 id2
      (IDSIMU: id1 = id2)
      :svident_simu ctx (inr id1) (inr id2)
  .

Definition bargs_simu ctx (args1 args2: list (builtin_arg sval)): Prop :=
  eval_list_builtin_sval ctx args1 = eval_list_builtin_sval ctx args2.

Inductive sfv_simu ctx: sfval -> sfval -> Prop :=
  | Sgoto_simu pc: sfv_simu ctx (Sgoto pc) (Sgoto pc)
  | Scall_simu sig ros1 ros2 args1 args2 r pc
      (SVID: svident_simu ctx ros1 ros2)
      (ARGS: eval_list_sval ctx args1 = eval_list_sval ctx args2)
      :sfv_simu ctx (Scall sig ros1 args1 r pc) (Scall sig ros2 args2 r pc)
  | Stailcall_simu sig ros1 ros2 args1 args2
      (SVID: svident_simu ctx ros1 ros2)
      (ARGS: eval_list_sval ctx args1 = eval_list_sval ctx args2)
      :sfv_simu ctx (Stailcall sig ros1 args1) (Stailcall sig ros2 args2)
  | Sbuiltin_simu ef lba1 lba2 br pc
      (BARGS: bargs_simu ctx lba1 lba2)
      :sfv_simu ctx (Sbuiltin ef lba1 br pc) (Sbuiltin ef lba2 br pc)
  | Sjumptable_simu sv1 sv2 lpc
      (VAL: eval_sval ctx sv1 = eval_sval ctx sv2)
      :sfv_simu ctx (Sjumptable sv1 lpc) (Sjumptable sv2 lpc)
  | simu_Sreturn osv1 osv2
      (OPT:optsv_simu ctx osv1 osv2)
      :sfv_simu ctx (Sreturn osv1) (Sreturn osv2)
.

(* sis2 simulates sis1 *)
Definition sistate_simu ctx (sis1 sis2:sistate): Prop :=
  forall rs m,
    sem_sistate ctx sis2 rs m ->
    sem_sistate ctx sis1 rs m.


(** Builder for the target initial state (with invariant tree in [sreg] *)

(** * Applying symbolic invariants *)

(** Substitutions in parallel symbolic invariants 

- Parameter [substm] is the new symbolic memory.
- Parameter [subst] represent the new symbolic registers.

We apply it only on a source sistate: [subst] should never return [None].

Below, we enforce here a [sval] result (instead of an [option sval]) to simplify proofs.

*)

Fixpoint sv_subst (substm : smem) (subst : reg -> option sval) (sv: sval): sval :=
  let sv_subst       := sv_subst       substm subst in
  let lsv_subst      := lsv_subst      substm subst in
  let sm_subst       := sm_subst       substm subst in
  let okclause_subst := okclause_subst substm subst in 
  match sv with
  | Sinput r _ => 
      match subst r with 
      | Some sv' => sv' 
      | None => fSinput r
      end
  | Sop op lsv _ =>
     let lsv' := lsv_subst lsv in
     fSop op lsv'
  | Sfoldr op lsv sv0 _ => 
     let lsv' := lsv_subst lsv in
     let sv0' := sv_subst  sv0 in
     fSfoldr op lsv' sv0'
  | Sload sm trap chunk addr lsv _ =>
     let sm'  := sm_subst  sm  in
     let lsv' := lsv_subst lsv in
     fSload sm' trap chunk addr lsv'
  | SmayUndef cond sv _ =>
     let cond' := okclause_subst  cond in
     let sv'   := sv_subst         sv  in
     fSmayUndef cond' sv'
  end
with lsv_subst substm subst (lsv0: list_sval): list_sval :=
  match lsv0 with
  | Snil _ => fSnil
  | Scons sv lsv _ => 
    let sv'  := sv_subst  substm subst  sv  in
    let lsv' := lsv_subst substm subst  lsv in
    fScons sv' lsv'
  end
with sm_subst substm subst (sm0: smem): smem :=
  match sm0 with
  | Sinit _ => substm
  | Sstore sm chunk addr lsv sinfo sv _ =>
     let sm'  := sm_subst  substm subst sm  in
     let lsv' := lsv_subst substm subst lsv in
     let sv'  := sv_subst  substm subst sv  in
     fSstore sm' chunk addr lsv' sinfo sv'
  end
with okclause_subst substm subst ok : okclause :=
  let sv_subst  := sv_subst  substm subst in
  let lsv_subst := lsv_subst substm subst in
  match ok with
  | OKfalse hid =>
      OKfalse hid
  | OKalive sv hid =>
      let sv' := sv_subst sv in
      OKalive sv' hid
  | OKpromotableOp op prom lsv hid =>
      let lsv' := lsv_subst lsv in
      OKpromotableOp op prom lsv' hid
  | OKpromotableCond cond prom lsv hid =>
      let lsv' := lsv_subst lsv in
      OKpromotableCond cond prom lsv' hid
  | OKaddrMatch addr lsv av hid =>
      let lsv' := lsv_subst lsv in
      OKaddrMatch addr lsv' av hid
  | OKloadRange chk addr lsv hid =>
      let lsv' := lsv_subst lsv in
      OKloadRange chk addr lsv' hid
  end.

Definition subst_ctx (rs : regset) (m : mem) (ctx : iblock_common_context) : iblock_common_context :=
  Bcctx (cge ctx) (csp ctx) rs (m, ctx_bc ctx).

Definition subst_pctx (rs : regset) (m : mem) (pctx : simu_proof_context) : simu_proof_context :=
  Sctx (sge1 pctx) (sge2 pctx) (sge_match pctx) (ssp pctx) rs (m, snd (smbc pctx)).

Lemma subst_pctx_ctx rs m pctx:
  bcctx1 (subst_pctx rs m pctx) = subst_ctx rs m (bcctx1 pctx) /\
  bcctx2 (subst_pctx rs m pctx) = subst_ctx rs m (bcctx2 pctx).
Proof.
  split; reflexivity.
Qed.

Lemma subst_ctx_self ctx:
  subst_ctx (crs0 ctx) (cm0 ctx) ctx = ctx.
Proof.
  destruct ctx, cmbc0; reflexivity.
Qed.

Lemma sv_subst_correct rs m ctx substm subst sv
  (EVAL_MEM : eval_smem ctx substm = Some m)
  (EVAL_REG : forall r, eval_osv ctx (subst r) = Some (rs#r)):
  eval_sval ctx (sv_subst substm subst sv) = eval_sval (subst_ctx rs m ctx) sv.
Proof.
  set (ctx1 := subst_ctx rs m ctx).
  induction sv using sval_mut with
    (P0 := fun lsv => eval_list_sval ctx (lsv_subst substm subst lsv)     = eval_list_sval ctx1 lsv)
    (P1 := fun sm  => eval_smem      ctx (sm_subst substm subst sm)       = eval_smem ctx1 sm)
    (P2 := fun ok  => eval_okclauseb ctx (okclause_subst substm subst ok) = eval_okclauseb ctx1 ok);
    simpl; try rewrite IHsv; try rewrite IHsv0; try rewrite IHsv1; try reflexivity.
  - generalize (EVAL_REG r); autodestruct; simpl; try_simplify_someHyps.
  - autodestruct. intros; eapply op_valid_pointer_eq; eauto.
  - do 2 autodestruct. intros; eapply fold_right_ext.
    intros; destruct y; auto.
    eapply op_valid_pointer_eq; eauto.
  - rewrite EVAL_MEM; reflexivity.
  - autodestruct; intro; apply rew_proj_sumbool_dec.
    apply adp_op_promotable_valid_pointer_eq; eauto.
  - autodestruct; intro; apply rew_proj_sumbool_dec.
    apply adp_cond_promotable_valid_pointer_eq; eauto.
  - apply rew_proj_sumbool_dec.
    unfold ex_Some; repeat autodestruct; try reflexivity; intros.
    eapply loadRange_preserved; eauto.
Qed.

(* Unused but good to know... *)
Lemma sv_subst_ext_equiv sv sm sis:
  sv_subst sm (fun r => Some (ext sis r)) sv = sv_subst sm sis sv.
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv =>
      lsv_subst sm (fun r => Some (ext sis r)) lsv = lsv_subst sm sis lsv)
    (P1 := fun sm0 =>
      sm_subst sm (fun r => Some (ext sis r)) sm0 = sm_subst sm sis sm0)
    (P2 := fun ok =>
      okclause_subst sm (fun r => Some (ext sis r)) ok = okclause_subst sm sis ok);
    simpl; try rewrite IHsv; try rewrite IHsv0; try rewrite IHsv1; reflexivity.
Qed.

Lemma sv_subst_root_apply sm sb rsv alsv asm:
  sv_subst sm sb (root_apply rsv alsv asm) = root_apply rsv (lsv_subst sm sb alsv) (sm_subst sm sb asm).
Proof.
  unfold root_apply; repeat autodestruct.
Qed.

(* Particular case of a substitution using a [sistate] *)
Definition sis_sv_subst (sis : sistate) : sval -> sval :=
  sv_subst (sis_smem sis) (sis_sreg sis).

Lemma sem_sis_sv_subst ctx sis rs m sv
  (SIS : sem_sistate ctx sis rs m)
  (TOT : total_sreg sis):
  eval_sval ctx (sis_sv_subst sis sv) = 
  eval_sval (subst_ctx rs m ctx) sv.
Proof.
  apply sv_subst_correct.
  - apply SIS.
  - intro r.
    case (elim_alive (TOT r)) as (? & R); rewrite R; simpl.
    apply SIS; auto.
Qed.

(** Variant of the si_ok definition with substitution *)
Program Definition si_ok_subst (sis: sistate) (si: fpasv) : okpred := fun ctx =>
  forall sv, List.In sv (fpa_ok si) -> alive (eval_sval ctx (sis_sv_subst sis sv)).
Next Obligation.
  setoid_rewrite eval_sval_preserved.
  reflexivity.
Qed.

(** Transfer an internal state by applying the invariant and updating the pre-condition. 
    Here, [sis_input_init] indicates the default option sval.
*)
Program Definition tr_sis (sis: sistate) (si: fpasv) (sis_input_init: bool): sistate :=
  {|
    sis_hyp := sis.(sis_hyp);
    sis_pre := fun ctx => sis_ok ctx sis /\ proj1_sig (si_ok_subst sis si) ctx;
    sis_sreg := fun r => match si r with
                         | Some sv => Some (sis_sv_subst sis sv)
                         | None => if sis_input_init then Some (fSinput r) else None
                         end;
    sis_smem := sis.(sis_smem)
  |}.
Solve All Obligations with
  (cbn beta; intros; rewrite sis_ok_preserved, okpred_preserved; reflexivity).

Lemma tr_sis_morph [ctx sis fp0 fp1 sinit]:
  fpa_eq fp0 fp1 ->
  sistate_eq ctx (tr_sis sis fp0 sinit) (tr_sis sis fp1 sinit).
Proof.
  intros [FPA_OK_EQ FPA_REG_EQ]; apply intro_sistate_eq_eq_pre; try reflexivity.
  - simpl; unfold si_ok_subst; setoid_rewrite FPA_OK_EQ; reflexivity.
  - intro r; simpl. unfold si_apply. rewrite FPA_REG_EQ. reflexivity.
Qed.

Lemma tr_sis_rel sis si sinit:
  sis_rel sis (tr_sis sis si sinit).
Proof.
  split; simpl; try tauto.
  intros ? [(? & _)]; tauto.
Qed.

Lemma tr_sis_total sis si:
  total_sreg (tr_sis sis si true).
Proof.
  intro; simpl; autodestruct.
Qed.

Lemma ok_tr_sis ctx sis si ini:
  sis_ok ctx (tr_sis sis si ini) <-> sis_ok ctx sis /\ proj1_sig (si_ok_subst sis si) ctx.
Proof.
  split.
  - intros [PRE _ _]. apply PRE.
  - intro OK.
    constructor; try apply OK.
    case OK as (SOK & SI).
    intros r sv; simpl.
    repeat autodestruct; try_simplify_someHyps; try congruence.
    intro SIR.
    case (is_input_dec s) as [H|H].
    + inversion H; unfold sis_sv_subst; simpl.
      autodestruct; simpl; try congruence.
      apply SOK.
    + apply fpa_wf in SIR; auto.
      intro; eapply SI; eauto.
Qed.

Lemma tr_sis_ok_indep_sinit ctx sis si:
  sis_ok ctx (tr_sis sis si true) <-> sis_ok ctx (tr_sis sis si false).
Proof.
  rewrite !ok_tr_sis. reflexivity.
Qed.

Lemma tr_sis_init_total sis si:
  total_sreg (tr_sis sis si true).
Proof.
  intro; simpl; autodestruct.
Qed.

Lemma tr_sis_elim_match_si (sis : sistate) (si : fpasv) sinit ctx rs0 rs1 m
  (SIS : sem_sistate ctx sis rs0 m)
  (TOT : total_sreg sis)
  (SI  : match_si (subst_ctx rs0 m ctx) si rs1)
  (INI : sinit = true -> rs1 = crs0 ctx):
  sem_sistate ctx (tr_sis sis si sinit) rs1 m.
Proof.
  split; [|split].
  - split; eauto using sem_sis_ok.
    intro.
    erewrite sem_sis_sv_subst by eauto.
    apply SI.
  - apply SIS.
  - intros r sv; simpl.
    repeat autodestruct; try_simplify_someHyps; intros.
    + erewrite sem_sis_sv_subst by eauto.
      eapply SI; eauto.
    + rewrite INI; reflexivity.
Qed.

Lemma tr_sis_intro_match_si (sis0 sis1 : sistate) (si : fpasv) sinit ctx rs0 rs1 m
  (TR   : tr_sis sis0 si sinit = sis1)
  (SIS0 : sem_sistate ctx sis0 rs0 m)
  (SIS1 : sem_sistate ctx sis1 rs1 m)
  (TOT  : total_sreg sis0):
  match_si (subst_ctx rs0 m ctx) si rs1.
Proof.
  subst sis1; split.
  - case SIS1 as ((_ & SIS1) & _ & _).
    intros sv H.
    generalize (SIS1 sv H).
    erewrite sem_sis_sv_subst; eauto.
  - intros r sv R_SI.
    assert (R_SIS : tr_sis sis0 si sinit r = Some (sis_sv_subst sis0 sv))
      by (simpl; rewrite R_SI; reflexivity).
    apply SIS1 in R_SIS as <-.
    symmetry; apply sem_sis_sv_subst; auto.
Qed.

(** * Operations on two [sistate] *)
Section TwoStatesOp.

Definition sis_get_ireg (sis0 sis1 : sistate) (r : ireg) : option sval :=
  if r.(force_input) then sis0 r else sis1 r.

Lemma sis_get_ireg_nofail ctx sis0 sis1 r sv
  (SOK0 : sis_ok ctx sis0)
  (SOK1 : sis_ok ctx sis1)
  (GET: sis_get_ireg sis0 sis1 r = Some sv):
  alive (eval_sval ctx sv).
Proof.
  unfold sis_get_ireg in GET; case force_input in GET; [inversion SOK0|inversion SOK1];
  apply OK_SREG0 in GET; exact GET.
Qed.

Lemma sis_get_ireg_lmap_nofail ctx sis0 sis1 rs lsv
  (SOK0 : sis_ok ctx sis0)
  (SOK1 : sis_ok ctx sis1)
  (GET: lmap_sv (sis_get_ireg sis0 sis1) rs = Some lsv):
  alive (eval_list_sval ctx lsv).
Proof.
  revert lsv GET. induction rs as [|r]; simpl.
  - injection 1 as <-; simpl; congruence.
  - do 2 autodestruct; injection 3 as <-; simpl; repeat autodestruct; intros C; exfalso.
    + eapply IHrs; eauto.
    + eapply sis_get_ireg_nofail in EQ0; eauto.
Qed.

Definition sis_set_rop (r : reg) (rop : root_op) (lir : list ireg) (sis0 sis1 : sistate): option sistate :=
  SOME lsv <- lmap_sv (sis_get_ireg sis0 sis1) lir IN
  Some (set_sreg r (root_apply rop lsv sis0.(sis_smem)) sis1).

Definition sis_get_ival (sis0 sis1 : sistate) (iv : ival) : option sval :=
  match iv with
  | Ireg ir      => sis_get_ireg sis0 sis1 ir
  | Iop rop args => SOME lsv <- lmap_sv (sis_get_ireg sis0 sis1) args IN
                    Some (root_apply rop lsv sis0.(sis_smem))
  end.

Definition sis_set_ival (r : reg) (iv : ival) (sis0 sis1 : sistate): option sistate :=
  SOME sv <- sis_get_ival sis0 sis1 iv IN
  Some (set_sreg r sv sis1).

Fixpoint sis_set_seq (l : list (reg*ival)) (sis0 sis1 : sistate): option sistate :=
  match l with
  | nil => Some sis1
  | (r, iv) :: l =>
      SOME sis2 <- sis_set_ival r iv sis0 sis1 IN
      sis_set_seq l sis0 sis2
  end.

Lemma sis_set_seq_rel l sis0 sis1 sis2:
  sis_set_seq l sis0 sis1 = Some sis2 ->
  sis_rel sis1 sis2.
Proof.
  revert sis1; induction l as [|(r, iv)]; simpl; intro sis1.
  - injection 1 as ->; reflexivity.
  - unfold sis_set_ival; autodestruct; intros _ SEQ.
    apply IHl in SEQ as <-.
    apply set_sreg_rel.
Qed.

End TwoStatesOp.

(** * Source symbolic state builder and register/memory set functions *)

Section InvariantApplication.

  Variable csix : invariants.
  Variable ctx  : iblock_common_context.

(** [sis_history] is obtained by applying the history invariants to the inital state *)

Definition sis_history := tr_sis sis_empty (history csix) true.

Lemma sis_history_correct
  (MATCH_H : match_si ctx (history csix) (crs0 ctx)):
  sem_sistate ctx sis_history (crs0 ctx) (cm0 ctx).
Proof.
  apply tr_sis_elim_match_si with (rs0 := crs0 ctx);
    auto using sem_sistate_empty, empty_total_sreg.
  rewrite subst_ctx_self. exact MATCH_H.
Qed.

(** [sis_target] is obtained by applying the gluing invariants to [sis_history] *)

Definition sis_target :=
  let sis_H := sis_history in
  tr_sis sis_H (glue csix) false.

Lemma sis_target_ok_sis_history:
  sis_ok ctx sis_target -> sis_ok ctx sis_history.
Proof.
  apply tr_sis_rel.
Qed.

Lemma sis_target_correct rs:
  match_invs ctx csix rs ->
  sem_sistate ctx sis_target rs (cm0 ctx).
Proof.
  intros (MATCH_H & MATCH_G).
  apply tr_sis_elim_match_si with (rs0 := crs0 ctx).
  - apply sis_history_correct; assumption.
  - apply tr_sis_init_total.
  - rewrite subst_ctx_self. exact MATCH_G.
  - discriminate 1.
Qed.

(** [sis_source] has the same registers as [sis_history]
    but with the more restrictive precondition of [sis_target] *)

Program Definition sis_source :=
  let sis_H  := sis_history in
  let sis_HG := sis_target  in
  {|
    sis_hyp  := okConst True;
    sis_pre  := fun ctx => sis_ok ctx sis_HG;
    sis_sreg := sis_H.(sis_sreg);
    sis_smem := fSinit
  |}.
Next Obligation. apply sis_ok_preserved. Qed.

Lemma sis_source_ok_sis_target:
  sis_ok ctx sis_source <-> sis_ok ctx sis_target.
Proof.
  split.
  - intros [PRE _ _]. apply PRE.
  - intro OK.
    apply sis_target_ok_sis_history in OK as OK0.
    constructor; solve [apply OK | apply OK0].
Qed.

Lemma sis_source_ok_sis_history:
  sis_ok ctx sis_source -> sis_ok ctx sis_history.
Proof.
  rewrite sis_source_ok_sis_target; exact sis_target_ok_sis_history.
Qed.

Lemma sis_source_correct rs:
  match_invs ctx csix rs ->
  sem_sistate ctx sis_source (crs0 ctx) (cm0 ctx).
Proof.
  intros MATCH.
  apply sis_target_correct in MATCH as SIS_T.
  apply sem_sis_ok in SIS_T.
  case MATCH as (MATCH_H & _).
  apply sis_history_correct in MATCH_H.
  split; [|split]; try apply MATCH_H.
  apply SIS_T.
Qed.

End InvariantApplication.

(** Union between trees of invariants (for jumptables) *)

(** A notion of symbolic equality over substitution. *)
Definition symbolic_eq (ctx: iblock_common_context) sis (sv1 sv2: sval): bool :=
  match eval_sval ctx (sis_sv_subst sis sv1),
        eval_sval ctx (sis_sv_subst sis sv2) with
  | Some v1, Some v2 => Val.eq v1 v2
  | Some _, None | None, Some _ => false
  | None, None => true
  end.

Lemma symbolic_eq_preserved ctx sis:
  symbolic_eq (bcctx1 ctx) sis = symbolic_eq (bcctx2 ctx) sis.
Proof.
  unfold symbolic_eq.
  repeat (apply functional_extensionality; intros).
  rewrite !eval_sval_preserved; reflexivity.
Qed.

Definition most_defined_sv (seq : sval -> sval -> bool) (sv1 sv2: sval): option sval :=
  if seq sv1 sv2 then Some sv2 else None.

Program Definition union2_si_gen
  (seq : sval -> sval -> bool)
  (si1 si2: fpasv)
  :  { res: option fpasv | 
       let cb := PTree.combine_mostdef (most_defined_sv seq) (fpa_reg si1) (fpa_reg si2) in
       match res with 
       | Some si => fpa_ok si = List.app (fpa_ok si1) (fpa_ok si2) /\
                    cb = Some (fpa_reg si)
       | None    => cb = None
       end }
  :=
   SOME pt <- PTree.combine_mostdef (most_defined_sv seq) (fpa_reg si1) (fpa_reg si2) IN
   Some
    {| fpa_ok := List.app (fpa_ok si1) (fpa_ok si2);
       fpa_reg := pt |}.
Next Obligation.
  apply in_or_app.
  exploit PTree.gcombine_mostdef_ok; eauto.
  unfold PTree.f_mostdef, most_defined_sv; repeat autodestruct;
  intros; inv H1; eauto using fpa_wf.
Qed.

Definition union2_si (ctx: iblock_common_context) sis (si1 si2: fpasv): option fpasv :=
  ` (union2_si_gen (symbolic_eq ctx sis) si1 si2).

Lemma union2_si_preserved ctx sis si1 si2:
  union2_si (bcctx1 ctx) sis si1 si2 = union2_si (bcctx2 ctx) sis si1 si2.
Proof.
  unfold union2_si.
  rewrite symbolic_eq_preserved.
  reflexivity.
Qed.

Lemma fpa_ok_union2_si ctx sis si1 si2 si:
  union2_si ctx sis si1 si2 = Some si -> 
  fpa_ok si = List.app (fpa_ok si1) (fpa_ok si2).
Proof.
  unfold union2_si.
  destruct union2_si_gen. simpl in *; intros; subst.
  intuition.
Qed.

Lemma fpa_reg_union2_si ctx sis si1 si2 si:
  union2_si ctx sis si1 si2 = Some si ->
  PTree.combine_mostdef (most_defined_sv (symbolic_eq ctx sis)) (fpa_reg si1) (fpa_reg si2)
    = Some (fpa_reg si).
Proof.
  unfold union2_si.
  destruct union2_si_gen. simpl in *; intros; subst.
  intuition.
Qed.

Global Opaque union2_si.

Fixpoint union_si (ctx: iblock_common_context) sis (lcsi: list csasv): option fpasv :=
  match lcsi with
  | nil => Some si_empty
  | csi :: l =>
      SOME si2 <- union_si ctx sis l IN
      union2_si ctx sis (siof csi) si2
  end.

Lemma union_si_preserved ctx sis lcsi:
  union_si (bcctx1 ctx) sis lcsi = union_si (bcctx2 ctx) sis lcsi.
Proof.
  induction lcsi; simpl.
  - reflexivity.
  - rewrite IHlcsi; autodestruct.
    rewrite union2_si_preserved.
    reflexivity.
Qed.

Lemma union_si_single ctx sis csi si:
  union_si ctx sis [csi] = Some si ->
  fpa_eq (siof csi) si.
Proof.
  cbn; intro U.
  constructor.
  - apply fpa_ok_union2_si in U as ->.
    setoid_rewrite in_app_iff; simpl; tauto.
  - apply fpa_reg_union2_si in U.
    rewrite PTree.gcombine_mostdef_only_l in U.
    congruence.
Qed.

Lemma fpa_ok_union_si (lcsi: list csasv): forall ctx sis csi sv si,
  In csi lcsi -> 
  In sv (fpa_ok csi) ->
  union_si ctx sis lcsi = Some si ->
  In sv (fpa_ok si).
Proof.
  induction lcsi; simpl; try contradiction.
  intros ctx sis csi sv si HIN INCSI. autodestruct; intros HSI UNION2.
  destruct HIN; subst;
  apply fpa_ok_union2_si in UNION2; unfold siof in *; simpl in *.
  - rewrite UNION2. apply in_or_app; auto.
  - assert (EQFIN: In sv (fpa_ok f)) by eauto.
    rewrite UNION2. apply in_or_app; auto.
Qed.

Ltac destruct_sir sir :=
  destruct sir eqn:SIR;
  [| exploit PTree.gcombine_mostdef_none_rev; eauto; simpl in *; intuition congruence ].

Lemma fpa_reg_union_si (lcsi: list csasv): forall ctx sis csi si r sv1
  (HIN: In csi lcsi)
  (UNION: union_si ctx sis lcsi = Some si)
  (CSIR: csi ! r = Some sv1),
  exists sv2, si r = Some sv2
      /\ eval_sval ctx (sis_sv_subst sis sv1) =
         eval_sval ctx (sis_sv_subst sis sv2).
Proof.
  induction lcsi; simpl; try contradiction.
  intros until sv1; autodestruct; intros.
  destruct HIN; subst;
  apply fpa_reg_union2_si in UNION.
  - destruct_sir (si r).
    exists s; split; auto.
    exploit PTree.gcombine_mostdef_ok; eauto.
    unfold PTree.f_mostdef, most_defined_sv; simpl.
    rewrite CSIR; autodestruct. unfold symbolic_eq. repeat autodestruct.
    intros; destruct (Val.eq _ _); subst; inv EQ0; inv H; auto.
  - exploit IHlcsi; eauto. unfold si_apply; intros (sv2 & FR & SR).
    destruct_sir (si r).
    exploit PTree.gcombine_mostdef_ok; eauto.
    unfold PTree.f_mostdef, most_defined_sv; simpl.
    rewrite FR; autodestruct.
    + unfold symbolic_eq. repeat autodestruct.
      * intros; destruct (Val.eq _ _); subst; inv EQ0; inv H0.
        exists s; split; auto. rewrite SR, EQ1; reflexivity.
      * intros; inv H0. exists s; split; auto. rewrite SR, EQ0; reflexivity.
    + intros; inv H0. exists s; split; auto.
Qed. 

Lemma match_sreg_union ctx sis csi (lcsi : list csasv) si rs0 m0 rs1
  (SIS : sem_sistate ctx sis rs0 m0)
  (TOT : total_sreg sis)
  (HIN : In csi lcsi)
  (UNION : union_si ctx sis lcsi = Some si):
  let ctx0 := subst_ctx rs0 m0 ctx in
  match_sreg ctx0 si rs1 ->
  match_sreg ctx0 csi rs1.
Proof.
  simpl; intros MATCH r hy R.
  eapply fpa_reg_union_si in R as (? & R & EQ); eauto.
  erewrite !sem_sis_sv_subst in EQ by eauto.
  rewrite EQ.
  apply MATCH; auto.
Qed.

Lemma match_union_si ctx sis csi (lcsi : list csasv) si rs0 m0 rs1
  (SIS : sem_sistate ctx sis rs0 m0)
  (TOT : total_sreg sis)
  (HIN : In csi lcsi)
  (UNION : union_si ctx sis lcsi = Some si):
  let ctx0 := subst_ctx rs0 m0 ctx in
  match_si ctx0 si  rs1->
  match_si ctx0 csi rs1.
Proof.
  simpl; intros (OK & MATCH); split.
  - intros sv H.
    eapply fpa_ok_union_si in H; eauto.
  - eapply match_sreg_union; eauto.
Qed.

(** Computes the tree of invariants on final symbolic values *)
Definition si_sfv (ctx: iblock_common_context) sis (gm: node -> csasv) sfv: option fpasv :=
  match sfv with
  | Sgoto pc => Some (siof (gm pc))
  | Scall sig svid args res pc =>
      if test_clobberable (gm pc) res then
        Some (siof (csi_remove res (gm pc)))
      else None
  | Sbuiltin ef args bres pc =>
      match reg_builtin_res bres with
      | Some r =>
          if test_clobberable (gm pc) r then
            Some (siof (csi_remove r (gm pc)))
          else None
      | None =>
          if test_csifreem (gm pc) then Some (siof (gm pc))
          else None
      end
  | Stailcall sig svid args => Some (si_empty)
  | Sreturn osv => Some (si_empty)
  | Sjumptable sv lpc => union_si ctx sis (List.map gm lpc)
  end.

Lemma si_sfv_morph ctx sis gm sfv0 sfv1:
  sfv_simu ctx sfv0 sfv1 ->
  si_sfv ctx sis gm sfv0 = si_sfv ctx sis gm sfv1.
Proof.
  inversion 1; reflexivity.
Qed.

Lemma si_sfv_preserved ctx sis gm sfv:
  si_sfv (bcctx1 ctx) sis gm sfv = si_sfv (bcctx2 ctx) sis gm sfv.
Proof.
  destruct sfv; simpl; try reflexivity.
  apply union_si_preserved.
Qed.


(** Applying the invariant on a symbolic state *)

Program Definition tr_sstate (gm: node -> csasv) ss: sstate :=
  fun ctx => let (sisf, sfv) := get_soutcome ctx ss in
             match si_sfv ctx sisf gm sfv with
             | Some si => sout (tr_sis sisf si false) sfv
             | None    => abort_soutcome sisf
             end.
Next Obligation.
  rewrite get_soutcome_preserved.
  autodestruct.
  rewrite si_sfv_preserved.
  reflexivity.
Qed.

(** * High-Level specification of the symbolic simulation test as predicate [match_sexec_si] *)

(** NOTE: we need to mix semantical simulation and syntactic definition on [sfval] in order to abstract 
          the [match_states] of BTL_BlockSimulation.

  Indeed, the [match_states] involves [match_function] in [match_stackframe].
  And, here, we aim to define a notion of simulation for defining [match_function].

  A syntactic definition of the simulation on [sfval] avoids the circularity issue.

*)

Definition match_tr_si_sfv (ctx : iblock_common_context) (gm : node -> csasv)
                           (sis0 : sistate) (sfv : sfval) (sis1 : sistate) : Prop :=
  exists (si : fpasv),
  si_sfv ctx sis0 gm sfv = Some si /\
  let sisI := tr_sis sis0 si false in
  sistate_simu ctx sisI sis1.

Definition match_sexec_si (ctx : iblock_common_context) (gm : gluemap) ib1 ib2 pc : Prop :=
  let ss1E  := sexec ib1 (sis_source (gm pc)) in
  let ss2IE := sexec ib2 (sis_target (gm pc)) in
  forall sis1E sfv1E,
  get_soutcome ctx ss1E = sout sis1E sfv1E ->
  `sis1E.(sis_hyp) ctx /\ (
  sis_ok ctx sis1E ->
  (* history *)
  match_tr_si_sfv ctx (fun pc => history (gm pc)) sis1E sfv1E sis1E /\
  (* target execution *)
  exists sis2IE sfv2IE,
  get_soutcome ctx ss2IE = sout sis2IE sfv2IE /\
  `sis2IE.(sis_hyp) ctx /\
  sis_ok ctx sis2IE /\
  sfv_simu ctx sfv1E sfv2IE /\
  (* glue *)
  match_tr_si_sfv ctx (fun pc => glue (gm pc)) sis1E sfv1E sis2IE).

(** Instantiate and fix a context for symbolic execution *)
Definition match_sexec_si_all_ctx (gm : gluemap) ib1 ib2 pc : Prop :=
  forall ctx, match_sexec_si ctx gm ib1 ib2 pc.
