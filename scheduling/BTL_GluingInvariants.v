(** Definitions and Operations on Gluing Invariants
*)

(*

A CLARIFIER:

Le test de simulation va comparer deux processus d'exécutions symboliques:
 - un pour le bloc "source" qui se termine par l'exécution des "invariants de collage" (un invariant pour chaque "pc" de sortie)
 - un pour le bloc "généré" qui se comment par l'exécution de "l'invariant de collage" sur le "pc" d'entrée.

QUESTIONS:

 - c'est quoi un invariant de collage ? intuition: une relation entre pseudo-registres (on laisse la mémoire de côté pour l'instant).

   Mais en pratique, on va vouloir des "Sload" dans ces invariants. e.g. "x := Sload ..." 
   pour dire  qu'un Sload a été calculé dans une variable "x"

   Sur le point d'entrée du test de simulation, on sait qu'un tel Sload n'échoue pas (puisqu'il a été calculé dans la variable "x").
   Ça ressemble à une précondition à traiter séparemment du reste de la relation de collage proprement dite...
   Exemple: ça devrait être dans le "pre" de l'état symbolique initial du source !

   Sur les points de sortie de la simulation, il faudra vérifier que cette précondition est établie !

   => dans une première étape de développement (centrée sur le paradigme "liveness as gluing invariant") 
      on peut peut-être ignorer ce pb (à voir).

 - comment factoriser au mieux la partie commune entre les deux processus d'exécutions symboliques ?
   dans un premier temps: décrire l'intervention des invariants de collage dans des opérations à part de l'exécution symbolique.

 - quelles sont ces opérations sur les invariants de collage ?
   + calcul de l'état symbolique interne initial du bloc source (cf. le pb de la précondition ci-dessus).
   + calcul de l'état symbolique interne initial du bloc transformé.
   + calcul de l'état symbolique final du bloc source.
   + calcul de l'état symbolique final du bloc transformé.

***)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL BTL OptionMonad.
Require Export Impure.ImpHCons.
Import HConsing.


(** TODO: move this lessdef stuff within Values module ? *)
Inductive opt_lessdef: option val -> option val -> Prop :=
  | opt_lessdef_Some v1 v2:
      Val.lessdef v1 v2 ->
      opt_lessdef (Some v1) (Some v2)
  | opt_lessdef_None v:
      opt_lessdef None v.

Local Hint Constructors opt_lessdef: core.

(*
Lemma opt_lessdef_Some_eq ov1 ov2 v1 v2:
      ov1 = Some v1 -> ov2 = Some v2 ->
      Val.lessdef v1 v2 ->
      opt_lessdef ov1 ov2.
Proof.
  intros; subst; constructor; auto.
Qed.

Lemma opt_lessdef_None_eq ov1 ov2:
      ov1 = None ->
      opt_lessdef ov1 ov2.
Proof.
  intros; subst; constructor; auto.
Qed.
*)

Lemma opt_lessdef_refl o:
  opt_lessdef o o.
Proof.
  destruct o; eauto.
Qed.
Local Hint Resolve opt_lessdef_refl: core.

Lemma opt_lessdef_altdef (o1 o2: option val):
 opt_lessdef o1 o2 <-> ((o1 <> None -> o1 = o2) \/ (o1 = Some Vundef /\ o2 <> None)).
Proof.
  constructor.
  + intros [v1 v2 [|]|]; intuition congruence.
  + destruct o1 as [v1|]; intros [EQ|(EQ&DIFF)]; eauto.
    - rewrite <- EQ; try congruence.
      repeat (constructor; auto).
    - destruct o2 as [v2|]; try congruence.
      inversion EQ.
      repeat (constructor; auto).
Qed.

Lemma opt_lessdef_trans (o1 o2 o3: option val):
  opt_lessdef o1 o2 -> opt_lessdef o2 o3 -> opt_lessdef o1 o3.
Proof.
  intros [v1 v2 H1|v].
  - intros H2; inversion H2; subst. econstructor. eapply Val.lessdef_trans; eauto.
  - econstructor; eauto.
Qed.

Inductive opt_list_lessdef: option (list val) -> option (list val) -> Prop :=
  | opt_list_lessdef_Some lv1 lv2:
      list_forall2 Val.lessdef lv1 lv2 ->
      opt_list_lessdef (Some lv1) (Some lv2)
  | opt_list_lessdef_None olv:
      opt_list_lessdef None olv
  .


(** * Syntax and semantics of symbolic values *)

(** symbolic value *)
Inductive sval :=
  | Sundef (hid: hashcode)
  | Sinput (r: reg) (hid: hashcode)
  | Sop (op:operation) (lsv: list_sval) (hid: hashcode)
  | Sload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (hid: hashcode)
(** list of symbolic values *)
with list_sval :=
  | Snil (hid: hashcode)
  | Scons (sv: sval) (lsv: list_sval) (hid: hashcode)
(** symbolic memory *)
with smem :=
  | Sinit (hid: hashcode)
  | Sstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) (hid: hashcode)
.


Definition glueinv := PTree.t sval.     (* gluing invariant at one control point *)
Definition gluemap := PTree.t glueinv.  (* gluing invariants map *)

(** The semantics of symbolic execution is parametrized by the context of the execution of a block *)
Record iblock_common_context := Bcctx {
  cge: BTL.genv;   (** usual environment for identifiers *)
  csp: val;        (** stack pointer *)
  crs0: regset;    (** initial state of registers (at the block entry) *)
  cm0: mem         (** initial memory state *)
}.

Scheme sval_mut := Induction for sval Sort Prop
with list_sval_mut := Induction for list_sval Sort Prop
with smem_mut := Induction for smem Sort Prop.

(** "fake" smart-constructors using an [unknown_hid] instead of the one provided by hash-consing.
These smart-constructors are those used in the abstract model of symbolic execution.
They will also appear in the implementation of rewriting rules (in order to avoid hash-consing handling 
in proofs of rewriting rules).
*)

Definition fSundef := Sundef unknown_hid.
Definition fSinput (r: reg) := Sinput r unknown_hid.
Definition fSop (op:operation) (lsv: list_sval) := Sop op lsv unknown_hid.
Definition fSload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval)
 := Sload sm trap chunk addr lsv unknown_hid.

Definition fSnil := Snil unknown_hid.
Definition fScons (sv: sval) (lsv: list_sval) := Scons sv lsv unknown_hid.

Definition fSinit := Sinit unknown_hid.
Definition fSstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) 
  := Sstore sm chunk addr lsv srce unknown_hid.

Fixpoint list_sval_inj (l: list sval): list_sval :=
  match l with
  | nil => fSnil
  | v::l => fScons v (list_sval_inj l)
  end.

Local Open Scope option_monad_scope.

(** Semantics *)
Fixpoint eval_sval ctx (sv: sval): option val :=
  match sv with
  | Sundef _ => Some Vundef
  | Sinput r _ => Some ((crs0 ctx)#r)
  | Sop op l _ =>
     SOME args <- eval_list_sval ctx l IN
     eval_operation (cge ctx) (csp ctx) op args (cm0 ctx)
  | Sload sm trap chunk addr lsv _ =>
      match trap with
      | TRAP =>
          SOME args <- eval_list_sval ctx lsv IN
          SOME a <- eval_addressing (cge ctx) (csp ctx) addr args IN
          SOME m <- eval_smem ctx sm IN
          Mem.loadv chunk m a
      | NOTRAP =>
          SOME args <- eval_list_sval ctx lsv IN
          match (eval_addressing (cge ctx) (csp ctx) addr args) with
          | None => Some Vundef
          | Some a =>
              SOME m <- eval_smem ctx sm IN
              match (Mem.loadv chunk m a) with
              | None => Some Vundef
              | Some val => Some val
              end
          end
      end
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
  | Sstore sm chunk addr lsv srce _ =>
     SOME args <- eval_list_sval ctx lsv IN
     SOME a <- eval_addressing (cge ctx) (csp ctx) addr args IN
     SOME m <- eval_smem ctx sm IN
     SOME sv <- eval_sval ctx srce IN
     Mem.storev chunk m a sv
  end.

(** The symbolic memory preserves predicate Mem.valid_pointer with respect to initial memory. 
    Hence, arithmetic operations and Boolean conditions do not depend on the current memory of the block
   (their semantics only depends on the initial memory of the block).

   The correctness of this idea is proved on lemmas [sexec_op_correct] and [eval_scondition_eq].
*)
Lemma valid_pointer_preserv ctx sm:
  forall m b ofs, eval_smem ctx sm = Some m -> Mem.valid_pointer (cm0 ctx) b ofs = Mem.valid_pointer m b ofs.
Proof.
  induction sm; simpl; intros; try_simplify_someHyps; auto.
  repeat autodestruct; intros; erewrite IHsm by reflexivity.
  eapply Mem.storev_preserv_valid; eauto.
Qed.
Local Hint Resolve valid_pointer_preserv: core.

Lemma eval_list_sval_inj ctx l (sreg: reg -> sval) rs: 
  (forall r : reg, eval_sval ctx (sreg r) = Some (rs # r)) ->
  eval_list_sval ctx (list_sval_inj (map sreg l)) = Some (rs ## l).
Proof.
  intros H; induction l as [|r l]; simpl; repeat autodestruct; auto.
Qed.

Definition gi_apply (gi: glueinv) (r: reg) :=
  match gi!r with
  | Some sv => sv
  | _ => fSundef
  end.
Coercion gi_apply: glueinv >-> Funclass.

Definition gi_remove (r: reg) (gi: glueinv): glueinv :=
  PTree.remove r gi.

Lemma gi_gro gi r1 r2: 
  r1 <> r2 -> ((gi_remove r1 gi) r2) = (gi r2).
Proof.
  unfold gi_apply, gi_remove.
  intros; rewrite PTree.gro; auto.
Qed.

Definition gi_empty: glueinv := (@PTree.empty _).

Definition match_gi ctx (gi: glueinv) (rs: regset): Prop :=
  forall r, opt_lessdef (eval_sval ctx (gi r)) (Some rs#r).

Definition match_sfv_gi ctx (gi: glueinv) (rs: regset): Prop :=
  forall r, eval_sval ctx (gi r) = Some rs#r.


(* gluing invariant at the function entry-point:
   should only contain liveness information.
*)
Inductive only_live_input (r: reg): sval -> Prop :=
 | oli_Sundef hid: only_live_input r (Sundef hid) 
 | oli_Sinput hid: only_live_input r (Sinput r hid)
 .

Lemma only_live_input_eval ctx r sv:
  only_live_input r sv ->
  opt_lessdef (eval_sval ctx sv) (Some ((crs0 ctx)#r)).
Proof.
  destruct 1; simpl; eauto.
Qed.
Local Hint Resolve only_live_input_eval: core.

Definition only_liveness (gi: glueinv): Prop :=
  forall r, only_live_input r (gi r).

Lemma only_liveness_match_gi ctx gi rs 
  (ONLY: only_liveness gi)
  (EQREG: forall r, rs#r = (crs0 ctx)#r):
  match_gi ctx gi rs.
Proof.
  intros r. 
  rewrite EQREG; eauto.
Qed.

Fixpoint svfree (sv: sval) (r:reg): Prop :=
  match sv with
  | Sundef _ => True
  | Sinput r' _ => r <> r'
  | Sop _ l _ =>
     lsvfree l r
  | Sload sm _ _ _ lsv _ =>
     smfree sm r /\ lsvfree lsv r
  end
with lsvfree (lsv: list_sval) (r: reg): Prop :=
  match lsv with
  | Snil _ => True
  | Scons sv lsv' _ =>
    svfree sv r /\ lsvfree lsv' r
  end
with smfree (sm: smem) (r: reg): Prop :=
  match sm with
  | Sinit _ => True
  | Sstore sm _ _ lsv srce _ =>
     smfree sm r /\ lsvfree lsv r /\ svfree srce r
  end.

Lemma svfree_preserv ge sp rs1 rs2 m r sv
  (EQREGS: forall r0, r0 <> r -> rs1#r0 = rs2#r0):
  svfree sv r -> 
  eval_sval (Bcctx ge sp rs1 m) sv = eval_sval (Bcctx ge sp rs2 m) sv.
Proof.
  induction sv using sval_mut with (P0 := fun lsv => lsvfree lsv r -> eval_list_sval (Bcctx ge sp rs1 m) lsv = eval_list_sval (Bcctx ge sp rs2 m) lsv)
  (P1 := fun sm => smfree sm r -> eval_smem (Bcctx ge sp rs1 m) sm = eval_smem (Bcctx ge sp rs2 m) sm); simpl in *; auto.
  + intros. rewrite EQREGS; auto.
  + intros. rewrite IHsv; auto.
  + intros (SMF & LSVF). rewrite IHsv, IHsv0; auto.
  + intros (SVF & LSVF). rewrite IHsv, IHsv0; auto.
  + intros (SMF & LSVF & SVF). rewrite IHsv, IHsv0, IHsv1; auto.
Qed.

Definition gifree (gi: glueinv) (r: reg): Prop :=
  forall r0, svfree (gi r0) r.

Lemma matchgi_update_r ge sp rs1 rs2 m r (gi: glueinv)
   (FREE: gifree (gi_remove r gi) r)
   (ONLYLIVEr: only_live_input r (gi r))
   (MATCH: match_gi (Bcctx ge sp rs1 m) (gi_remove r gi) rs2)
   :
    forall v, match_gi (Bcctx ge sp (rs1#r <- v) m) gi (rs2#r <- v).
Proof.
  unfold match_gi, gifree in *.
  intros v r0.
  destruct (Pos.eq_dec r r0) as [EQ|DIFF].
  + subst.
    rewrite PMap.gss.
    eapply opt_lessdef_trans.
    - eapply  only_live_input_eval; eauto.
    - simpl. rewrite PMap.gss; eauto.
  + rewrite PMap.gso; eauto.
    erewrite <- gi_gro; eauto.
    erewrite svfree_preserv; eauto.
    intros; rewrite PMap.gso; eauto.
Qed.

Fixpoint svfreem (sv: sval): Prop :=
  match sv with
  | Sop op l _ =>
     op_depends_on_memory op = false
     /\ lsvfreem l
  | Sload _ _ _ _ _ _ => False
  | _ => True
  end
with lsvfreem (lsv: list_sval): Prop :=
  match lsv with
  | Snil _ => True
  | Scons sv lsv' _ =>
    svfreem sv /\ lsvfreem lsv'
  end.

Lemma svfreem_preserv ge sp rs m1 m2 sv:
  svfreem sv -> 
  eval_sval (Bcctx ge sp rs m1) sv = eval_sval (Bcctx ge sp rs m2) sv.
Proof.
  induction sv using sval_mut with (P0 := fun lsv => lsvfreem lsv -> eval_list_sval (Bcctx ge sp rs m1) lsv = eval_list_sval (Bcctx ge sp rs m2) lsv)
  (P1 := fun sm => True); simpl in *; try tauto.
  + intros (SMF & LSVF). rewrite IHsv; auto.
    autodestruct.
    intros; eapply op_depends_on_memory_correct; eauto.
  + intros (SVF & LSVF). rewrite IHsv, IHsv0; auto.
Qed.

Definition gifreem (gi: glueinv): Prop :=
  forall r, svfreem (gi r).

Lemma matchgi_update_m ge sp rs1 rs2 m1 m2 (gi: glueinv)
   (FREEm: gifreem gi)
   (MATCH: match_gi (Bcctx ge sp rs1 m1) gi rs2)
   :
    match_gi (Bcctx ge sp rs1 m2) gi rs2.
Proof.
  unfold match_gi, gifreem in *.
  intros; erewrite svfreem_preserv; eauto.
Qed.

Record clobbered_compat (gi: glueinv) (res: reg): Prop := { 
  res_is_free: gifree (gi_remove res gi) res;
  mem_is_free: gifreem (gi_remove res gi);
  res_only_live: only_live_input res (gi res)
}.

Lemma clobbered_compat_gifreem gi res: clobbered_compat gi res -> gifreem gi.
Proof.
  intros [_ FREEm ONLY].
  unfold gifreem in *.
  intros r; destruct (Pos.eq_dec r res) as [EQ|DIFF].
  + subst. inversion ONLY; simpl; auto.
  + erewrite <- gi_gro; eauto.
Qed.
Local Hint Resolve clobbered_compat_gifreem: core.

Lemma clobbered_compat_matchgi_preserv ge sp rs1 rs2 m1 gi res:
  clobbered_compat gi res ->
  match_gi (Bcctx ge sp rs1 m1) (gi_remove res gi) rs2 ->
  forall v m2, match_gi (Bcctx ge sp (rs1#res <- v) m2) gi (rs2#res <- v).
Proof.
  intros COMPAT MATCHGI v m2; eapply matchgi_update_m; eauto.
  destruct COMPAT. eapply matchgi_update_r; eauto.
Qed.

(* substitutions in invariants *)

Fixpoint sv_subst (subst: reg -> sval) (sv: sval): sval :=
  match sv with
  | Sundef _ => fSundef
  | Sinput r _ => subst r
  | Sop op lsv _ =>
     let lsv' := lsv_subst subst lsv in
     fSop op lsv'
  | Sload sm trap chunk addr lsv _ =>
     let sm' := sm_subst subst sm in
     let lsv' := lsv_subst subst lsv in
     fSload sm' trap chunk addr lsv'
  end
with lsv_subst (subst: reg -> sval) (lsv0: list_sval): list_sval :=
  match lsv0 with
  | Snil _ => fSnil
  | Scons sv lsv _ => 
    let sv' := sv_subst subst sv in
    let lsv' := lsv_subst subst lsv in
    fScons sv' lsv'
  end
with sm_subst (subst: reg -> sval) (sm0: smem): smem :=
  match sm0 with
  | Sinit _ => fSinit
  | Sstore sm chunk addr lsv sv _ =>
     let sm' := sm_subst subst sm in
     let lsv' := lsv_subst subst lsv in
     let sv' := sv_subst subst sv in
     fSstore sm' chunk addr lsv' sv'
  end.

(* TODO: est-ce vraiment utile ?*)
Definition gi_subst (subst: reg -> sval) (gi: glueinv): glueinv 
  := PTree.map1 (sv_subst subst) gi.

Lemma gi_subst_apply subst gi r:
  gi_subst subst gi r = sv_subst subst (gi r).
Proof.
  unfold gi_apply, gi_subst. rewrite PTree.gmap1.
  unfold option_map.
  autodestruct.
Qed.

