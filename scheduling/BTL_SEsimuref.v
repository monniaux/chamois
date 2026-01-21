(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Benjamin Bonneau   ENS, PSL                       *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Refinement of BTL_SEtheory data-structures
    in order to introduce (and prove correct) a lower-level specification of the simulation test.
*)

Require Import FunInd Coqlib Maps Floats.
Require Import Classes.RelationClasses.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import OptionMonad BTL BTL_SEtheory.
Require Import ValueDomain.
Require Import IntPromotionCommon.

Import ListNotations.
Import SvalNotations.
Import HConsing.

Local Open Scope option_monad_scope.
Local Open Scope lazy_bool_scope.

Local Hint Resolve OK_PRE OK_SMEM OK_SREG: core.
Local Hint Constructors sis_ok: core.

(* enumeration to control the set of rewriting rules used *)
Inductive rrules_set: Type :=
  RRexpansions | RRlct (sr abs: bool) | RRschedule (rel abs : bool) | RRpromotion |
  RRstoreMotion (alias_load alias_store : bool) | RRnone.

(** parameters to control the symbolic execution *)

Record se_mode := {
  (** When [se_ok_check] is set, the check will imediatly fail
      instead of increasing the [ris_pre] set. *)
  se_ok_check: bool;
  (** When [se_ok_equiv] is set, the refinement relation between states will require their
      ok predicates to be equivalents. If it is not set, [ris_refines] only require [ris_ok]
      to imply [sis_ok]. This second option is used for the execution of the target program,
      to allow the rewriting rules to add [okclause] established during the execution of the
      source program. *)
  se_ok_equiv: bool;
}.

Definition se_mode_set_ok_check (m : se_mode) : se_mode :=
  {| se_ok_check := true;
     se_ok_equiv := se_ok_equiv m |}.

Definition se_mode_set_ok_equiv (eqv : bool) (m : se_mode) : se_mode :=
  {| se_ok_check := se_ok_check m;
     se_ok_equiv := eqv |}.

(** [OKset] *)

(* An [OKset.t] represents a predicate [okpred] on the context.
   It is implemented as the conjunction of a list of [okclause].

TODO introduce a more efficient data-structure for [hrs_okset_union] ?

Idea of a generic data structure for sets of hash-consed values:
- as a positive map, with keys built from untrusted hid. (consistency by defensive check).

*)

Module OKset.

  Definition t : Type := list okclause.

  Program Definition pred (s : t) : okpred :=
    fun ctx => Forall (eval_okclause ctx) s.
  Next Obligation.
    split; intro H; (eapply Forall_impl; [|exact H]);
    intro; apply eval_okclause_preserved.
  Qed.

  Definition eval (ctx : iblock_common_context) (s : t) : Prop :=
    proj1_sig (pred s) ctx.

  Lemma fold_eval s ctx:
    proj1_sig (pred s) ctx <-> eval ctx s.
  Proof.
    reflexivity.
  Qed.


  Definition empty : t := nil.

  Lemma eval_empty ctx:
    eval ctx empty.
  Proof.
    constructor.
  Qed.

  Definition singleton (c : okclause) : t := c :: nil.

  Lemma eval_singleton ctx c:
    eval ctx (singleton c) <-> eval_okclause ctx c.
  Proof.
    unfold eval, singleton; simpl.
    rewrite Forall_cons_iff, Forall_nil_iff; tauto.
  Qed.
  
  Definition sfalse : t := singleton fOKfalse.

  Lemma eval_sfalse ctx:
    ~eval ctx sfalse.
  Proof.
    unfold sfalse; rewrite eval_singleton; intros [].
  Qed.

  Definition of_list (cs : list okclause) : t := cs.

  Lemma eval_of_list ctx cs:
    eval ctx (of_list cs) <-> Forall (eval_okclause ctx) cs.
  Proof.
    reflexivity.
  Qed.

  Definition union (s0 s1 : t) : t := List.rev_append s0 s1.

  (* TODO: move this in Coq lib *)
  Lemma Forall_rev {A} (P: A -> Prop) (l:list A): Forall P (rev l) <-> Forall P l.
  Proof.
    split. 2: apply Forall_rev.
    intros H. rewrite <- rev_involutive. apply Forall_rev; auto.
  Qed.

  Lemma eval_union ctx s0 s1:
    eval ctx (union s0 s1) <-> eval ctx s0 /\ eval ctx s1.
  Proof.
    unfold eval, union; simpl.
    rewrite rev_append_rev, Forall_app, Forall_rev. reflexivity.
  Qed.

  Global Opaque t pred.
End OKset.

(** Getters and setters for hid *)

Definition sval_get_hid (sv: sval): hashcode :=
  match sv with
  | Sinput _ _ hid | Sop _ _ hid | Sfoldr _ _ _ hid
  | Sload _ _ _ _ _ hid | SmayUndef _ _ hid
      => hid
  end.

Definition list_sval_get_hid (lsv: list_sval): hashcode :=
  match lsv with
  | Snil hid | Scons _ _ hid => hid
  end.

Definition smem_get_hid (sm: smem): hashcode :=
  match sm with
  | Sinit hid | Sstore _ _ _ _ _ _ hid | Smemcpy _ _ _ _ _ _ _ _ hid => hid
  end.

Definition okclause_get_hid (okc : okclause) : hashcode :=
  match okc with
  | OKfalse hid | OKalive _ hid
  | OKpromotableOp _ _ _ hid | OKpromotableCond _ _ _ hid
  | OKaddrMatch _ _ _ hid | OKvalidAccess _ _ _ _ hid | OKvalidMemcpy _ _ _ _ _ _ hid => hid
  end.

Definition sval_set_hid (sv: sval) (hid: hashcode): sval :=
  match sv with
  | Sinput trg r _ => Sinput trg r hid
  | Sop o lsv _ => Sop o lsv hid
  | Sfoldr op lsv sv0 _ => Sfoldr op lsv sv0 hid
  | Sload sm trap chunk addr lsv _ => Sload sm trap chunk addr lsv hid
  | SmayUndef cond sv _ => SmayUndef cond sv hid
  end.

Definition list_sval_set_hid (lsv: list_sval) (hid: hashcode): list_sval :=
  match lsv with
  | Snil _ => Snil hid
  | Scons sv lsv _ => Scons sv lsv hid
  end.

Definition smem_set_hid (sm: smem) (hid: hashcode): smem :=
  match sm with
  | Sinit _ => Sinit hid
  | Sstore sm chunk addr lsv sinfo srce _ => Sstore sm chunk addr lsv sinfo srce hid
  | Smemcpy sm chk da dl sa sl rm info _ =>  Smemcpy sm chk da dl sa sl rm info hid
  end.

Definition okclause_set_hid (okc : okclause) (hid : hashcode) : okclause :=
  match okc with
  | OKfalse _ => OKfalse hid
  | OKalive sv _ => OKalive sv hid
  | OKpromotableOp op prom args _ => OKpromotableOp op prom args hid
  | OKpromotableCond cond prom args _ => OKpromotableCond cond prom args hid
  | OKaddrMatch addr args aa _ => OKaddrMatch addr args aa hid
  | OKvalidAccess perm chk addr args _ => OKvalidAccess perm chk addr args hid
  | OKvalidMemcpy chk da dl sa sl info _ => OKvalidMemcpy chk da dl sa sl info hid
  end.

Lemma sval_set_hid_correct ctx x y:
  sval_set_hid x unknown_hid = sval_set_hid y unknown_hid ->
  sval_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Global Hint Resolve sval_set_hid_correct: core.

Lemma list_sval_set_hid_correct ctx x y:
  list_sval_set_hid x unknown_hid = list_sval_set_hid y unknown_hid ->
  list_sval_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Global Hint Resolve list_sval_set_hid_correct: core.

Lemma smem_set_hid_correct ctx x y:
  smem_set_hid x unknown_hid = smem_set_hid y unknown_hid ->
  smem_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Global Hint Resolve smem_set_hid_correct: core.

Lemma okclause_set_hid_correct ctx x y:
  okclause_set_hid x unknown_hid = okclause_set_hid y unknown_hid ->
  eval_okclauseb ctx x = eval_okclauseb ctx y.
Proof.
  destruct x, y; inversion 1; subst; simpl; auto.
Qed.
Global Hint Resolve okclause_set_hid_correct: core.

(* Auxiliary tools used in the simplify module *)

Function lsv_len_two lsv: option (sval * sval) :=
  match lsv with
  | Scons sv1 (Scons sv2 (Snil _) _) _ => Some (sv1, sv2)
  | _ => None
  end.

Lemma lsv_len_two_correct lsv sv1 sv2:
  lsv_len_two lsv = Some (sv1, sv2) ->
  exists hid1 hid2 hid3, lsv = Scons sv1 (Scons sv2 (Snil hid1) hid2) hid3.
Proof.
  functional inversion 1; intuition eauto.
Qed.

(** * refined (symbolic) internal state and abstract operators over states *)

Record ristate := 
  { 
    (** [ris_smem] represents the current smem symbolic evaluations.
        (we also recover the history of smem in ris_smem)  *)
    ris_smem:> smem;
    (** We encode the symbolic regset by a PTree [ris_sreg_get] + an optional [ris_input_init]
        default [Sinput] sval. See [ris_sreg_get] below. *)
    ris_input_init: option bool;
    ris_sreg: PTree.t sval;
    (** [ris_pre] defines [ris_ok]. Contrary to [sistate], the correct evaluation of the
        register values and of the memory is explicilty asserted by clauses in [ris_pre]. *)
    ris_pre: OKset.t;
  }.

Definition ris_sreg_get (ris: ristate) r: option sval :=
   match ris.(ris_sreg)!r with
   | None    => SOME trg <- ris_input_init ris IN Some (fSinput trg r)
   | Some sv => Some sv
   end.

Coercion ris_sreg_get: ristate >-> Funclass.

Definition ris_sreg_set (ris: ristate) (sreg: PTree.t sval): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris.(ris_input_init);
     ris_pre := ris.(ris_pre);
     ris_sreg := sreg |}.

Definition ris_input_init_set (ris: ristate) (ini : option bool): ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ini;
     ris_pre := ris.(ris_pre);
     ris_sreg := ris.(ris_sreg) |}.

Definition ris_pre_set (ris: ristate) pre: ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris.(ris_input_init);
     ris_pre := pre;
     ris_sreg := ris.(ris_sreg) |}.

Definition ris_sreg_pre_set (ris: ristate) sreg pre: ristate :=
  {| ris_smem := ris.(ris_smem);
     ris_input_init := ris.(ris_input_init);
     ris_pre := pre;
     ris_sreg := sreg |}.

Definition rset_smem rm (ris:ristate): ristate :=
  {| ris_smem := rm;
     ris_input_init := ris.(ris_input_init);
     ris_pre := ris.(ris_pre);
     ris_sreg := ris.(ris_sreg) |}.

Definition ris_ok ctx (ris: ristate) := OKset.eval ctx (ris_pre ris).

Lemma ris_ok_set_sreg ctx ris sreg:
  ris_ok ctx ris <-> ris_ok ctx (ris_sreg_set ris sreg).
Proof. reflexivity. Qed.

Lemma ris_sreg_set_access (ris: ristate) (sreg: PTree.t sval) r rsval:
  ris_sreg_pre_set ris sreg rsval r = ris_sreg_set ris sreg r.
Proof. reflexivity. Qed.

Lemma ris_ok_set_input_init ctx ris ini:
  ris_ok ctx ris <-> ris_ok ctx (ris_input_init_set ris ini).
Proof. reflexivity. Qed.

Definition ris_empty := {|
  ris_smem := fSinit;
  ris_input_init := Some false;
  ris_pre := OKset.empty;
  ris_sreg := PTree.empty _
|}.

Definition ris_error := {|
  ris_smem       := fSinit;
  ris_input_init := Some true;
  ris_pre        := OKset.sfalse;
  ris_sreg       := PTree.empty _
|}.

Lemma ris_error_not_ok ctx:
  ~ris_ok ctx ris_error.
Proof.
  apply OKset.eval_sfalse.
Qed.

(* Reduced setter with respect to [ris_sreg_get] *)

Definition red_PTree_set (r: reg) (sv: sval) (ris: ristate): PTree.t sval :=
  match ris_input_init ris, sv with
  | Some ini, Sinput trg r' _ =>
      if bool_dec ini trg && Pos.eq_dec r r' 
      then PTree.remove r ris.(ris_sreg)
           (* with [ris_input_init], [ris_sreg_get] returns [Sinput r] for a register [r] without binding *)
      else PTree.set r sv ris.(ris_sreg)
  | _, _ => PTree.set r sv ris.(ris_sreg)
  end.

Lemma red_PTree_set_spec r sv ris ctx r0:
  optsv_simu ctx (ris_sreg_set ris (red_PTree_set r sv ris) r0)
                 (if Pos.eq_dec r r0 then Some sv else ris r0).
Proof.
  case (Pos.eq_dec r r0) as [<- | R0];
    unfold ris_sreg_get; simpl.
    2:eenough (_ ! r0 = _) as ->; [reflexivity|].
    all:unfold red_PTree_set, ris_sreg_set.
  - unfold proj_sumbool.
    do 4 (autodestruct; simpl; try (rewrite PTree.gss; reflexivity)).
    intros; subst.
    rewrite PTree.grs. constructor; reflexivity.
  - repeat autodestruct; rewrite ?PTree.gso, ?PTree.gro by auto; reflexivity.
Qed.
Global Opaque red_PTree_set.

(** * refinement of (symbolic) internal states *)

(** NOTE that this refinement relation *cannot* be decomposed into a abstraction function of type 
    ristate -> sistate & an equivalence relation on istate.

    Indeed, any [sis] satisfies
    [forall ctx r sv, sis_ok ctx sis -> sis r = Some sv -> alive (eval_sval ctx sv)].
    Whereas this is generally not true for [ris] that
    [forall ctx r sv, ris_ok ctx ris -> ris r = Some sv -> alive (eval_sval ctx sv)], 
    except when, precisely, when it refines a [sistate].

    An alternative design enabling to define ris_refines as the composition of an equivalence on
    [sistate] and a abstraction function would consist in constraining [ristate]
    with an additional [wf] field to assert this property.
    This is not clear whether this alternative design would be really simpler.

*)

(* [ris_refines_ok] asserts that [ris] refines [sis] and that [sis_seok], [ris_ok] and [sis_ok] are
   satisfied. *)
Record ris_refines_ok ctx (ris: ristate) (sis: sistate): Prop := {
  SHY: `sis.(sis_seok) ctx;
  ROK: ris_ok ctx ris;
  SOK: sis_ok ctx sis;
  MEM_EQ: eval_smem ctx ris.(ris_smem) = eval_smem ctx sis.(sis_smem);
  REG_EQ: forall r, optsv_simu ctx (ris r) (sis r);
}.

(* The relation between [sis_seok], [ris_ok] and [sis_ok], which depends on [se_ok_equiv]. *)
Inductive ok_equivp (shy : Prop) (sok : Prop) (rok : Prop) : bool -> Prop :=
  | OKequivpImp (IMP: rok  -> shy /\ sok): ok_equivp shy sok rok false
  | OKequivpEqv (SHY : shy) (EQV: rok <-> sok): ok_equivp shy sok rok true.

Lemma ok_equivp_intro_eqv [shy sok rok : Prop] (SHY : shy) (EQV: sok <-> rok) b:
  ok_equivp shy sok rok b.
Proof.
  case b; constructor; tauto.
Qed.

Lemma ok_equivp_elim_imp [shy sok rok b] (EQP: ok_equivp shy sok rok b):
  rok -> shy /\ sok.
Proof.
  inversion EQP; tauto.
Qed.

Lemma ok_equivp_elim_eqv [shy sok rok b] (EQP : ok_equivp shy sok rok b):
  b = true -> shy /\ (sok <-> rok).
Proof.
  intro H; rewrite H in EQP; inversion EQP; tauto.
Qed.

Lemma ok_equivp_morph [shy0 shy1 sok0 sok1 rok0 rok1 b]
  (EQP : ok_equivp shy0 sok0 rok0 b)
  (HEQ : shy0 <-> shy1)
  (SEQ : sok0 <-> sok1)
  (REQ : rok0 <-> rok1):
  ok_equivp shy1 sok1 rok1 b.
Proof.
  inversion EQP; constructor; tauto.
Qed.

Lemma ok_equivp_and [shy sok rok b] (P : Prop)
  (EQP : ok_equivp shy sok rok b):
  ok_equivp shy (sok /\ P) (rok /\ P) b.
Proof.
  inversion EQP; constructor; tauto.
Qed.


(* Main refinement property *)
Record ris_refines (m : se_mode) ctx (ris: ristate) (sis: sistate): Prop := {
  OK_EQUIV: ok_equivp (`sis.(sis_seok) ctx) (sis_ok ctx sis) (ris_ok ctx ris) m.(se_ok_equiv);
  REF: ris_ok ctx ris -> ris_refines_ok ctx ris sis
}.

Lemma wref [ctx ris sis]:
  ris_refines_ok ctx ris sis ->
  forall m, ris_refines m ctx ris sis.
Proof.
  intro RR. inversion RR. constructor; [apply ok_equivp_intro_eqv|]; tauto.
Qed.

Lemma ok_ref [m ctx ris sis]:
  ris_ok ctx ris -> ris_refines m ctx ris sis ->
  ris_refines_ok ctx ris sis.
Proof.
  eauto using REF.
Qed.

Lemma ok_ref_si [ctx ris sis]:
  sis_ok ctx sis ->
  forall m, m.(se_ok_equiv) = true ->
  ris_refines m ctx ris sis ->
  ris_refines_ok ctx ris sis.
Proof.
  intros ? ? ? []; simpl.
  apply REF0. apply (ok_equivp_elim_eqv OK_EQUIV0); auto.
Qed.

Record ris_refines_ok_introT ctx ris sis : Prop := {
  RI_MEM_EQ:   smem_equiv ctx (ris_smem ris) (sis_smem sis);
  RI_REG_EQ:   forall (r : reg), optsv_simu ctx (ris r) (sis r)
}.

Lemma ris_refines_intro m ctx ris sis
  (OK_EQUIV: ok_equivp (`sis.(sis_seok) ctx) (sis_ok ctx sis) (ris_ok ctx ris) m.(se_ok_equiv))
  (REF: ris_ok ctx ris -> sis_ok ctx sis -> ris_refines_ok_introT ctx ris sis):
  ris_refines m ctx ris sis.
Proof.
  constructor. assumption.
  intros ROK; eapply (ok_equivp_elim_imp OK_EQUIV) in ROK as SOK.
  case SOK as (? & SOK).
  case (REF ROK SOK) as [?].
  constructor; auto.
Qed.

Lemma ris_refines_intro_not_ok m ctx ris sis:
  ~ris_ok ctx ris ->
  (m.(se_ok_equiv) = true -> `sis.(sis_seok) ctx /\ ~sis_ok ctx sis) ->
  ris_refines m ctx ris sis.
Proof.
  intros; constructor; [destruct se_ok_equiv; constructor|]; tauto.
Qed.

Lemma ris_refines_case [m ctx ris sis]:
  ris_refines m ctx ris sis ->
  ris_refines_ok ctx ris sis \/
  (~ris_ok ctx ris /\ (m.(se_ok_equiv) = true -> `sis.(sis_seok) ctx /\ ~sis_ok ctx sis)).
Proof.
  intros [?]. case (Classical_Prop.classic (ris_ok ctx ris)); [|inversion OK_EQUIV0]; intuition (congruence || auto).
Qed.

(**
   This is a crucial lemma that allows to prove a simulation step assuming the stronger
   [ris_refines_ok] relation in the initial state.
   More precisely, it allows to deduce:
         sis0 -----step-----> sis1
          |                     .
          |                     .
     ris_refines           ris_refines
          |                     .
          |                     .
         hrs0 -----step-----> hrs1
   which can be composed, from:
         sis0 -----step-----> sis1
          |                     .
          |                     .
     ris_refines_ok        ris_refines
          |                     .
          |                     .
         hrs0 -----step-----> hrs1
*)
Lemma ris_refines_step [m ctx hrs0 hrs1 sis0 sis1]
  (H : ris_refines m ctx hrs0 sis0)
  (R : ris_ok ctx hrs1 -> ris_ok ctx hrs0)
  (S : sis_okpreserv sis0 sis1)
  (P : forall (RR : ris_refines_ok ctx hrs0 sis0), ris_refines m ctx hrs1 sis1):
  ris_refines m ctx hrs1 sis1.
Proof.
  apply ris_refines_case in H as [RR | (RKO & SRCM)]; auto.
  constructor.
  - destruct se_ok_equiv.
    + case SRCM as (SEOK & SKO); auto.
      constructor.
      * apply S; auto.
      * split. tauto.
        intro SOK. exfalso. apply S in SOK. tauto.
    + constructor. tauto.
  - tauto.
Qed.

Global Hint Resolve wref: core.

Lemma ris_refines_ok_morph [ctx ri si0 si1]:
  sistate_eq ctx si0 si1 ->
  ris_refines_ok ctx ri si0 <-> ris_refines_ok ctx ri si1.
Proof.
  revert si0 si1; symmetric_iff.
  intros si0 si1 EQ []; inversion EQ; constructor; auto.
  - apply EQ_SIS_SEOK; auto.
  - apply (sis_ok_morph EQ); auto.
  - rewrite <- EQ_SIS_SMEM; assumption.
  - intros r.
    rewrite REG_EQ0. apply EQ_SIS_SREG.
Qed.

Lemma ris_refines_morph [m ctx ri si0 si1]:
  sistate_eq ctx si0 si1 ->
  ris_refines m ctx ri si0 ->
  ris_refines m ctx ri si1.
Proof.
  intros EQ []; constructor.
  - eapply ok_equivp_morph; [eassumption | apply EQ | apply (sis_ok_morph EQ) | reflexivity].
  - intros ?. apply (ris_refines_ok_morph EQ). auto.
Qed.

Lemma ris_refines_change_mode m m' ctx ris sis:
  ris_refines m ctx ris sis ->
  implb m'.(se_ok_equiv) m.(se_ok_equiv) = true ->
  ris_refines m' ctx ris sis.
Proof.
  intros [] H; constructor; auto.
  inversion OK_EQUIV0; destruct m'.(se_ok_equiv); simpl.
    1:exfalso; rewrite <- H1 in H; discriminate H.
    all:constructor; tauto.
Qed.

Lemma ris_ok_empty ctx:
  ris_ok ctx ris_empty.
Proof.
  unfold ris_empty; constructor; simpl; solve [constructor|congruence].
Qed.

Lemma ris_refines_ok_empty ctx:
  ris_refines_ok ctx ris_empty sis_empty.
Proof.
  constructor; auto.
  - constructor.
  - apply ris_ok_empty.
  - apply sis_ok_empty.
  - reflexivity.
Qed.
Global Hint Resolve ris_ok_empty ris_refines_ok_empty: sempty.

Local Hint Resolve ROK SOK MEM_EQ REG_EQ: core.
Local Hint Constructors ris_refines: core.

Lemma ris_refines_reg_some [ctx ris sis r sv]
  (RR: ris_refines_ok ctx ris sis)
  (RG: ris r = Some sv):
  exists sv', sis r = Some sv' /\ sval_equiv ctx sv sv'.
Proof.
  apply REG_EQ with (r:=r) in RR.
  rewrite RG in RR.
  inversion RR.
  eauto.
Qed.

Lemma ris_refines_reg_some_si [ctx ris sis r sv]
  (RR: ris_refines_ok ctx ris sis)
  (RG: sis r = Some sv):
  exists sv', ris r = Some sv' /\ sval_equiv ctx sv' sv.
Proof.
  apply REG_EQ with (r:=r) in RR.
  rewrite RG in RR.
  inversion RR.
  eauto.
Qed.

Lemma ris_refines_ok_rmem [ctx ris sis]
  (RR : ris_refines_ok ctx ris sis):
  alive (eval_smem ctx (ris_smem ris)).
Proof.
  destruct RR.
  rewrite MEM_EQ0.
  apply SOK0.
Qed.

(** * refinement of (symbolic) final states *)

Inductive rfval :=
  | Sgoto      (pc: exit)
  | Sreturn    (or : option sval)
  | Scall      (sig:signature) (svos: sval + qualident) (lsv:list_sval) (res:reg) (pc:exit)
  | Stailcall  (sig : signature) (svos : sval + qualident) (lsv : list_sval)
  | Sbuiltin   (ef:external_function) (sargs: list (builtin_arg sval)) (res: builtin_res reg) (pc:exit)
  | Sjumptable (sv: sval) (tbl: list exit).

Definition sfval_of_rsval (rfv : rfval) : sfval :=
  match rfv with
  | Sgoto pc                  => Bgoto pc
  | Sreturn or                => Breturn or
  | Scall sig svos lsv res pc => Bcall sig svos (list_of_lsv lsv) res pc
  | Stailcall sig svos lsv    => Btailcall sig svos (list_of_lsv lsv)
  | Sbuiltin ef sargs res pc  => Bbuiltin ef sargs res pc
  | Sjumptable sv tbl         => Bjumptable sv tbl
  end.

Definition rfv_refines (ctx : iblock_common_context) (rfv : rfval) (sfv : sfval) : Prop :=
  sfv_simu ctx (sfval_of_rsval rfv) sfv.

(* The symbolic final states are implemented as tree, whose internal nodes are conditions. *)
Inductive rstate :=
  | Sfinal (sis: ristate) (rfv: rfval) (annot : meminv_annot_t)
  | Scond  (cond: condition) (args: list_sval) (ifso ifnot: rstate)
 .

Definition routcome := poutcome ristate rfval.

Definition error_routcome : routcome := sout ris_error (Sreturn None).
Definition error_rstate : rstate := Sfinal ris_error (Sreturn None) None.

Fixpoint get_routcome ctx (rs : rstate): routcome :=
  match rs with
  | Sfinal sis sfv _ => sout sis sfv
  | Scond cond args ifso ifnot =>
      match eval_scondition ctx cond args with
      | Some b => get_routcome ctx (if b then ifso else ifnot)
      | None   => error_routcome
      end
  end.

(** Lifting the refinement to final states *)

Inductive rout_refines (ctx : iblock_common_context) (P : ristate -> sistate -> Prop)
  : routcome -> soutcome -> Prop :=
  rout_refines_intro (ris : ristate) (rfv : rfval) (sis : sistate) (sfv : sfval)
      (RST_RR  : P ris sis)
      (RST_RFV : ris_ok ctx ris -> rfv_refines ctx rfv sfv)
  : rout_refines ctx P (sout ris rfv) (sout sis sfv).

Lemma elim_rout_refines ctx P ris rfv sis sfv:
  rout_refines ctx P (sout ris rfv) (sout sis sfv) ->
  P ris sis /\ (ris_ok ctx ris -> sfv_simu ctx (sfval_of_rsval rfv) sfv).
Proof.
  inversion 1; tauto.
Qed.

Definition rst_refines_ok ctx (rs : rstate) (ss : sstate) :=
  rout_refines ctx (ris_refines_ok ctx) (get_routcome ctx rs) (get_soutcome ctx ss).

Definition rst_refines (m : se_mode) ctx (rs : rstate) (ss : sstate) :=
  rout_refines ctx (ris_refines m ctx) (get_routcome ctx rs) (get_soutcome ctx ss).

Lemma ris_refines_step_rst [m : se_mode] [ctx : iblock_common_context] 
          [hrs0 : ristate] [rst1 : rstate] [sis0 : sistate] [ss1 : sstate]
  (H : ris_refines m ctx hrs0 sis0)
  (R : ris_ok ctx (get_routcome ctx rst1).(_sis) -> ris_ok ctx hrs0)
  (S : sis_okpreserv sis0 (get_soutcome ctx ss1).(_sis))
  (P : ris_refines_ok ctx hrs0 sis0 -> rst_refines m ctx rst1 ss1):
  rst_refines m ctx rst1 ss1.
Proof.
  unfold rst_refines in *.
  destruct get_routcome, get_soutcome.
  constructor.
  - apply (ris_refines_step H); auto.
    intro H'. specialize (P H'). inversion P. auto.
  - intro ROK.
    apply R in ROK as R0.
    apply (ok_ref R0) in H.
    specialize (P H). inversion P. auto.
Qed.

Lemma rout_refines_error m ctx sis
  (HY : `sis.(sis_seok) ctx):
  rout_refines ctx (ris_refines m ctx) error_routcome (error_soutcome sis).
Proof.
  constructor.
  - apply ris_refines_intro_not_ok; simpl; [|split];
    auto using ris_error_not_ok, error_sis_not_ok.
  - intro; ecase ris_error_not_ok; eauto.
Qed.

Lemma wrst_ref ctx rs ss:
  rst_refines_ok ctx rs ss ->
  forall m, rst_refines m ctx rs ss.
Proof.
  unfold rst_refines.
  inversion 1; constructor; auto.
Qed.

(** * Simulation relation on symbolic final values *)

Definition rfv_simu (rfv1 rfv2: rfval): Prop := rfv1 = rfv2.

Lemma rfv_simu_correct rfv1 rfv2 ctx sfv1 sfv2: 
  rfv_simu rfv1 rfv2 ->
  rfv_refines ctx rfv1 sfv1 ->
  rfv_refines ctx rfv2 sfv2 ->
  sfv_simu ctx sfv1 sfv2.
Proof.
  unfold rfv_simu, rfv_refines; intros -> REF1 REF2.
  set (sfv := sfval_of_rsval _) in REF1, REF2; clearbody sfv.
  destruct REF1; inv REF2; simpl; econstructor; eauto;
  (etransitivity; [symmetry|]; eassumption).
Qed.

(** ** Relation between the implementation states for common operations *)

Record ris_rel (m : se_mode) (ris0 ris1 : ristate) := {
  RRL_INPUT: ris0.(ris_input_init) = ris1.(ris_input_init);
  (* This property states that the operations are strict
     (if executed on an error state, they outputs an error state) *)
  RRL_OK:    forall ctx, ris_ok ctx ris1 -> ris_ok ctx ris0;
  (* When [se_ok_check] is set, the implementation should abort instead of (potentially)
     returning an error state from a correct state *)
  RRL_OK_SI: m.(se_ok_check) = true ->
             forall ctx, ris_ok ctx ris0 -> ris_ok ctx ris1;
}.

Global Instance ris_rel_PreOrder {m : se_mode}: PreOrder (ris_rel m).
Proof.
  constructor.
  - constructor; solve [reflexivity|tauto].
  - intros ? ? ? [?] [?]; constructor; eauto; etransitivity; eauto.
Qed.

