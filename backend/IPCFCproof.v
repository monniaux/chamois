(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Protectedright VERIMAG. All rights reserved.              *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib List Maps Integers.
Import ListNotations.
Require Import AST Linking Smallstep.
Require Import Globalenvs Values.
Require Import Op Registers Memory.
Require Import RTL RTLtyping.
Require Import CFC IPCFC IPCFCspec.

Section match_def. (* Defmaps *)

Definition is_transf_function_protected (p: RTL.program) id f f' : Prop :=
  exists internals,
    (forall id, internals!.id <> None -> exists f, In (id, Gfun (Internal f)) (prog_defs p))
    /\ transf_function_protected internals id f = Errors.OK f'.

Inductive match_def (p tp: RTL.program) (id: qualident) : Prop :=
| match_def_none1 :
    (prog_defmap p)!.id = None ->
    (prog_defmap tp)!.id = None ->
    match_def p tp id
| match_def_none2 : forall id' f f',
    (prog_defmap p)!.id = None ->
    harden_name id' = Errors.OK id ->
    (prog_defmap p)!.id' = Some (Gfun (Internal f)) ->
    is_transf_function_protected p id' f f' ->
    (prog_defmap tp)!.id = Some (Gfun (Internal f')) ->
    match_def p tp id
| match_def_var : forall v,
    (prog_defmap p)!.id = Some (Gvar v) ->
    (prog_defmap tp)!.id = Some (Gvar v) ->
    match_def p tp id
| match_def_external : forall ef,
    (prog_defmap p)!.id = Some (Gfun (External ef)) ->
    (prog_defmap tp)!.id = Some (Gfun (External ef)) ->
    match_def p tp id
| match_def_internal : forall id' f f1 f2,
    harden_name id = Errors.OK id' ->
    (prog_defmap p)!.id = Some (Gfun (Internal f)) ->
    transf_function_unprotected id f = Errors.OK f1 ->
    (prog_defmap tp)!.id = Some (Gfun (Internal f1)) ->
    is_transf_function_protected p id f f2 ->
    (prog_defmap tp)!.id' = Some (Gfun (Internal f2)) ->
    match_def p tp id.
End match_def.

Record match_prog (p tp: program) : Prop := {
    match_prog_main: tp.(prog_main) = p.(prog_main);
    match_prog_public: tp.(prog_public) = p.(prog_public);
    match_prog_def: forall id, match_def p tp id;
    match_prog_wt: wt_program p;
    match_prog_norepet1: list_norepet (prog_defs_names p);
    match_prog_norepet2: list_norepet (prog_defs_names tp);
    match_prog_npref: forall id, In id (map fst (prog_defs p)) -> qualident_not_prefix id ipcfc_pre;
    match_prog_npref_pub: forall id, In id (prog_public p) -> qualident_not_prefix id ipcfc_pre
  }.

Lemma transf_program_defs_norepet : forall prog tprog,
    transf_program prog = Errors.OK tprog ->
    list_norepet (map fst (prog_defs tprog)).
Proof.
  intros * TR.
  unfold transf_program, transform_program in TR. Errors.monadInv1 TR. simpl in *.
  clear EQ1.
  destruct x1. apply check_norepet_spec in EQ0.
  apply Errors.mmap_inversion in EQ. apply Errors.mmap_inversion in EQ3.
  assert (Forall (fun id => qualident_not_prefix id ipcfc_pre) (map fst (prog_defs prog))) as NPREF.
  { apply Forall_forall; intros.
    eapply list_forall2_in_left in EQ; eauto. destruct EQ as (?&_&BIND).
    destruct (qualident_eq_prefix _ _) eqn:QI; try congruence.
    apply qualident_eq_not_prefix; auto. }
  clear EQ EQ2.
  rewrite map_app. apply list_norepet_app. repeat split.
  - induction EQ3; intros; simpl in *; inv NPREF; inv EQ0; constructor; auto.
    + intros IN2. destruct a1, b1 as [[]]; simpl in *.
      assert (q0 = q); [|clear H]; subst.
      { destruct g as [[]|]; Errors.monadInv1 H; simpl in *; auto. }
      repeat apply in_map_iff in IN2 as ((?&?)&?&IN2); simpl in *; subst.
      eapply list_forall2_in_right in EQ3; eauto. destruct EQ3 as ((?&?)&?&EQ).
      assert (q0 = q); [|clear EQ]; subst.
      { destruct g2 as [[]|]; Errors.monadInv1 EQ; simpl in *; auto. }
      eapply H4, in_map_iff; do 2 esplit; eauto; auto.
  - induction EQ3; intros; simpl in *; inv NPREF; inv EQ0; [constructor|].
    destruct b1 as (?&[(?&?)|]); simpl; auto. constructor; auto.
    + intros IN2. destruct a1; simpl in *.
      assert (harden_name q0 = Errors.OK q) as HARD1; [|clear H].
      { destruct g0 as [[]|]; Errors.monadInv1 H; simpl in *; auto. }
      apply in_map_iff in IN2 as ((?&?)&?&IN2); simpl in *; subst.
      apply map_filter_In in IN2 as ((?&?)&F&IN2); simpl in *; subst.
      eapply list_forall2_in_right in EQ3; eauto. destruct EQ3 as ((?&?)&?&EQ).
      assert (harden_name q1 = Errors.OK q) as HARD2; [|clear EQ].
      { destruct g2 as [[]|]; Errors.monadInv1 EQ; simpl in *; auto. }
      eapply harden_name_inj in HARD1; eauto; subst.
      eapply H4, in_map_iff; do 2 esplit; eauto; auto.
  - intros ?? IN1 IN2 ?; subst.
    repeat apply in_map_iff in IN1 as ((?&?)&?&IN1); simpl in *; subst.
    apply in_map_iff in IN2 as ((?&?)&?&IN2); simpl in *; subst.
    apply map_filter_In in IN2 as ((?&?)&IN2&F); simpl in *; subst.
    eapply list_forall2_in_right in IN1; [|eauto]. destruct IN1 as ((?&?)&?&M1).
    eapply list_forall2_in_right in IN2; [|eauto]. destruct IN2 as ((?&?)&?&M2).
    destruct g2 as [[|]|]; Errors.monadInv1 M2.
    destruct g1 as [[|]|]; Errors.monadInv1 M1.
    + eapply harden_name_not_twice in EQ; eauto.
    + eapply Forall_forall, harden_name_qualident_prefix in NPREF; eauto.
      eapply in_map_iff; do 2 esplit; [|eapply H]; auto.
    + eapply Forall_forall, harden_name_qualident_prefix in NPREF; eauto.
      eapply in_map_iff; do 2 esplit; [|eapply H]; auto.
Qed.

Lemma transf_program_match:
  forall prog tprog, transf_program prog = Errors.OK tprog -> match_prog prog tprog.
Proof.
  intros * TR.
  apply transf_program_defs_norepet in TR as ND2.
  Local Ltac monadInv TR :=
    unfold transf_program, transform_program in TR;
    Errors.monadInv1 TR; simpl in *;
    match goal with
    | H:Errors.mmap _ _ = Errors.OK _ |- _ => apply Errors.mmap_inversion in H
    end.

  assert (list_norepet (prog_defs_names prog)) as ND1.
  { monadInv TR. destruct x1. apply check_norepet_spec in EQ0. auto. }
  assert (forall id,
             (internals prog)!.id <> None ->
             exists f, In (id, Gfun (Internal f)) (prog_defs prog)) as INTERNALS.
  { monadInv TR.
    - intros * INTERN.
      destruct ((internals prog)!.id) eqn:INTERN'; [|congruence]. unfold internals in INTERN'.
      apply QITree_Properties.in_of_list, map_filter_In in INTERN' as ((?&[[|]|])&IN1&F); inv F; eauto.
    (* - intros (?&IN). destruct ((internals prog)!.id) eqn:INTERN'; [congruence|exfalso]. unfold internals in INTERN'. *)
    (*   apply QITree_Properties.not_in_of_list in INTERN'. *)
    (*   apply INTERN', in_map_iff. eexists (_, _); simpl; split; eauto. *)
    (*   apply map_filter_In. do 2 esplit; eauto. *)
  }

  econstructor; eauto; monadInv TR; auto.
  - (* defs *)
    intros *. destruct ((QITree_Properties.of_list (prog_defs prog))!.id) as [[[]|]|] eqn:FIND1.
    all:try
          (apply QITree_Properties.in_of_list in FIND1 as IN2;
           eapply list_forall2_in_left in IN2; eauto;
           destruct IN2 as (?&(IN2&BIND)); try Errors.monadInv1 BIND).
    + (* internal *)
      eapply match_def_internal; eauto.
      1,3:eapply QITree_Properties.of_list_norepet, in_app_iff; [auto|].
      * left. apply in_map_iff; do 2 esplit; eauto; auto.
      * right. apply map_filter_In; do 2 esplit; eauto; simpl; auto.
      * do 2 esplit; eauto.
    + (* external *)
      eapply match_def_external; eauto.
      eapply QITree_Properties.of_list_norepet, in_app_iff; [auto|].
      left. apply in_map_iff; do 2 esplit; eauto; auto.
    + (* var *)
      eapply match_def_var; eauto.
      eapply QITree_Properties.of_list_norepet, in_app_iff; [auto|].
      left. apply in_map_iff; do 2 esplit; eauto; auto.
    + (* none1 *)
      rewrite <-QITree_Properties.not_in_of_list in FIND1.
      destruct (in_dec QualIdent.eq id (map fst (map fst x3 ++ map_filter snd x3))); auto.
      2:{ apply match_def_none1; unfold prog_defmap; rewrite <-QITree_Properties.not_in_of_list; auto. }
      apply in_map_iff in i as ((?&?)&?&IN); subst.
      apply in_app_iff in IN as [IN|IN].
      * apply in_map_iff in IN as ((?&?)&?&IN); simpl in *; subst.
        eapply list_forall2_in_right in IN; eauto.
        destruct IN as ((?&[[|]|])&(IN1&BIND)); Errors.monadInv1 BIND; simpl in *.
        all:contradict FIND1; apply in_map_iff; do 2 esplit; eauto; simpl; auto.
      * apply map_filter_In in IN as IN'. destruct IN' as (((?&?)&?)&F&?); simpl in *; subst.
        eapply list_forall2_in_right in F; eauto.
        destruct F as ((?&[[|]|])&(IN1&BIND)); Errors.monadInv1 BIND; simpl in *.
        eapply match_def_none2; eauto.
        1:apply QITree_Properties.not_in_of_list; auto.
        1,3:apply QITree_Properties.of_list_norepet; eauto.
        apply in_app_iff; eauto.
        do 2 esplit; eauto.
  - destruct x2. apply type_program_correct; auto.
  - intros * IN.
    eapply Errors.mmap_inversion, list_forall2_in_left in EQ as (?&?&?); eauto.
    destruct (qualident_eq_prefix _ _) eqn:QI; [congruence|].
    now apply qualident_eq_not_prefix.
  - intros * IN.
    eapply Errors.mmap_inversion, list_forall2_in_left in EQ1 as (?&?&?); eauto.
    destruct (qualident_eq_prefix _ _) eqn:QI; [congruence|].
    now apply qualident_eq_not_prefix.
Qed.

(** Properties of match_prog *)

Lemma of_succ_nat_pred_id : forall p,
    Pos.of_succ_nat (Nat.pred (Pos.to_nat p)) = p.
Proof.
  intros.
  destruct p; auto.
  1,2:rewrite <-Pos2Nat.inj_pred, Pos2SuccNat.id_succ, Pos.succ_pred; auto; lia.
Qed.

Lemma match_prog_var p tp (TRANSL: match_prog p tp) :
  forall id v,
    (prog_defmap p)!.id = Some (Gvar v) <->
    (prog_defmap tp)!.id = Some (Gvar v).
Proof.
  intros *.
  specialize (match_prog_def _ _ TRANSL id) as DEF.
  inv DEF; split; intros * FIND; try congruence.
Qed.

Lemma match_prog_qualident_is_prefix : forall p tp id,
    match_prog p tp ->
    In id (prog_defs_names tp) ->
    ~In id (prog_defs_names p) ->
    ~qualident_not_prefix id ipcfc_pre.
Proof.
  intros * MATCH IN NIN. contradict NIN.
  eapply in_map_iff in IN as ((?&?)&?&IN); subst; simpl.
  apply prog_defmap_norepet in IN; [|eapply match_prog_norepet2; eauto].
  specialize (match_prog_def _ _ MATCH q) as DEF.
  inv DEF; try congruence.
  2-4:eapply in_map_iff; do 2 esplit; eauto using in_prog_defmap; simpl; auto.
  exfalso. eapply harden_name_qualident_prefix; eauto.
Qed.

Ltac qualident_not_prefix id :=
  unfold prog_defmap in *;
  (match goal with
   | H1:QITree.get id (QITree_Properties.of_list (prog_defs ?p)) = Some _,
       H2:forall id, In id (map fst (prog_defs ?p)) -> _ |- _ =>
       eapply H2, in_map_iff; do 2 esplit; [|eauto using in_prog_defmap]; auto
   end).

Section IPCFC.

Fact fold_max_ge : forall xs x0,
    Forall (Pos.ge (fold_left Pos.max xs x0)) xs.
Proof.
  induction xs; simpl; constructor; auto.
  clear IHxs.
  assert (forall x, fold_left Pos.max xs x >= x)%positive as GE.
  { induction xs; intros; simpl; try lia.
    specialize (IHxs (Pos.max x a0)). lia. }
  specialize (GE (Pos.max x0 a)). lia.
Qed.

Variable p: program.
Variable tp: program.
Hypothesis TRANSL: match_prog p tp.
Let ge := Genv.globalenv p.
Let tge := Genv.globalenv tp.

(** Static properties *)

Lemma match_prog_harden_name_inv : forall id id' g,
    harden_name id = Errors.OK id' ->
    (prog_defmap tp)!.id' = Some g ->
    exists f, (prog_defmap p)!.id = Some (Gfun (Internal f)).
Proof.
  intros * HARD FIND.
  inv TRANSL.
  specialize (match_prog_def0 id) as D.
  specialize (match_prog_def0 id') as D'. inv D'.
  - congruence.
  - eapply harden_name_inj in HARD; eauto; subst. eauto.
  - exfalso. eapply harden_name_qualident_prefix; eauto.
    qualident_not_prefix id'.
  - exfalso. eapply harden_name_qualident_prefix; eauto.
    qualident_not_prefix id'.
  - exfalso. eapply harden_name_not_twice in HARD; eauto.
Qed.

Lemma transf_unprotected_sig:
  forall id f f',
    transf_function_unprotected id f = Errors.OK f' ->
    fn_sig f' = fn_sig f.
Proof.
  intros * TR.
  unfold transf_function_unprotected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

Lemma transf_protected_sig internals:
  forall id f f',
    transf_function_protected internals id f = Errors.OK f' ->
    fn_sig f' = transf_sig (fn_sig f).
Proof.
  intros * TR.
  unfold transf_function_protected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

Lemma transf_unprotected_params :
  forall id f f',
    transf_function_unprotected id f = Errors.OK f' ->
    fn_params f' = fn_params f.
Proof.
  intros * TR.
  unfold transf_function_unprotected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

Lemma transf_protected_params internals:
  forall id f f',
    transf_function_protected internals id f = Errors.OK f' ->
    fn_params f' = (gsr f)::(rts f)::fn_params f.
Proof.
  intros * TR.
  unfold transf_function_protected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

Fact transf_unprotected_stacksize : forall id f f',
    transf_function_unprotected id f = Errors.OK f' ->
    fn_stacksize f' = size_chunk Mint32.
Proof.
  intros * TR.
  unfold transf_function_unprotected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

Fact transf_protected_stacksize internals : forall id f f',
    transf_function_protected internals id f = Errors.OK f' ->
    fn_stacksize f' = fn_stacksize f.
Proof.
  intros * TR.
  unfold transf_function_protected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND; inv TR. reflexivity.
Qed.

(** Public symbols *)

Fact prog_public_iff : forall id v,
    Genv.find_symbol (Genv.globalenv p) id = Some v ->
    In id (filter (fun x1 : QualIdent.t => in_dec QualIdent.eq x1 (map fst (prog_defs p))) (prog_public p))
    <-> In id (prog_public p).
Proof.
  intros * SYMB1. split; intros.
  + apply filter_In in H as (IN&_); auto.
  + apply filter_In; split; auto.
    destruct (in_dec _ _); auto. exfalso. apply n.
    apply Genv.find_symbol_inversion in SYMB1; auto.
Qed.

Lemma public_symbol_preserved:
  forall id,
    Senv.public_symbol (symbolenv (semantics tp)) id = Senv.public_symbol (symbolenv (semantics p)) id.
Proof.
  intros. inv TRANSL.
  unfold Senv.public_symbol, symbolenv; simpl.
  unfold Genv.public_symbol.
  rewrite ? Genv.globalenv_public, match_prog_public0; simpl.
  specialize (match_prog_def0 id) as D. inv D.
  - apply Genv.find_def_symbol_None in H.
    apply Genv.find_def_symbol_None in H0.
    now rewrite H, H0.
  - apply Genv.find_def_symbol_None in H.
    rewrite H.
    destruct (Genv.find_symbol (Genv.globalenv tp) id); auto.
    destruct (in_dec _ _); auto.
    exfalso. apply match_prog_npref_pub0 in i.
    eapply harden_name_qualident_prefix; eauto.
  - apply Genv.find_def_symbol in H as (?&SYMB1&DEF1).
    apply Genv.find_def_symbol in H0 as (?&SYMB2&DEF2).
    setoid_rewrite SYMB1. setoid_rewrite SYMB2. reflexivity.
  - apply Genv.find_def_symbol in H as (?&SYMB1&DEF1).
    apply Genv.find_def_symbol in H0 as (?&SYMB2&DEF2).
    setoid_rewrite SYMB1. setoid_rewrite SYMB2. reflexivity.
  - apply Genv.find_def_symbol in H0 as (?&SYMB1&DEF1).
    apply Genv.find_def_symbol in H2 as (?&SYMB2&DEF2).
    setoid_rewrite SYMB1. setoid_rewrite SYMB2. reflexivity.
Qed.

(** Relating [Genv.find_symbol] operations in the unprotected and transformed program *)

Lemma transform_find_symbol_1:
  forall id b,
  Genv.find_symbol ge id = Some b -> exists b', Genv.find_symbol tge id = Some b'.
Proof.
  intros.
  assert (A: exists g, (prog_defmap p)!.id = Some g).
  { apply prog_defmap_dom. eapply Genv.find_symbol_inversion; eauto. }
  destruct A as (g & P).
  specialize (match_prog_def _ _ TRANSL id) as DEF.
  inv DEF; try congruence.
  all:eapply Genv.find_symbol_exists, in_prog_defmap; eauto.
Qed.

Lemma find_funct_ptr_unprotected:
  forall id b f,
    Genv.find_symbol ge id = Some b ->
    Genv.find_funct_ptr ge b = Some f ->
  exists b',
    Genv.find_symbol tge id = Some b'
    /\ match f with
      | Internal f =>
          exists f', transf_function_unprotected id f = Errors.OK f' /\
                     Genv.find_funct_ptr tge b' = Some (Internal f')
      | External f => Genv.find_funct_ptr tge b' = Some (External f)
      end.
Proof.
  intros * SYMB FUNC'.
  unfold Genv.find_funct_ptr in *.
  destruct (Genv.find_def _ _) as [[|]|] eqn:FUNC; inv FUNC'.
  assert ((prog_defmap p)!.id = Some (Gfun f)) as DEFMAP.
  { subst ge. apply Genv.find_def_symbol. eauto. }
  specialize (match_prog_def _ _ TRANSL id) as DM.
  destruct f; inv DM; try congruence;
    repeat
      match goal with
      | H1: ?x = Some _, H2: ?x = Some _ |- _ =>
          rewrite H1 in H2; inv H2
      | H:(prog_defmap tp)!.id = Some _ |- _ =>
          apply Genv.find_def_symbol in H as (?&SYMB'&FUNC')
      end;
    subst tge; repeat esplit; eauto;
    now setoid_rewrite FUNC'.
Qed.

Lemma find_funct_ptr_protected :
  forall id b f,
    Genv.find_symbol ge id = Some b ->
    Genv.find_funct_ptr ge b = Some f ->
    match f with
    | Internal f =>
        exists id' b' f',
          harden_name id = Errors.OK id'
          /\ is_transf_function_protected p id f f'
          /\ Genv.find_symbol tge id' = Some b'
          /\ Genv.find_funct_ptr tge b' = Some (Internal f')
      | External f => True
      end.
Proof.
  intros * SYMB FUNC'. inversion TRANSL.
  unfold Genv.find_funct_ptr in *.
  destruct (Genv.find_def _ _) as [[|]|] eqn:FUNC; inv FUNC'.
  assert ((prog_defmap p)!.id = Some (Gfun f)) as DEFMAP.
  { subst ge. apply Genv.find_def_symbol. eauto. }
  specialize (match_prog_def _ _ TRANSL id) as DM.
  destruct f; inv DM; try congruence;
    repeat
      match goal with
      | H1: ?x = Some _, H2: ?x = Some _ |- _ =>
          rewrite H1 in H2; inv H2
      | H:(prog_defmap tp)!._ = Some _ |- _ =>
          apply Genv.find_def_symbol in H as (?&SYMB'&FUNC')
      end;
    subst tge; repeat (esplit; eauto).
    now setoid_rewrite FUNC'.
Qed.

(** ** Semantic correctness *)

(** Memory injection *)

Inductive match_gdef id : globdef fundef unit -> globdef fundef unit -> Prop :=
| match_gdef_var : forall v,
    match_gdef id (Gvar v) (Gvar v)
| match_gdef_external : forall f,
    match_gdef id (Gfun (External f)) (Gfun (External f))
| match_gdef_internal : forall id' f f' fc' b,
    harden_name id = Errors.OK id' ->
    transf_function_unprotected id f = Errors.OK f' ->
    is_transf_function_protected p id f fc' ->
    Genv.find_symbol tge id' = Some b ->
    Genv.find_def tge b = Some (Gfun (Internal fc')) ->
    match_gdef id (Gfun (Internal f)) (Gfun (Internal f')).

Open Scope Z.

Record meminj_preserves_globals (f: meminj) : Prop := {
  symbols_inject_1: forall id b b' delta,
    f b = Some(b', delta) -> Genv.find_symbol ge id = Some b ->
    delta = 0 /\ Genv.find_symbol tge id = Some b';
  symbols_inject_2: forall id b,
    Genv.find_symbol ge id = Some b ->
    exists b', Genv.find_symbol tge id = Some b' /\ f b = Some(b', 0);
  (* symbols_inject_3: forall id b', *)
  (*   Genv.find_symbol tge id = Some b' -> *)
  (*   exists b, Genv.find_symbol ge id = Some b /\ f b = Some(b', 0); *)
  defs_inject: forall id b b' delta gd,
      Genv.find_symbol ge id = Some b ->
      Genv.find_def ge b = Some gd ->
      f b = Some(b', delta) ->
      exists gd',
        Genv.find_symbol tge id = Some b'
        /\ Genv.find_def tge b' = Some gd'
        /\ match_gdef id gd gd'
        /\ delta = 0;
  defs_rev_inject: forall id b b' delta gd,
      Genv.find_symbol tge id = Some b' ->
      Genv.find_def tge b' = Some gd ->
      f b = Some(b', delta) ->
      exists gd',
        Genv.find_def ge b = Some gd'
        /\ match_gdef id gd' gd
        /\ delta = 0
}.

Lemma globals_symbols_inject:
  forall j, meminj_preserves_globals j -> Events.symbols_inject j ge tge.
Proof.
  intros.
  assert (E1: Genv.genv_public ge = p.(prog_public)).
  { apply Genv.globalenv_public. }
  assert (E2: Genv.genv_public tge = p.(prog_public)).
  { unfold tge; rewrite Genv.globalenv_public. eapply match_prog_public; eauto. }
  split; [|split;[|split]]; intros.
  + simpl; unfold Genv.public_symbol; rewrite E1, E2.
    destruct (Genv.find_symbol ge id) as [b|] eqn:TFS.
    * exploit symbols_inject_2; eauto. intros (? & FS & INJ). rewrite FS. auto.
    * destruct (Genv.find_symbol tge id) as [b'|] eqn:FS; auto.
      destruct (in_dec QualIdent.eq id (prog_public p)); simpl; auto.
      exfalso.
      eapply match_prog_npref_pub in i; eauto.
      apply Genv.find_symbol_inversion in FS.
      eapply match_prog_qualident_is_prefix; eauto.
      intros IN. apply in_map_iff in IN as ((?&?)&?&IN); subst; simpl in *.
      apply Genv.find_symbol_exists in IN as (?&FIND). fold ge in FIND. congruence.
  + eapply symbols_inject_1; eauto.
  + simpl in *; unfold Genv.public_symbol in H0.
    destruct (Genv.find_symbol ge id) as [b|] eqn:FS; try discriminate.
    rewrite E1 in H0.
    destruct (in_dec QualIdent.eq id (prog_public p)); try discriminate. inv H1.
    exploit symbols_inject_2; eauto.
    intros (b' & A & B); exists b'; auto.
  + simpl. unfold Genv.block_is_volatile.
    destruct (Genv.find_var_info ge b1) as [gv|] eqn:V1.
    * rewrite Genv.find_var_info_iff in V1.
      exploit Genv.find_def_inversion_symbol; eauto using match_prog_norepet1.
      intros (?&S1).
      exploit defs_inject; eauto. intros (? & SYMB & DEF & MATCH & DELTA). inv MATCH.
      rewrite <- Genv.find_var_info_iff in DEF. now rewrite DEF.
    * destruct (Genv.find_var_info tge b2) as [gv|] eqn:V2; auto.
      rewrite Genv.find_var_info_iff in V2.
      exploit Genv.find_def_inversion_symbol; eauto using match_prog_norepet2.
      intros (?&S2).
      exploit defs_rev_inject; eauto. intros (? & DEF & MATCH & DELTA). inv MATCH.
      rewrite <- Genv.find_var_info_iff in DEF. congruence.
Qed.

Fact ptrofs_add_repr_zero : forall x,
  Ptrofs.add x (Ptrofs.repr 0) = x.
Proof.
  intros.
  unfold Ptrofs.add. rewrite Ptrofs.unsigned_repr, Z.add_0_r, Ptrofs.repr_unsigned; auto.
  specialize (Ptrofs.unsigned_range_2 Ptrofs.zero) as (?&?). lia.
Qed.

Lemma symbol_address_inject : forall j id ofs,
    meminj_preserves_globals j ->
    Val.inject j (Genv.symbol_address ge id ofs) (Genv.symbol_address tge id ofs).
Proof.
  intros * PRES. unfold Genv.symbol_address.
  destruct (Genv.find_symbol _ _) eqn:FIND; [|auto].
  eapply symbols_inject_2 in FIND as (?&FIND'&INJ); [|eauto].
  rewrite FIND'. econstructor; eauto.
  now rewrite ptrofs_add_repr_zero.
Qed.

(** State relation *)

Definition match_regs (fn : function) j (rs rs' : regset) :=
    (forall r, (r <= RTL.max_reg_function fn)%positive -> Val.inject j rs#r rs'#r).

Definition match_gsr gsr rs' m m' inj bgsr vgsr :=
  rs' # gsr = Vptr bgsr Ptrofs.zero
  /\ Mem.valid_access m' Mint32 bgsr 0 Writable
  /\ Mem.load Mint32 m' bgsr 0 = Some (Vint vgsr)
  /\ (forall delta, Events.loc_out_of_reach inj m bgsr delta).

(** match_stacks with latest call unprotected *)
Inductive match_stacks_unprotected (m m': mem) (j: meminj):
  list stackframe -> list stackframe -> block -> block -> Prop :=
| match_stacks_unprot_nil: forall bound bound',
    (* initialization *)
    meminj_preserves_globals j ->
    Ple (Genv.genv_next ge) bound -> Ple (Genv.genv_next tge) bound' ->
    match_stacks_unprotected m m' j [] [] bound bound'
| match_stacks_unprot_cons:
  (* protected -> unprotected *)
  forall res id id' f f' sp sp' pc rs rs' stk stk' bound bound' bgsr vgsr vgsr'
    (REG_OK : (res <= max_reg_function f)%positive)
    (HARDEN: harden_name id = Errors.OK id')
    (TR: is_transf_function_protected p id f f')
    (STACKS: match_stacks_protected m m' j stk stk' sp sp' id' (sig_res (fn_sig f)) bgsr vgsr)
    (SPINJ: j sp = Some(sp', 0))
    (REGINJ: match_regs f j rs rs')
    (BELOW: Plt sp bound)
    (TBELOW: Plt sp' bound')
    (GSR: match_gsr (gsr f) rs' m m' j bgsr vgsr')
    (GSRBELOW: Plt bgsr bound')
    (GSRV: rs' # (gsrv f) = Vint vgsr')
    (RTS: rs' # (rts f) = Vint (Int.xor vgsr vgsr')),
    match_stacks_unprotected m m' j (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk)
      (Stackframe res f' (Vptr sp' Ptrofs.zero) pc rs' :: stk')
      bound bound'

(** match_stacks with latest call protected *)
with match_stacks_protected (m m': mem) (j: meminj):
  list stackframe -> list stackframe -> block -> block -> qualident -> rettype -> block -> int -> Prop :=
| match_stacks_prot_both:
  (* protected -> protected *)
  forall res id id' f f' sp sp' pc pc' rs rs' stk stk' bound bound' pcexit pcxor2 pccheck pcstore pcabort cid cid' rty bgsr vgsr vgsr'
    (REG_OK : (res <= max_reg_function f)%positive)
    (HARDEN1: harden_name cid = Errors.OK cid')
    (TR: is_transf_function_protected p cid f f')
    (HARDEN2: harden_name id = Errors.OK id')
    (STACKS: match_stacks_protected m m' j stk stk' sp sp' cid' (sig_res (fn_sig f)) bgsr vgsr')
    (SPINJ: j sp = Some(sp', 0))
    (REGINJ: match_regs f j rs rs')
    (BELOW: Plt sp bound)
    (TBELOW: Plt sp' bound')
    (GSR: rs' # (gsr f) = Vptr bgsr Ptrofs.zero)
    (GSRBELOW: Plt bgsr bound')
    (GSRV: rs' # (gsrv f) = Vint vgsr)
    (RTS: rs' # (rts f) = Vint (Int.xor vgsr' vgsr))
    (LOAD: (fn_code f') ! pc' = Some (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr f] (tmp1 f) pcexit))
    (EXITS: sig_spec hash_exit_sig (fn_code f') pcexit id' (tmp2 f) pcxor2)
    (XOR2: (fn_code f') ! pcxor2 = Some (mk_xor [tmp1 f; tmp2 f] (tmp1 f) pccheck))
    (CHECK: (fn_code f') ! pccheck = Some (mk_cond [tmp1 f; gsrv f] pcabort pcstore (Some false)))
    (STORE: (fn_code f') ! pcstore = Some (Istore Mint32 (Aindexed Ptrofs.zero) [gsr f] (gsrv f) pc)),
    match_stacks_protected m m' j (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: stk)
      (Stackframe res f' (Vptr sp' Ptrofs.zero) pc' rs' :: stk')
      bound bound' id' rty bgsr vgsr
(* unprotected -> protected *)
| match_stacks_prot_right:
  forall id id' f f' pc' rs' sp' stk stk' bound bound' pcexit pcxor2 pccheck pcstore pcret pcabort bgsr vgsr
    (* (REG_OK : (res <= max_reg_function f)%positive) *)
    (HARDEN: harden_name id = Errors.OK id')
    (TR: transf_function_unprotected id f = Errors.OK f')
    (STACKS: match_stacks_unprotected m m' j stk stk' bound sp')
    (TBELOW: Plt sp' bound')
    (SPPERM: Mem.range_perm m' sp' 0 (fn_stacksize f') Cur Freeable)
    (SPOUT: forall off, 0 <= off < size_chunk Mint32 -> Events.loc_out_of_reach j m sp' off)
    (GSR: rs' # (gsr f) = Vptr bgsr Ptrofs.zero)
    (GSRABOVE: Ple sp' bgsr)
    (GSRBELOW: Plt bgsr bound')
    (GSRV: rs' # (gsrv f) = Vint vgsr)
    (LOAD: (fn_code f') ! pc' = Some (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr f] (rts f) pcexit))
    (EXITS: sig_spec hash_exit_sig (fn_code f') pcexit id' (tmp1 f) pcxor2)
    (XOR2: (fn_code f') ! pcxor2 = Some (mk_xor [rts f; tmp1 f] (rts f) pccheck))
    (CHECK: (fn_code f') ! pccheck = Some (mk_cond [rts f; gsrv f] pcabort pcstore (Some false)))
    (STORE: (fn_code f') ! pcstore = Some (Istore Mint32 (Aindexed Ptrofs.zero) [gsr f] (gsrv f) pcret))
    (RET: (fn_code f') ! pcret = Some (Ireturn (match sig_res (fn_sig f) with Tvoid => None | _ => Some (tmp2 f) end))),
    match_stacks_protected m m' j stk
      (Stackframe (tmp2 f) f' (Vptr sp' Ptrofs.zero) pc' rs' :: stk')
      bound bound' id' (sig_res (fn_sig f)) bgsr vgsr.

Scheme match_stacks_ind2 := Induction for match_stacks_protected Sort Prop
with  match_stacks_unprotected_ind2 := Induction for match_stacks_unprotected Sort Prop.
Combined Scheme match_stacks_all_ind from match_stacks_ind2, match_stacks_unprotected_ind2.

Inductive match_states: RTL.state -> RTL.state -> Prop :=
| match_states_protected:
  (* inside a protected function *)
  forall stk stk' id id' f f' sp sp' pc rs rs' m m' j bgsr vgsr vgsr'
    (STACKS: match_stacks_protected m m' j stk stk' sp sp' id' (sig_res (fn_sig f)) bgsr vgsr')
    (HARDEN: harden_name id = Errors.OK id')
    (TR: is_transf_function_protected p id f f')
    (SPINJ: j sp = Some(sp', 0))
    (BELOW: Plt sp (Mem.nextblock m))
    (TBELOW: Plt sp' (Mem.nextblock m'))
    (REGS : match_regs f j rs rs')
    (MEMINJ: Mem.inject j m m')
    (GSR: match_gsr (gsr f) rs' m m' j bgsr vgsr)
    (* (GSRL: Mem.load Mint32 m' bgsr 0 = Some (Vint vgsr)) *)
    (GSRV: rs' # (gsrv f) = Vint vgsr)
    (RTS: rs' # (rts f) = Vint (Int.xor vgsr' vgsr)),
    match_states (State stk f (Vptr sp Ptrofs.zero) pc rs m)
      (State stk' f' (Vptr sp' Ptrofs.zero) pc rs' m')
| match_callstates_unprotected:
  (* calling an unprotected function *)
  forall id id' f f' fc' stk stk' args args' m m' j
    (STACKS: match_stacks_unprotected m m' j stk stk' (Mem.nextblock m) (Mem.nextblock m'))
    (HARD: harden_name id = Errors.OK id')
    (TR: transf_function_unprotected id f = Errors.OK f')
    (FIND: forall rs, find_function tge (inr id) rs = Some (Internal f'))
    (TR': is_transf_function_protected p id f fc')
    (FIND': forall rs, find_function tge (inr id') rs = Some (Internal fc'))
    (AINJ: Val.inject_list j args args')
    (MEMINJ: Mem.inject j m m'),
    match_states (Callstate stk (Internal f) args m)
      (Callstate stk' (Internal f') args' m')
| match_callstates_protected:
  (* calling a protected function *)
  forall id id' f f' stk stk' args rs' arg1 arg2 args' m m' j bgsr vgsr
    (STACKS: match_stacks_protected m m' j stk stk' (Mem.nextblock m) (Mem.nextblock m') id' (sig_res (fn_sig f)) bgsr vgsr)
    (HARD: harden_name id = Errors.OK id')
    (TR: is_transf_function_protected p id f f')
    (AINJ: Val.inject_list j args rs' ## args')
    (MEMINJ: Mem.inject j m m')
    (GSR: match_gsr arg1 rs' m m' j bgsr vgsr)
    (ARG2: rs' # arg2 = Vint (Int.xor vgsr (hash_entry_sig id'))),
    match_states (Callstate stk (Internal f) args m)
      (Callstate stk' (Internal f') rs' ## (arg1 :: arg2 :: args') m')
| match_callstates_external:
  (* calling an external function (always from a protected function) *)
  forall stk stk' f args args' m m' j
    (STACKS: match_stacks_unprotected m m' j stk stk' (Mem.nextblock m) (Mem.nextblock m'))
    (AINJ: Val.inject_list j args args')
    (MEMINJ: Mem.inject j m m'),
    match_states (Callstate stk (External f) args m)
      (Callstate stk' (External f) args' m')
| match_return_protected:
  forall stk stk' v v' m m' j cid bgsr vgsr retty
    (STACKS: match_stacks_protected m m' j stk stk' (Mem.nextblock m) (Mem.nextblock m') cid retty bgsr vgsr)
    (STKNNIL: stk <> [])
    (WTV: retty = Tvoid -> v = Vundef)
    (VINJ: Val.inject j v v')
    (MEMINJ: Mem.inject j m m')
    (GSRPERM: Mem.valid_access m' Mint32 bgsr 0 Writable)
    (GSRL: Mem.load Mint32 m' bgsr 0 = Some (Vint (Int.xor (hash_exit_sig cid) vgsr)))
    (GSROUT: forall delta, Events.loc_out_of_reach j m bgsr delta),
    match_states (Returnstate stk v m)
      (Returnstate stk' v' m')
| match_return_unprotected:
  forall stk stk' v v' m m' j
    (STACKS: match_stacks_unprotected m m' j stk stk' (Mem.nextblock m) (Mem.nextblock m'))
    (VINJ: Val.inject j v v')
    (MEMINJ: Mem.inject j m m'),
    match_states (Returnstate stk v m) (Returnstate stk' v' m').


(** Properties *)

Lemma match_regs_assign :
  forall f j rs rs' res v v',
    Val.inject j v v' ->
    match_regs f j rs rs' ->
    match_regs f j (rs # res <- v) (rs' # res <- v').
Proof.
  unfold match_regs. intros.
  rewrite ? Regmap.gsspec. destruct (peq r res); auto.
Qed.

Lemma match_regs_assign' : forall f j rs rs' res v',
    (max_reg_function f < res)%positive ->
    match_regs f j rs rs' ->
    match_regs f j rs (rs' # res <- v').
Proof.
  intros * MATCH LT ? LE.
  rewrite Regmap.gso; auto. lia.
Qed.

Hint Resolve match_regs_assign match_regs_assign' : ipcfc.

Lemma match_regs_incr:
  forall f j j' rs rs', inject_incr j j' -> match_regs f j rs rs' -> match_regs f j' rs rs'.
Proof.
  intros; red; intros. apply val_inject_incr with j; auto.
Qed.

Lemma match_regs_undef:
  forall fn j rs', match_regs fn j (Regmap.init Vundef) rs'.
Proof.
  intros; red; intros. rewrite Regmap.gi. auto.
Qed.

Lemma match_regs_init: forall fn j params args args',
    Val.inject_list j args args' ->
    match_regs fn j (init_regs args params) (init_regs args' params).
Proof.
  intros * INJ. revert params.
  induction INJ; intros []; simpl; try (apply match_regs_undef).
  apply match_regs_assign; eauto.
Qed.

Fact match_regs_init_twice: forall fn j params args args',
    Val.inject_list j args args' ->
    match_regs fn j (init_regs args params)
      (init_regs (init_regs args' params) ## params params).
Proof.
  induction params; intros * (* ND *) INJ; (* inv ND;  *)inv INJ; simpl; auto using match_regs_undef.
  intros ? LE. destruct (peq r a); subst.
  - now rewrite ? Regmap.gss.
  - rewrite ? Regmap.gso; auto.
    specialize (IHparams _ _ H0 _ LE).
    replace ((init_regs ((init_regs vl' params) # a <- v') ## params params) # r)
      with ((init_regs (init_regs vl' params) ## params params) # r); auto.
    clear - n.
    generalize (init_regs vl' params).
    induction params; intros; simpl; auto.
    destruct (peq r a0); subst.
    + rewrite ? Regmap.gss, Regmap.gso; auto.
    + rewrite ? Regmap.gso; eauto with datatypes.
Qed.

Lemma match_regs_inject_list : forall f j rs rs' args,
    match_regs f j rs rs' ->
    (forall r, In r args -> (r <= max_reg_function f)%positive) ->
    Val.inject_list j rs ## args rs' ## args.
Proof.
  induction args; intros * MATCH MAX; simpl; constructor; auto with datatypes.
Qed.

Lemma match_gsr_assign : forall gsr rs m m' j bgsr vgsr r v,
    r <> gsr ->
    match_gsr gsr rs m m' j bgsr vgsr ->
    match_gsr gsr (rs # r <- v) m m' j bgsr vgsr.
Proof.
  intros * NEQ (?&?&?&?).
  repeat (esplit; eauto).
  rewrite Regmap.gso; auto.
Qed.

Lemma match_gsr_mem :
  forall f rs m1 m1' m2 m2' j bgsr vgsr,
    (forall ofs, Mem.load Mint32 m2' bgsr ofs = Mem.load Mint32 m1' bgsr ofs) ->
    (forall b delta off kind perm, j b = Some (bgsr, delta) -> Mem.perm m2 b off kind perm -> Mem.perm m1 b off kind perm) ->
    (forall size kind perm, (forall off, Events.loc_out_of_reach j m1 bgsr off) -> Mem.perm m1' bgsr size kind perm -> Mem.perm m2' bgsr size kind perm) ->
    match_gsr f rs m1 m1' j bgsr vgsr ->
    match_gsr f rs m2 m2' j bgsr vgsr.
Proof.
  intros * LOADS PERMS PERMS' (?&(PERM&?)&?&JPERM).
  split; [|split; [|split]]; eauto.
  - split; auto using Z.divide_0_r. intros ? OFS.
    eapply PERMS', PERM; eauto.
  - erewrite LOADS; eauto.
  - intros ??? J' PERM'.
    eapply JPERM; eauto.
Qed.

Lemma match_gsr_external_call :
  forall f rs m1 m1' m2 m2' j j' bgsr vgsr ef vargs vargs' vres vres' t,
    Events.external_call ef ge vargs m1 t vres m2 ->
    Events.external_call ef tge vargs' m1' t vres' m2' ->
    Mem.inject j m1 m1' ->
    Mem.unchanged_on (Events.loc_unmapped j) m1 m2 ->
    Mem.unchanged_on (Events.loc_out_of_reach j m1) m1' m2' ->
    inject_incr j j' ->
    Events.inject_separated j j' m1 m1' ->
    match_gsr f rs m1 m1' j bgsr vgsr ->
    match_gsr f rs m2 m2' j' bgsr vgsr.
Proof.
  intros * EXT1 EXT2 INJ UNC1 UNC2 INCR SEP (?&(PERM&?)&?&JPERM).
  split; [|split; [|split]]; eauto.
  - split; auto. intros ? OFF. specialize (PERM _ OFF).
    eapply UNC2; eauto using Mem.perm_valid_block.
  - eapply Mem.load_unchanged_on; eauto.
  - intros ??? J' PERM'.
    destruct (j b0) as [(?&?)|] eqn:J.
    + eapply INCR in J as J''. rewrite J' in J''; inv J''.
      eapply JPERM; eauto. eapply Events.external_call_max_perm; eauto using Mem.valid_block_inject_1.
    + eapply SEP in J as (NV1&NV2); eauto using Mem.valid_block_inject_1.
      eapply NV2, Mem.perm_valid_block, PERM with (ofs:=0).
      simpl. lia.
Qed.

Lemma match_gsr_incr' : forall f rs m m' j j' bgsr vgsr,
    inject_incr j j' ->
    (forall b delta, j b = None -> j' b = Some (bgsr, delta) -> ~Mem.valid_block m b) ->
    match_gsr f rs m m' j bgsr vgsr ->
    match_gsr f rs m m' j' bgsr vgsr.
Proof.
  intros * INCR SEP (?&?&?&JPERM).
  repeat (esplit; eauto).
  intros ??? J' PERM.
  destruct (j b0) as [(?&?)|] eqn:J.
  - apply INCR in J as J''. setoid_rewrite J' in J''. inv J''. eapply JPERM; eauto.
  - eapply SEP in J' as NV1; eauto using Mem.perm_valid_block.
Qed.

Corollary match_gsr_incr : forall f rs m m' j j' bgsr vgsr,
    inject_incr j j' ->
    Events.inject_separated j j' m m' ->
    match_gsr f rs m m' j bgsr vgsr ->
    match_gsr f rs m m' j' bgsr vgsr.
Proof.
  intros * INCR SEP GSR.
  eapply match_gsr_incr'; eauto.
  intros * J J'. eapply SEP in J' as (?&?); eauto.
Qed.

Lemma match_stacks_preserves_globals:
  forall m m' j s ts bound tbound cid retty bgsr vgsr,
  match_stacks_protected m m' j s ts bound tbound retty cid bgsr vgsr \/ match_stacks_unprotected m m' j s ts bound tbound (* cid bgsr vgsr *) ->
  meminj_preserves_globals j.
Proof.
  intros ???.
  assert ((forall s ts bound tbound cid retty bgsr vgsr (m:match_stacks_protected m m' j s ts bound tbound cid retty bgsr vgsr), meminj_preserves_globals j)
          /\ (forall s ts bound tbound (* cid bgsr vgsr *) (m: match_stacks_unprotected m m' j s ts bound tbound (* cid bgsr vgsr *)), meminj_preserves_globals j)).
  2:{ destruct H. intros * [|]; eauto. }
  eapply match_stacks_all_ind with (P:=fun _ _ _ _ _ _ _ _ _ => meminj_preserves_globals j); auto.
Qed.

Ltac extlia := unfold Mem.valid_block, tmp2, tmp1, rts, gsrv, gsr in *; Coqlib.extlia.

Lemma match_stacks_incr:
  forall m m' j j',
    inject_incr j j' ->
    forall s ts bound tbound cid retty bgsr vgsr,
      (forall b1 b2 delta,
          j b1 = None -> j' b1 = Some(b2, delta) -> Ple bound b1 /\ Ple tbound b2) ->
      (match_stacks_protected m m' j s ts bound tbound cid retty bgsr vgsr -> match_stacks_protected m m' j' s ts bound tbound cid retty bgsr vgsr)
      /\ (match_stacks_unprotected m m' j s ts bound tbound (* cid bgsr vgsr *) -> match_stacks_unprotected m m' j' s ts bound tbound (* cid bgsr vgsr *)).
Proof.
  intros * INCR SEP.
  assert ((forall s ts bound tbound cid retty bgsr vgsr,
              match_stacks_protected m m' j s ts bound tbound cid retty bgsr vgsr ->
              (forall b1 b2 delta,
                  j b1 = None -> j' b1 = Some(b2, delta) -> Ple bound b1 /\ Ple tbound b2) ->
              match_stacks_protected m m' j' s ts bound tbound cid retty bgsr vgsr)
          /\ (forall s ts bound tbound,
                match_stacks_unprotected m m' j s ts bound tbound ->
                (forall b1 b2 delta,
                    j b1 = None -> j' b1 = Some(b2, delta) -> Ple bound b1 /\ Ple tbound b2) ->
                match_stacks_unprotected m m' j' s ts bound tbound)).
  2:{ destruct H. intros; split; auto. }
  eapply match_stacks_all_ind with (P:=fun _ _ _ _ _ _ => _).
  - intros * REGOK HARD1 TR HARD2 MATCH IND LT ???????????? JIMPL.
    econstructor. 1,3:eauto. all:eauto using match_regs_incr.
    + eapply IND; intros.
      edestruct JIMPL; eauto 8 using Plt_Ple, Plt_Ple_trans.
  - intros * HARD1 TR MATCH IND LT SPPERM SPOUT GSR GSRABOVE GSRBELOW ??????? JIMPL.
    econstructor; eauto.
    + eapply IND; intros.
      edestruct JIMPL; eauto 8 using Plt_Ple, Plt_Ple_trans.
    + intros ? ?LT ?? J PERM. destruct (j b0) as [(?&?)|] eqn:J'.
      * apply INCR in J' as J''. rewrite J in J''; inv J''.
        eapply SPOUT; eauto.
      * edestruct JIMPL; eauto. extlia.
  - intros * GLOBALS LE1 LE2 IND.
    constructor; auto.
    assert (SAME: forall b b' delta, Plt b (Genv.genv_next ge) \/ Plt b' (Genv.genv_next tge) ->
                                j' b = Some(b', delta) -> j b = Some(b', delta)).
    { intros * LT J'. destruct (j b) as [[b1 delta1] | ] eqn: J.
      - apply INCR in J. congruence.
      - exploit IND; eauto. intros (?&?); extlia.
    }
    constructor; intros.
    + exploit symbols_inject_1; eauto. apply SAME; auto.
      left. eapply Genv.genv_symb_range; eauto.
    + exploit symbols_inject_2; eauto. intros (b' & A & B).
      exists b'; auto.
    + eapply defs_inject; eauto. apply SAME; auto.
      left. eapply Genv.genv_defs_range; eauto.
    + eapply defs_rev_inject; eauto. apply SAME; auto.
      right. eapply Genv.genv_defs_range; eauto.
  - intros * REG HARDEN TR MATCH IND SP REGS LT1 LT2 ???? JIMPL.
    econstructor; eauto using match_regs_incr.
    + eapply IND; eauto. intros. edestruct JIMPL; eauto.
      split; eauto using Plt_Ple, Plt_Ple_trans.
    + eapply match_gsr_incr'; eauto.
      intros * J J'. eapply JIMPL in J' as (?&?); eauto.
      extlia.
Qed.

Lemma match_stacks_bound:
  forall m m' j s ts bound tbound bound' tbound' cid retty bgsr vgsr,
  Ple bound bound' -> Ple tbound tbound' ->
  (match_stacks_protected m m' j s ts bound tbound cid retty bgsr vgsr -> match_stacks_protected m m' j s ts bound' tbound' cid retty bgsr vgsr)
  /\ (match_stacks_unprotected m m' j s ts bound tbound -> match_stacks_unprotected m m' j s ts bound' tbound' (* cid retty bgsr vgsr *)).
Proof.
  intros ???.
  assert ((forall s ts bound tbound cid retty bgsr vgsr,
              match_stacks_protected m m' j s ts bound tbound cid retty bgsr vgsr ->
              forall bound' tbound', Ple bound bound' -> Ple tbound tbound' ->
                                match_stacks_protected m m' j s ts bound' tbound' cid retty bgsr vgsr)
          /\ (forall s ts bound tbound,
              match_stacks_unprotected m m' j s ts bound tbound ->
              forall bound' tbound', Ple bound bound' -> Ple tbound tbound' ->
                                match_stacks_unprotected m m' j s ts bound' tbound')).
  2:{ destruct H. intros; split; eauto. }
  eapply match_stacks_all_ind with (P:=fun s ts bound tbound _ _ _ _ _ => forall bound tbound', _).
  - intros * HARD1 TR HARD2 MATCH IND LT ????????????? * LE1 LE2.
    econstructor. 1,3:eauto. all:eauto using Ple_refl, Plt_Ple_trans.
  - intros. econstructor; eauto using Ple_refl, Plt_Ple_trans.
  - intros. econstructor; eauto using Ple_trans.
  - intros.
    econstructor; eauto using Plt_Ple_trans.
Qed.

Lemma match_stacks_mem:
  forall m1 m2 m1' m2' j,
    (forall s ts bound tbound cid retty bgsr vgsr,
        match_stacks_protected m1 m1' j s ts bound tbound cid retty bgsr vgsr ->
        (forall sp size kind perm, (forall sp' delta, j sp = Some (sp', delta) -> Plt sp' tbound) -> Mem.perm m2 sp size kind perm -> Mem.perm m1 sp size kind perm) ->
        (forall sp' ofs kind perm, Plt sp' tbound -> (Events.loc_out_of_reach j m1 sp' ofs) -> Mem.perm m1' sp' ofs kind perm -> Mem.perm m2' sp' ofs kind perm) ->
        (forall b' ofs, Plt b' bgsr -> Plt b' tbound -> (forall ofs, Events.loc_out_of_reach j m1 b' ofs) -> Mem.load Mint32 m2' b' ofs = Mem.load Mint32 m1' b' ofs) ->
        match_stacks_protected m2 m2' j s ts bound tbound cid retty bgsr vgsr)
    /\ (forall s ts bound tbound,
          match_stacks_unprotected m1 m1' j s ts bound tbound ->
          (forall sp size kind perm, (forall sp' delta, j sp = Some (sp', delta) -> Plt sp' tbound) -> Mem.perm m2 sp size kind perm -> Mem.perm m1 sp size kind perm) ->
          (forall sp' ofs kind perm, Plt sp' tbound -> (Events.loc_out_of_reach j m1 sp' ofs) -> Mem.perm m1' sp' ofs kind perm -> Mem.perm m2' sp' ofs kind perm) ->
          (forall b' ofs, Plt b' tbound -> (forall ofs, Events.loc_out_of_reach j m1 b' ofs) -> Mem.load Mint32 m2' b' ofs = Mem.load Mint32 m1' b' ofs) ->
          match_stacks_unprotected m2 m2' j s ts bound tbound).
Proof.
  intros ?????.
  eapply match_stacks_all_ind with (P:=fun s ts bound tbound _ _ _ => _).
  - intros * REGOK HARD1 TR HARD2 MATCH IND LT ??????????? NEXT PERM1 PERM2 LOAD.
    econstructor. 1,3:eauto. all:eauto 9 using Plt_trans.
  - intros * HARD1 TR MATCH IND LT SPPERM SPOUT GSR GSRABOVE GSRBELOW ??????? PERM1 PERM2 LOAD.
    econstructor; eauto.
    + eapply IND; eauto using Plt_trans.
      intros. eapply LOAD; eauto; extlia.
    + intros ? OFF. eapply PERM2; eauto.
      erewrite transf_unprotected_stacksize in OFF; eauto.
    + intros ? ?LT ?? J PERM. eapply SPOUT; eauto.
      eapply PERM1; eauto. intros * J'. rewrite J' in J. now inv J.
  - intros.
    constructor; eauto.
  - intros * ????????????? PERM1 PERM2 LOAD.
    econstructor; eauto 9 using Plt_trans.
    eapply match_gsr_mem in GSR; eauto.
    + intros. destruct GSR as (?&?&?&?). eapply LOAD; eauto.
    + intros * J. eapply PERM1; eauto.
      intros * J'. rewrite J in J'; inv J'. auto.
Qed.

Lemma match_stacks_mem_external_call:
  forall ef vargs t vres m1 m2 m1' m2' j s ts bound tbound cid retty bgsr vgsr,
    Mem.inject j m1 m1' ->
    Events.external_call ef ge vargs m1 t vres m2 ->
    Mem.unchanged_on (Events.loc_out_of_reach j m1) m1' m2' ->
    (match_stacks_protected m1 m1' j s ts bound tbound cid retty bgsr vgsr -> match_stacks_protected m2 m2' j s ts bound tbound cid retty bgsr vgsr)
    /\ (match_stacks_unprotected m1 m1' j s ts bound tbound -> match_stacks_unprotected m2 m2' j s ts bound tbound (* cid retty bgsr vgsr *)).
Proof.
  intros ?????????.
  assert ((forall s ts bound tbound cid retty bgsr vgsr,
              match_stacks_protected m1 m1' j s ts bound tbound cid retty bgsr vgsr ->
              Mem.inject j m1 m1' ->
              Events.external_call ef ge vargs m1 t vres m2 ->
              Mem.unchanged_on (Events.loc_out_of_reach j m1) m1' m2' ->
              match_stacks_protected m2 m2' j s ts bound tbound cid retty bgsr vgsr)
          /\ (forall s ts bound tbound,
                match_stacks_unprotected m1 m1' j s ts bound tbound ->
                Mem.inject j m1 m1' ->
                Events.external_call ef ge vargs m1 t vres m2 ->
              Mem.unchanged_on (Events.loc_out_of_reach j m1) m1' m2' ->
              match_stacks_unprotected m2 m2' j s ts bound tbound)).
  2:{ destruct H. intros; split; eauto. }
  eapply match_stacks_all_ind with (P:=fun s ts bound tbound _ _ _ => _).
  - intros * REGOK HARD1 TR HARD2 MATCH IND LT ???????????? INJ PERM1 PERM2.
    econstructor. 1,3:eauto. all:eauto 7 using Plt_trans.
  - intros * ????????????????? INJ PERM1 PERM2. econstructor; eauto.
    + intros ? BOUNDS. eapply PERM2; eauto using Mem.perm_valid_block.
      erewrite transf_unprotected_stacksize in BOUNDS; eauto.
    + intros * BOUNDS ?? J PERM.
      eapply SPOUT; eauto. eapply Events.external_call_max_perm; eauto.
      eapply Mem.valid_block_inject_1; eauto.
  - intros * PRES LE1 LE2 * PERM.
    constructor; eauto.
  - intros.
    econstructor; eauto.
    destruct GSR as (?&(PERM&?)&?&OUT).
    split; [|split; [|split]]; eauto.
    + split; auto. intros ? OFF.
      erewrite <-Mem.unchanged_on_perm; eauto using Mem.perm_valid_block.
    + erewrite Mem.load_unchanged_on_1; eauto.
      eapply Mem.perm_valid_block with (ofs:=0), PERM. simpl. lia.
    + intros ??? J PERM'. eapply OUT with (delta:=delta); eauto.
      eapply Events.external_call_max_perm; eauto using Mem.valid_block_inject_1.
Qed.

(** Initial state *)

Lemma init_mem_exists:
  forall m, Genv.init_mem p = Some m ->
  exists tm, Genv.init_mem tp = Some tm.
Proof.
  intros. apply Genv.init_mem_exists.
  intros * IN.
  assert (TP: (prog_defmap tp)!.id = Some (Gvar v)).
  { eapply prog_defmap_norepet; eauto. eapply match_prog_norepet2; eauto. }
  eapply match_prog_var in TP as P; eauto.
  exploit Genv.init_mem_inversion; eauto using in_prog_defmap. intros [AL FV].
  split. auto.
  intros. exploit FV; eauto. intros (b & FS).
  apply transform_find_symbol_1 with b; auto.
Qed.

Section INIT_MEM.

Variables m tm: mem.
Hypothesis IM: Genv.init_mem p = Some m.
Hypothesis TIM: Genv.init_mem tp = Some tm.

Definition init_meminj : meminj :=
  fun b =>
    match Genv.invert_symbol ge b with
    | Some id =>
        match Genv.find_symbol tge id with
        | Some b' => Some (b', 0)
        | None => None
        end
    | None => None
    end.

Remark init_meminj_eq:
  forall id b b',
  Genv.find_symbol ge id = Some b -> Genv.find_symbol tge id = Some b' ->
  init_meminj b = Some(b', 0).
Proof.
  intros. unfold init_meminj. erewrite Genv.find_invert_symbol by eauto. rewrite H0. auto.
Qed.

Remark init_meminj_invert:
  forall b b' delta,
  init_meminj b = Some(b', delta) ->
  delta = 0 /\ exists id, Genv.find_symbol ge id = Some b /\ Genv.find_symbol tge id = Some b'.
Proof.
  unfold init_meminj; intros.
  destruct (Genv.invert_symbol ge b) as [id|] eqn:S; try discriminate.
  destruct (Genv.find_symbol tge id) as [b''|] eqn:F; inv H.
  split. auto. exists id. split. apply Genv.invert_find_symbol; auto. auto.
Qed.

Lemma init_meminj_preserves_globals:
  meminj_preserves_globals init_meminj.
Proof.
  constructor; intros.
- exploit init_meminj_invert; eauto. intros (A & id1 & B & C).
  assert (id1 = id) by (eapply (Genv.genv_vars_inj ge); eauto). subst id1.
  auto.
- exploit transform_find_symbol_1; eauto. intros (b' & F). exists b'; split; auto.
  eapply init_meminj_eq; eauto.
- exploit init_meminj_invert; eauto. intros (A & ? & B & C).
  assert (x = id); subst; [|clear H].
  { apply Genv.find_invert_symbol in H, B. congruence. }
  assert ((prog_defmap p)!.id = Some gd) as DP.
  { rewrite Genv.find_def_symbol. eauto. }
  assert (exists gd', (prog_defmap tp)!.id = Some gd' /\ match_gdef id gd gd') as (gd'&DTP&MATCH).
  { specialize (match_prog_def _ _ TRANSL id) as DEF.
    inv DEF; try congruence.
    3:eapply Genv.find_def_symbol in H6 as (?&?&?).
    all:(do 2 esplit; eauto;
         match goal with H1: ?x = Some _, H2: ?x = Some _ |- _ => rewrite H1 in H2; inv H2 end;
         econstructor; eauto).
  }
  apply Genv.find_def_symbol in DTP as (b1 & P & Q).
  fold tge in P, Q. replace b' with b1 by congruence. eauto.
- exploit init_meminj_invert; eauto. intros (A & id' & B & C).
  assert (id' = id); subst; [|clear H].
  { apply Genv.find_invert_symbol in H, C. congruence. }
  assert ((prog_defmap tp)!.id = Some gd) as DEFM.
  { rewrite Genv.find_def_symbol. exists b'; auto. }
  exploit Genv.find_symbol_inversion_def; eauto. intros (gd'&DEF').
  assert ((prog_defmap p)!.id = Some gd') as DEFM'.
  { rewrite Genv.find_def_symbol. eauto. }
  repeat (esplit; eauto).
  specialize (match_prog_def _ _ TRANSL id) as DEF.
  inv DEF; try congruence.
  3:eapply Genv.find_def_symbol in H6 as (?&?&?).
  all:repeat
        match goal with
        | H1: ?x = Some _, H2: ?x = Some _ |- _ => rewrite H1 in H2; inv H2
        end; econstructor; eauto.
Qed.

Lemma init_meminj_invert_strong:
  forall b b' delta,
  init_meminj b = Some(b', delta) ->
  delta = 0 /\
  exists id gd gd',
     Genv.find_symbol ge id = Some b
  /\ Genv.find_symbol tge id = Some b'
  /\ Genv.find_def ge b = Some gd
  /\ Genv.find_def tge b' = Some gd'
  /\ match_gdef id gd gd'.
Proof.
  intros. exploit init_meminj_invert; eauto. intros (A & id & B & C).
  assert (exists gd, (prog_defmap p)!.id = Some gd).
  { apply prog_defmap_dom. eapply Genv.find_symbol_inversion; eauto. }
  destruct H0 as [gd DM]. rewrite Genv.find_def_symbol in DM.
  destruct DM as (b'' & P & Q). fold ge in P. rewrite P in B; inv B.
  fold ge in Q. exploit defs_inject; eauto using init_meminj_preserves_globals.
  intros (? & ? & Y & M & _).
  split; auto. repeat (esplit; eauto).
Qed.

Lemma bytes_of_init_inject:
  forall il,
  list_forall2 (memval_inject init_meminj)
    (Genv.bytes_of_init_data_list ge il)
    (Genv.bytes_of_init_data_list tge il).
Proof.
  induction il as [ | i1 il]; simpl; intros.
- constructor.
- apply list_forall2_app.
+ destruct i1; simpl; try (apply inj_bytes_inject).
  induction (Z.to_nat z); simpl; constructor. constructor. auto.
  destruct (Genv.find_symbol ge q) as [b|] eqn:FS.
  * exploit symbols_inject_2. apply init_meminj_preserves_globals. eauto.
    intros (b' & A & B). rewrite A. apply inj_value_inject.
    econstructor; eauto. symmetry; apply Ptrofs.add_zero.
  * (* I can always be undef at left *)
    destruct (Genv.find_symbol tge q) as [b'|] eqn:FS'; eauto using repeat_Undef_inject_self.
    replace (if Archi.ptr64 then 8%nat else 4%nat)
      with (Datatypes.length (inj_value (if Archi.ptr64 then Q64 else Q32) (Vptr b' i)))
      by now destruct Archi.ptr64.
    apply repeat_Undef_inject_any.
+ apply IHil.
Qed.

Lemma init_mem_inj_1:
  Mem.mem_inj init_meminj m tm.
Proof.
  intros; constructor; intros.
- exploit init_meminj_invert_strong; eauto. intros (A & id & gd & gd' & B & C & D & E & M).
  exploit (Genv.init_mem_characterization_gen p); eauto.
  exploit (Genv.init_mem_characterization_gen tp); eauto.
  inv M.
+ intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
  apply Q1 in H0. destruct H0. subst.
  apply Mem.perm_cur. eapply Mem.perm_implies; eauto.
  apply P2. lia.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q1 in H0. destruct H0. subst.
  apply Mem.perm_cur. auto.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q1 in H0. destruct H0. subst.
  apply Mem.perm_cur. auto.
- exploit init_meminj_invert; eauto. intros (A & id & B & C).
  subst delta. apply Z.divide_0_r.
- exploit init_meminj_invert_strong; eauto. intros (A & id & gd & gd' & B & C & D & E & M).
  exploit (Genv.init_mem_characterization_gen p); eauto.
  exploit (Genv.init_mem_characterization_gen tp); eauto.
  inv M.
+ intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
  apply Q1 in H0. destruct H0.
  assert (NO: gvar_volatile v = false).
  { unfold Genv.perm_globvar in H1. destruct (gvar_volatile v); auto. inv H1. }
Local Transparent Mem.loadbytes.
  generalize (S1 NO). unfold Mem.loadbytes. destruct Mem.range_perm_dec; intros E1; inv E1.
  generalize (S2 NO). unfold Mem.loadbytes. destruct Mem.range_perm_dec; intros E2; inv E2.
  rewrite Z.add_0_r.
  apply Mem.getN_forall2 with (p := 0) (n := Z.to_nat (init_data_list_size (gvar_init v))).
  rewrite H3, H4. apply bytes_of_init_inject. auto.
  lia.
  rewrite Z2Nat.id by (apply Z.ge_le; apply init_data_list_size_pos). lia.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q1 in H0. destruct H0; discriminate.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q1 in H0. destruct H0; discriminate.
Qed.

Lemma init_mem_inj_2:
  Mem.inject init_meminj m tm.
Proof.
  constructor; intros.
- apply init_mem_inj_1.
- destruct (init_meminj b) as [[b' delta]|] eqn:INJ; auto.
  elim H. exploit init_meminj_invert; eauto. intros (A & id & B & C).
  eapply Genv.find_symbol_not_fresh; eauto.
- exploit init_meminj_invert; eauto. intros (A & id & B & C).
  eapply Genv.find_symbol_not_fresh; eauto.
- red; intros.
  exploit init_meminj_invert. eexact H0. intros (A1 & id1 & B1 & C1).
  exploit init_meminj_invert. eexact H1. intros (A2 & id2 & B2 & C2).
  destruct (QualIdent.eq id1 id2). congruence. left; eapply Genv.global_addresses_distinct; eauto.
- exploit init_meminj_invert; eauto. intros (A & id & B & C). subst delta.
  split. lia. generalize (Ptrofs.unsigned_range_2 ofs). lia.
- exploit init_meminj_invert_strong; eauto. intros (A & id & gd & gd' & B & C & D & E & M).
  exploit (Genv.init_mem_characterization_gen p); eauto.
  exploit (Genv.init_mem_characterization_gen tp); eauto.
  inv M.
+ intros (P2 & Q2 & R2 & S2) (P1 & Q1 & R1 & S1).
  apply Q2 in H0. destruct H0. subst.
  left. apply Mem.perm_cur. eapply Mem.perm_implies; eauto.
  apply P1. lia.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q2 in H0. destruct H0. subst. replace ofs with 0 by lia.
  left; apply Mem.perm_cur; auto.
+ intros (P2 & Q2) (P1 & Q1).
  apply Q2 in H0. destruct H0. subst. replace ofs with 0 by lia.
  left; apply Mem.perm_cur; auto.
Qed.

End INIT_MEM.

Theorem init_mem_inject:
  forall m,
  Genv.init_mem p = Some m ->
  exists f tm, Genv.init_mem tp = Some tm /\ Mem.inject f m tm /\ meminj_preserves_globals f.
Proof.
  intros.
  exploit init_mem_exists; eauto. intros [tm INIT].
  exists init_meminj, tm.
  split. auto.
  split. eapply init_mem_inj_2; eauto.
  apply init_meminj_preserves_globals.
Qed.

Lemma transf_initial_states:
  forall st1, initial_state p st1 -> exists st2, initial_state tp st2 /\ match_states st1 st2.
Proof.
  intros. inv H.
  exploit find_funct_ptr_unprotected; eauto. intros (b'&SYMB&FUNCT).
  exploit find_funct_ptr_protected; eauto. intros FUNCT'.
  exploit init_mem_inject; eauto. intros (b''&?&INIT'&INJ&PRES).
  destruct f; [destruct FUNCT as (?&R&FUNCT), FUNCT' as (?&?&?&HARD&R'&SYMB'&FUNCT')|].
  1,2:do 2 esplit; [econstructor; unfold tge; try rewrite (match_prog_main _ _ TRANSL); eauto|].
  - simpl in *. erewrite transf_unprotected_sig; eauto.
  - econstructor; eauto.
    + repeat (constructor; auto); unfold Ple, ge, tge.
      * apply Genv.init_mem_genv_next in H0. lia.
      * apply Genv.init_mem_genv_next in INIT'. lia.
    + intros. simpl. now rewrite SYMB.
    + intros. simpl. now rewrite SYMB'.
  - repeat (econstructor; eauto).
    1,2:erewrite <-Genv.init_mem_genv_next; eauto; reflexivity.
Qed.

(** Final state *)

Lemma transf_final_states:
  forall st1 st2 r,
  match_states st1 st2 -> final_state st1 r -> final_state st2 r.
Proof.
  intros * MATCH FINAL.
  inv FINAL; inv MATCH; inv VINJ.
  - (* protected: Should not happen *)
    congruence.
  - inv STACKS. constructor.
Qed.

(** Step *)

Lemma eval_builtin_arg_inject:
  forall f rs sp m j rs' sp' m' a v,
    Events.eval_builtin_arg ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m a v ->
    (forall r, In r (params_of_builtin_arg a) -> (r <= max_reg_function f)%positive) ->
    j sp = Some(sp', 0) ->
    meminj_preserves_globals j ->
    match_regs f j rs rs' ->
    Mem.inject j m m' ->
    exists v',
      Events.eval_builtin_arg tge (fun r => rs'#r) (Vptr sp' Ptrofs.zero) m' a v'
      /\ Val.inject j v v'.
Proof.
  induction 1; intros ARGS SP GL RS MI.
  - exists rs'#x; split; auto. constructor. simpl in *; auto.
  - econstructor; eauto with barg.
  - econstructor; eauto with barg.
  - econstructor; eauto with barg.
  - econstructor; eauto with barg.
  - simpl in H. exploit Mem.load_inject; eauto. rewrite Z.add_0_r.
    intros (v' & A & B). exists v'; auto with barg.
  - econstructor; split; eauto with barg. simpl. econstructor; eauto. rewrite Ptrofs.add_zero; auto.
  - assert (Val.inject j (Senv.symbol_address ge id ofs) (Senv.symbol_address tge id ofs)).
    { unfold Senv.symbol_address; simpl; unfold Genv.symbol_address.
      destruct (Genv.find_symbol ge id) as [b|] eqn:FS; auto.
      exploit symbols_inject_2; eauto. intros (b' & A & B). rewrite A.
      econstructor; eauto. rewrite Ptrofs.add_zero; auto. }
    exploit Mem.loadv_inject; eauto. intros (v' & A & B). exists v'; auto with barg.
  - econstructor; split; eauto with barg.
    unfold Senv.symbol_address; simpl; unfold Genv.symbol_address.
    destruct (Genv.find_symbol ge id) as [b|] eqn:FS; auto.
    exploit symbols_inject_2; eauto. intros (b' & A & B). rewrite A.
    econstructor; eauto. rewrite Ptrofs.add_zero; auto.
  - destruct IHeval_builtin_arg1 as (v1' & A1 & B1); eauto using in_or_app.
    destruct IHeval_builtin_arg2 as (v2' & A2 & B2); eauto using in_or_app.
    exists (Val.longofwords v1' v2'); split; auto with barg.
    apply Val.longofwords_inject; auto.
  - destruct IHeval_builtin_arg1 as (v1' & A1 & B1); eauto using in_or_app.
    destruct IHeval_builtin_arg2 as (v2' & A2 & B2); eauto using in_or_app.
    econstructor; split; eauto with barg.
    destruct Archi.ptr64; auto using Val.add_inject, Val.addl_inject.
Qed.

Lemma eval_builtin_args_inject:
  forall f rs sp m j rs' sp' m' al vl,
    Events.eval_builtin_args ge (fun r => rs#r) (Vptr sp Ptrofs.zero) m al vl ->
    (forall r, In r (params_of_builtin_args al) -> (r <= max_reg_function f)%positive) ->
    j sp = Some(sp', 0) ->
    meminj_preserves_globals j ->
    match_regs f j rs rs' ->
    Mem.inject j m m' ->
    exists vl',
      Events.eval_builtin_args tge (fun r => rs'#r) (Vptr sp' Ptrofs.zero) m' al vl'
      /\ Val.inject_list j vl vl'.
Proof.
  induction 1; intros.
  - exists (@nil val); split; constructor.
  - simpl in H5.
  exploit eval_builtin_arg_inject; eauto using in_or_app. intros (v1' & A & B).
  destruct IHlist_forall2 as (vl' & C & D); eauto using in_or_app.
  exists (v1' :: vl'); split; constructor; auto.
Qed.

Tactic Notation "plus_step" int_or_var(n) :=
  do n (try (eapply plus_left'; [| |eauto using Events.E0_left])).

Lemma protected_entry_step_simulation :
  forall id id' f f' stk args rs' stk' m m1 arg1 arg2 args' m' inj bgsr vgsr,
    harden_name id = Errors.OK id' ->
    is_transf_function_protected p id f f' ->
    match_regs f inj (init_regs args (fn_params f)) (init_regs rs' ## args' (fn_params f)) ->
    match_stacks_protected m m' inj stk stk' (Mem.nextblock m) (Mem.nextblock m') id' (sig_res (fn_sig f)) bgsr vgsr ->
    Mem.inject inj m m' ->
    match_gsr arg1 rs' m m' inj bgsr vgsr ->
    rs'#arg2 = Vint (Int.xor vgsr (hash_entry_sig id')) ->
    Mem.alloc m 0 (fn_stacksize f) = (m1, Mem.nextblock m) ->
    exists s2' : RTL.state,
      plus step tge (Callstate stk' (Internal f') rs' ## (arg1 :: arg2 ::args') m') Events.E0 s2' /\
        match_states
          (State stk f (Vptr (Mem.nextblock m) Ptrofs.zero) (fn_entrypoint f) (init_regs args (fn_params f)) m1)
          s2'.
Proof.
  intros * HARDEN (?&INTERS&TR) REGS STACKS MINJ (GSR&GSRPERM&GSRL&GSROUT) ARG2 ALLOC; subst.
  exploit transf_protected_params; eauto. intros PARAMS.
  exploit Mem.alloc_parallel_inject; eauto. 1,2:apply Z.le_refl.
  intros (inj'&m1'&?&ALLOC'&MINJ1&INJINCR&NEXT&NNEXT).
  edestruct (Mem.valid_access_store m1' Mint32 bgsr) as (m2'&STORE').
  { eapply Mem.valid_access_alloc_other; eauto. }
  assert (Mem.valid_block m' bgsr) as VALID.
  { eapply Mem.valid_access_valid_block, Mem.valid_access_implies; eauto using perm_any_N. }
  assert (Mem.inject inj' m1 m2') as INJ'.
  { eapply Mem.store_outside_inject; [| |eauto]; eauto.
    intros * INJ PERM LT.
    destruct (peq b' (Mem.nextblock m)); subst.
    * rewrite NEXT in INJ. inv INJ.
      eapply Mem.fresh_block_alloc; eauto.
    * rewrite NNEXT in INJ; auto. eapply GSROUT; eauto.
      instantiate (1:=ofs'+delta). replace (ofs' + delta - delta) with ofs' by lia.
      eauto using Mem.perm_cur_max, Mem.perm_implies, Mem.perm_alloc_4, perm_any_N.
  }

  exploit transf_protected_entry; eauto.
  intros (?&?&?&?&?&?&HARD&LOAD&XOR&STORE&SIG1&CHECK); unfold sig_spec in *.
  rewrite HARDEN in HARD; inv HARD.
  do 2 esplit; [plus_step 5; try apply plus_one|].
  - (* callstate *)
    constructor. erewrite transf_protected_stacksize; eauto.
  - (* load gsr *)
    rewrite PARAMS.
    eapply exec_Iload; eauto. econstructor; simpl.
    + now rewrite Regmap.gss, GSR.
    + simpl. erewrite Mem.load_alloc_unchanged; eauto.
  - (* xor rts *)
    eapply exec_Iop; eauto. simpl.
    rewrite Regmap.gss, 2 Regmap.gso, Regmap.gss, ARG2; simpl. 2,3:extlia.
    now rewrite <-Int.xor_assoc, Int.xor_idem, Int.xor_zero_l.
  - (* store new gsr *)
    eapply exec_Istore; eauto.
    + simpl. rewrite 2 Regmap.gso, Regmap.gss; simpl; auto.
      1,2:unfold gsrv; lia.
    + rewrite Regmap.gss, GSR; simpl. eauto.
  - (* get sig *)
    eapply exec_Iop; eauto. reflexivity.
  - (* check *)
    eapply exec_Icond with (b:=false); eauto. simpl.
    rewrite Regmap.gso, 2 Regmap.gss. 2:unfold tmp1, rts; lia.
    simpl. now rewrite Int.eq_true.
  - (* match_states *)
    econstructor; eauto. 2:do 2 esplit; eauto.
    + eapply match_stacks_mem. eapply match_stacks_incr, match_stacks_bound, STACKS; eauto using Ple_refl.
      * intros ??? INJ1 INJ2.
        destruct (peq b1 (Mem.nextblock m)); subst.
        -- split; [extlia|].
           rewrite NEXT in INJ2; inv INJ2.
           apply Mem.alloc_result in ALLOC'; subst. extlia.
        -- rewrite NNEXT in INJ2; congruence.
      * apply Mem.alloc_result in ALLOC'; subst; auto using Ple_refl.
      * intros * J PERM. eapply Mem.perm_alloc_4; eauto.
        intros ?; subst. eapply J in NEXT. extlia.
      * intros * LT OUT PERM.
        eapply Mem.perm_store_1, Mem.perm_alloc_1, PERM; eauto.
      * intros * LT OUT.
        erewrite Mem.load_store_other, Mem.load_alloc_unchanged; eauto.
        -- apply Mem.alloc_result in ALLOC'; subst; auto.
        -- left. extlia.
      (* * apply Mem.alloc_result in ALLOC'; subst; auto using Ple_refl. *)
    + erewrite Mem.nextblock_alloc with (m2:=m1); eauto. extlia.
    + erewrite Mem.nextblock_store, Mem.nextblock_alloc; eauto.
      erewrite Mem.alloc_result with (b:=x0); eauto. extlia.
    + simpl. repeat apply match_regs_assign'. 1-5:extlia.
      eapply match_regs_incr; eauto.
    + split; [|split; [|split]]; eauto.
      * rewrite ? Regmap.gso. 2-4:unfold tmp1, rts, gsrv; lia.
        simpl. rewrite Regmap.gss, GSR; eauto.
      * eapply Mem.store_valid_access_1, Mem.valid_access_alloc_other; eauto.
      * erewrite Mem.load_store_same; eauto. simpl; eauto.
      * intros ??? INJ PERM.
        destruct (peq b0 (Mem.nextblock m)); subst.
        -- rewrite NEXT in INJ. inv INJ.
           apply Mem.alloc_result in ALLOC'; subst.
           eapply Plt_strict, VALID.
        -- rewrite NNEXT in INJ; eauto.  eapply GSROUT; eauto.
           instantiate (1:=delta).
           eauto using Mem.perm_cur_max, Mem.perm_implies, Mem.perm_alloc_4, perm_any_N.
    + rewrite Regmap.gso, Regmap.gss; auto. extlia.
    + simpl. rewrite 4 Regmap.gso, Regmap.gss; eauto. all:extlia.
Qed.

Hint Unfold is_transf_function_protected : ipcfc.

Fact plus_match_trans : forall s2 s1',
    (exists s2', plus step tge s1' [] s2' /\ exists s3', plus step tge s2' [] s3' /\ match_states s2 s3') ->
    exists s2', plus step tge s1' [] s2' /\ match_states s2 s2'.
Proof.
  intros * (?&PLUS1&?&PLUS2&MATCH).
  do 2 esplit; [|eauto].
  eapply plus_trans; eauto.
Qed.

Lemma step_simulation : forall s1 s2 t s1',
    wt_state s1 ->
    step ge s1 t s1' ->
    match_states s1 s2 ->
    exists s2', plus step tge s2 t s2' /\ match_states s1' s2'.
Proof.
  intros * WTST STEP * MATCH; inv MATCH.
  - (* Regular state in protected function *)
    destruct TR as (?&INTERS&TR).
    inv STEP; eapply transf_protected_spec in TR as SPEC; eauto; simpl in SPEC.
    + (* nop *)
      do 2 esplit; [eapply plus_one|].
      * eapply exec_Inop; eauto.
      * econstructor; eauto with ipcfc.
    + (* op *)
      assert (meminj_preserves_globals j) as PRES by eauto using match_stacks_preserves_globals.
      assert (Val.inject_list j rs ## args rs' ## args) as INJL.
      { eapply match_regs_inject_list; eauto. intros. eapply max_reg_function_use; eauto. }
      eapply eval_operation_inj in H8 as (?&OP&INJ);
        eauto using
          symbol_address_inject, Mem.valid_pointer_inject_val, Mem.weak_valid_pointer_inject_val, Mem.weak_valid_pointer_inject_no_overflow, Mem.different_pointers_inject.
      do 2 esplit; [eapply plus_one|].
      * eapply exec_Iop; eauto.
      * econstructor; eauto with ipcfc.
        -- eapply match_gsr_assign; eauto.
           eapply max_reg_function_def in H7; simpl; eauto. extlia.
        -- rewrite Regmap.gso; eauto.
           eapply max_reg_function_def in H7; simpl; eauto. extlia.
        -- rewrite Regmap.gso; eauto.
           eapply max_reg_function_def in H7; simpl; eauto. extlia.
    + (* load *)
      assert (meminj_preserves_globals j) as PRES by eauto using match_stacks_preserves_globals.
      assert (forall v, match_gsr (gsr f) rs' # dst <- v m m' j bgsr vgsr) as GSR'.
      { intros.
        eapply match_gsr_assign; eauto.
        eapply max_reg_function_def in H7; simpl; eauto. unfold gsr in *. extlia. }
      assert (Val.inject_list j rs ## args rs' ## args) as INJL.
      { eapply match_regs_inject_list; eauto. intros. eapply max_reg_function_use; eauto. }
      inv H8.
      * (* normal load *)
        eapply eval_addressing_inj in EVAL as (?&EVAL'&INJ); eauto using symbol_address_inject.
        exploit Mem.loadv_inject; eauto. intros (?&LOAD'&INJ').
        do 2 esplit; [eapply plus_one|].
        -- eapply exec_Iload; eauto using has_loaded_normal.
        -- econstructor; eauto with ipcfc.
           all:rewrite Regmap.gso; auto; eapply max_reg_function_def in H7; simpl; eauto; extlia.
      * (* default load *)
        destruct eval_addressing eqn:EVAL in LOAD.
        specialize (LOAD _ eq_refl).
        eapply eval_addressing_inj in EVAL as (? & EVAL'' & INJ); eauto using symbol_address_inject.
        rewrite ptrofs_add_repr_zero in EVAL''.
        destruct (Mem.loadv chunk m' x0) eqn:LOAD'; auto.
        all:do 2 esplit; [eapply plus_one, exec_Iload|]; eauto using has_loaded_normal.
        1,3,5:econstructor; eauto with ipcfc.
        1-6:erewrite Regmap.gso; eauto; eapply max_reg_function_def in H7; simpl; eauto; extlia.
        1,2:eapply has_loaded_default; eauto; intros * EVAL'.
        -- rewrite EVAL'' in EVAL'; inv EVAL'; auto.
        -- eapply eval_addressing_inj_none in EVAL; eauto using symbol_address_inject.
           rewrite ptrofs_add_repr_zero in EVAL. congruence.
    + (* store *)
      assert (meminj_preserves_globals j) as PRES by eauto using match_stacks_preserves_globals.
      eapply eval_addressing_inj in H8 as (?&EVAL'&INJ); eauto using symbol_address_inject.
      2:{ eapply match_regs_inject_list; eauto. intros. eapply max_reg_function_use; eauto; simpl; auto. }
      exploit Mem.storev_mapped_inject; eauto.
      1:{ eapply REGS. eapply max_reg_function_use; eauto. simpl; auto. }
      intros (?&STORE'&MINJ').
      do 2 esplit; [eapply plus_one; eauto|].
      * eapply exec_Istore; eauto.
      * unfold Mem.storev in *. destruct a, x0; try congruence.
        econstructor; eauto with ipcfc.
        -- eapply match_stacks_mem. eapply STACKS; eauto. all:eauto using Mem.perm_store_1, Mem.perm_store_2.
           intros * LT1 LT2 LOC.
           erewrite Mem.load_store_other; eauto. left; intros ?; subst.
           inv INJ. eapply LOC; eauto.
           instantiate (1:=(Ptrofs.unsigned i)+ delta); replace ((Ptrofs.unsigned i) + delta - delta) with (Ptrofs.unsigned i) by lia.
           eapply Mem.store_needs_Writable in H9; eauto using Mem.perm_implies, perm_order.
        -- erewrite Mem.nextblock_store; eauto.
        -- erewrite Mem.nextblock_store; eauto.
        -- eapply match_gsr_mem, GSR; eauto using Mem.perm_store_1, Mem.perm_store_2.
           ++ intros *. erewrite Mem.load_store_other; eauto.
              left; intros ?; subst. inv INJ. destruct GSR as (?&_&_&OUT). eapply OUT; eauto.
              instantiate (1:=Ptrofs.unsigned i + delta). replace (Ptrofs.unsigned i+delta-delta) with (Ptrofs.unsigned i) by lia.
              eapply Mem.perm_implies; eauto using Mem.store_needs_Writable, perm_order.

    + (* call *)
      assert (meminj_preserves_globals j) as GLOBS.
      { eapply match_stacks_preserves_globals; eauto. }
      assert (Val.inject_list j rs ## args rs' ## args) as ARGS.
      { eapply match_regs_inject_list; eauto.
        intros. eapply max_reg_function_use; eauto. destruct ros; simpl; auto. }
      destruct ros. 2:destruct (x!.q) eqn:ISINTERNAL.
      *{ (* function pointer *)
          assert (Val.inject j rs # r rs' # r) as INJ.
          { eapply REGS, max_reg_function_use; eauto. simpl; auto. }
          simpl in *. destruct (rs # r); simpl in *; try congruence.
          destruct (Ptrofs.eq_dec i Ptrofs.zero); [|congruence]; subst.
          unfold Genv.find_funct_ptr in *. destruct (Genv.find_def ge b) as [[]|] eqn:DEF; inv H8.
          eapply Genv.find_def_inversion_symbol in DEF as SYMB; eauto using match_prog_norepet1. destruct SYMB as (q&SYMB).
          inversion INJ as [| | | |????? J EQ1 EQ2 R'|]; subst; clear INJ. rewrite Ptrofs.add_zero_l in R'.
          eapply defs_inject in J as (?&SYMB'&DEF'&MATCH&?); eauto; subst.
          inversion MATCH as [|? FIND1 FIND2|????? HARDEN' TR' TRC' SYMB'' DEF'']; subst; clear MATCH.
          1,2:(do 2 esplit; [eapply plus_one, exec_Icall|]).
          1,5:eauto.
          1,4:(simpl; unfold Genv.find_funct, Genv.find_funct_ptr; rewrite <-R';
               destruct (Ptrofs.eq_dec _ _); [now rewrite DEF'|exfalso; apply n; reflexivity]).
          1,3:simpl; auto; eapply transf_unprotected_sig; eauto.
          - econstructor; eauto. eapply match_stacks_unprot_cons; eauto with ipcfc.
            + eapply max_reg_function_def; eauto.
            + destruct GSR as (?&PERM&?&?).
              eapply Mem.valid_access_implies, Mem.valid_access_valid_block in PERM; eauto using perm_order.
          - eapply match_callstates_unprotected; eauto.
            2,3:intros; simpl; unfold Genv.find_funct_ptr.
            + eapply match_stacks_unprot_cons with (id:=id); eauto with ipcfc.
              * eapply max_reg_function_def; eauto.
              * destruct GSR as (?&_&GSRL&_).
                eapply Mem.load_valid_access, Mem.valid_access_implies, Mem.valid_access_valid_block in GSRL; eauto using perm_order.
            + now rewrite SYMB', DEF'.
            + now rewrite SYMB'', DEF''.
        }
      *{ (* internal *)
          edestruct (INTERS q) as (?&INPROGS); [congruence|]. simpl in *.
          apply prog_defmap_norepet in INPROGS; eauto using match_prog_norepet1.
          assert (fd = Internal x0); subst.
          { apply Genv.find_def_symbol in INPROGS as (?&SYMB&DEF).
            unfold ge, Genv.find_funct_ptr in *.
            rewrite SYMB, DEF in H8. congruence. }
          edestruct (match_prog_def _ _ TRANSL q) as [| | | |???? HARDEN' FIND1 TR1 FIND2 (?&INTERNS'&TR2) FIND3]; try congruence.
          rewrite FIND1 in INPROGS. inv INPROGS.
          eapply Genv.find_def_symbol in FIND3 as DEF. destruct DEF as (?&SYMB&DEF).
          destruct SPEC as (?&?&?&?&?&?&?&?&?&?&HARDEN''&NOP&ENTRY&XOR1&CALL&LOAD&EXIT&XOR2&CHECK&STORE).
          rewrite HARDEN' in HARDEN''; inv HARDEN''.
          do 2 esplit; [plus_step 3; try eapply plus_one|].
          - eapply exec_Inop; eauto.
          - eapply exec_Iop; eauto. reflexivity.
          - eapply exec_Iop; eauto. simpl.
            rewrite Regmap.gso, GSRV, Regmap.gss; [|extlia]. reflexivity.
          - eapply exec_Icall; eauto; simpl.
            + unfold tge, Genv.find_funct_ptr.
              setoid_rewrite SYMB. now setoid_rewrite DEF.
            + simpl. erewrite transf_protected_sig; eauto with ipcfc.
          - eapply match_callstates_protected; eauto with ipcfc.
            + eapply match_stacks_prot_both with (cid:=id) (id:=q); eauto with ipcfc.
              * eapply max_reg_function_def; eauto.
              * apply match_regs_assign', match_regs_assign', REGS; extlia.
              * eapply match_gsr_assign, match_gsr_assign; eauto; extlia.
              * destruct GSR as (?&PERM&?).
                eapply Mem.valid_access_implies, Mem.valid_access_valid_block in PERM; eauto using perm_order.
              * rewrite 2 Regmap.gso; eauto. all:extlia.
              * rewrite 2 Regmap.gso; eauto. all:extlia.
            + eapply match_regs_inject_list.
              * eapply match_regs_assign', match_regs_assign', REGS.
                1,2:extlia.
              * intros * INARGS. eapply max_reg_function_use in H7; eauto.
            + eapply match_gsr_assign, match_gsr_assign, GSR. 1,2:extlia.
            + rewrite Regmap.gss. simpl. eauto.
        }
      *{ (* non transformed *)
          simpl in *. unfold Genv.find_funct_ptr in *.
          destruct (Genv.find_symbol ge q) eqn:SYMB; [|inv H8].
          destruct (Genv.find_def ge b) as [[|]|] eqn:DEF; inv H8.
          assert ((prog_defmap p)!.q=Some (Gfun fd)) as DEFMAP.
          { eapply Genv.find_def_symbol. eauto. }
          destruct fd.
          - edestruct (match_prog_def _ _ TRANSL q) as [| | | |????? FIND1 ?TR FIND2 ? FIND3]; try congruence.
            rewrite FIND1 in DEFMAP; inv DEFMAP.
            apply Genv.find_def_symbol in FIND2 as (?&SYMB'&DEF').
            do 2 esplit; [eapply plus_one|].
            + eapply exec_Icall. eauto. simpl.
              * unfold tge, Genv.find_funct_ptr.
                setoid_rewrite SYMB'. setoid_rewrite DEF'. reflexivity.
              * simpl. erewrite transf_unprotected_sig; eauto.
            + eapply match_callstates_unprotected; eauto.
              eapply match_stacks_unprot_cons with (id:=id); eauto with ipcfc.
              * eapply max_reg_function_def; eauto.
              * destruct GSR as (?&_&GSRL&_).
                eapply Mem.load_valid_access, Mem.valid_access_implies, Mem.valid_access_valid_block in GSRL; eauto using perm_order.
              * intros. simpl. unfold tge, Genv.find_funct_ptr. setoid_rewrite SYMB'. now setoid_rewrite DEF'.
              * intros. simpl.
                apply Genv.find_def_symbol in FIND3 as (?&SYMB2&DEF2).
                unfold tge, Genv.find_funct_ptr. setoid_rewrite SYMB2. now setoid_rewrite DEF2.
          - edestruct (match_prog_def _ _ TRANSL q) as [| | |? FIND1 FIND2|]; try congruence.
            rewrite FIND1 in DEFMAP; inv DEFMAP.
            do 2 esplit; [eapply plus_one|].
            + eapply exec_Icall; eauto; simpl.
              apply Genv.find_def_symbol in FIND2 as (?&SYMB'&DEF').
              unfold tge, Genv.find_funct_ptr.
              setoid_rewrite SYMB'. setoid_rewrite DEF'. reflexivity.
            + eapply match_callstates_external; eauto.
              econstructor; eauto with ipcfc.
              * eapply max_reg_function_def; eauto.
              * destruct GSR as (?&_&GSRL&_).
                eapply Mem.load_valid_access, Mem.valid_access_implies, Mem.valid_access_valid_block in GSRL; eauto using perm_order.
        }

    + (* tailcall *)
      now exfalso.

    + (* builtin *)
      exploit eval_builtin_args_inject; eauto using match_stacks_preserves_globals.
      1:{ intros. eapply max_reg_function_use in H7; eauto. }
      intros (?&EVAL'&INJL).
      eapply Events.external_call_mem_inject_gen in H9 as EXT'; eauto.
      2:eapply globals_symbols_inject, match_stacks_preserves_globals; eauto.
      destruct EXT' as (inj&?&?&EXT'&VINJ&MINJ&MUNC1&MUNC2&INCR&EINJ); eauto.
      do 2 esplit; [eapply plus_one, exec_Ibuiltin; eauto|].
      eapply match_states_protected with (j:=inj); eauto with ipcfc.
      * eapply match_stacks_incr, match_stacks_mem_external_call, STACKS; eauto.
        -- intros. exploit EINJ; eauto. intros [P Q].
           unfold Mem.valid_block in *; extlia.
      * apply Events.external_call_nextblock in H9. extlia.
      * apply Events.external_call_nextblock in EXT'. extlia.
      * eapply match_regs_incr in REGS; eauto.
        destruct res; simpl; eauto using match_regs_assign.
      * eapply match_gsr_external_call; eauto.
        destruct res; simpl; eauto.
        eapply match_gsr_assign; eauto.
        eapply max_reg_function_def in H7; simpl; eauto. unfold gsr; extlia.
      * destruct res; simpl; eauto.
        rewrite Regmap.gso; auto; eapply max_reg_function_def in H7; simpl; eauto; extlia.
      * destruct res; simpl; eauto.
        rewrite Regmap.gso; auto; eapply max_reg_function_def in H7; simpl; eauto; extlia.

    + (* cond *)
      do 2 esplit; [eapply plus_one|].
      * eapply exec_Icond; eauto.
        eapply eval_condition_inject; eauto.
        eapply match_regs_inject_list; eauto.
        intros. eapply max_reg_function_use; eauto.
      * econstructor; eauto with ipcfc.

    + (* jumptable *)
      assert (Val.inject j (rs # arg) (rs' # arg)) as INJ.
      { apply REGS. eapply max_reg_function_use; eauto. simpl; auto. }
      rewrite H8 in INJ. inv INJ.
      do 2 esplit; [eapply plus_one; eauto|].
      * eapply exec_Ijumptable; eauto.
      * econstructor; eauto with ipcfc.

    + (* return *)
      destruct SPEC as (?&?&?&?&XOR1&SIG&XOR2&STORE&RET).

      destruct GSR as (GSR&GSRPERM&?&GSRINJ).
      eapply Mem.valid_access_store in GSRPERM as STORE'. destruct STORE' as (m1'&STORE').
      assert (Mem.inject j m m1') as MEMINJ1.
      { eapply Mem.store_outside_inject; eauto.
        intros * J PERM OFF. eapply GSRINJ; eauto.
        instantiate (1:=ofs'+delta). replace (ofs' + delta - delta) with ofs' by lia.
        eauto using Mem.perm_max, Mem.perm_implies, perm_order. }

      (* Decompose into (1) steps until the first return
                        (2) return steps, which depend on what is on the stack
       *)
      apply plus_match_trans.
      exploit Mem.free_parallel_inject; eauto. intros (m2'&FREE'&MEMINJ2).
      do 2 esplit; [eapply plus_four; repeat rewrite Events.E0_right; auto|].
      * eapply exec_Iop; eauto. reflexivity.
      * eapply exec_Iop; eauto. reflexivity.
      * eapply exec_Iop; eauto. simpl.
        rewrite Regmap.gss, Regmap.gso, Regmap.gss.
        2:unfold tmp1; lia.
        reflexivity.
      * eapply exec_Istore; eauto; simpl.
        -- rewrite ? Regmap.gso; try extlia.
           rewrite GSR; simpl. now rewrite Ptrofs.add_zero.
        -- rewrite Regmap.gss, GSRV, RTS; simpl.
           rewrite Int.xor_assoc, Int.xor_idem, Int.xor_zero; eauto.
      * assert (bgsr <> sp') as NEQ.
        { inv STACKS; extlia. }
        destruct stk.
        { inv STACKS. inv STACKS0.
          assert (Mem.valid_access m2' Mint32 bgsr 0 Writable) as PERM2.
          { eapply Mem.valid_access_free_1; eauto. eapply Mem.store_valid_access_1; eauto. }
          eapply Mem.valid_access_store in PERM2 as STORE2'. destruct STORE2' as (m3'&STORE2').
          assert (Mem.range_perm m3' sp'0 0 (fn_stacksize f'0) Cur Freeable) as SPPERM'.
          { intros ? OFF. specialize (SPPERM _ OFF).
            eapply Mem.perm_store_1, Mem.perm_free_1, Mem.perm_store_1; eauto.
            left; extlia.
          }
          eapply Mem.range_perm_free in SPPERM' as (m4'&FREE2').
          assert (Mem.inject j m'0 m4') as MEMINJ3.
          { eapply Mem.free_right_inject; [|eauto|].
            2:{ intros * J PERM OFF. erewrite transf_unprotected_stacksize in OFF; eauto.
                eapply SPOUT; eauto.
                replace (ofs + delta - delta) with ofs by lia.
                eapply Mem.perm_free_3; eauto using Mem.perm_max, Mem.perm_implies, perm_order. }
            eapply Mem.store_outside_inject; eauto.
            intros * J PERM OFF. eapply GSRINJ; eauto.
            instantiate (1:=ofs'+delta). replace (ofs' + delta - delta) with ofs' by lia.
            eapply Mem.perm_free_3; eauto using Mem.perm_max, Mem.perm_implies, perm_order. }

          do 2 esplit; [plus_step 7; try apply plus_one|].
          - eapply exec_Ireturn; eauto.
            rewrite ? Z.add_0_r in FREE'. erewrite transf_protected_stacksize; eauto.
          - eapply exec_return; eauto.
          - eapply exec_Iload; eauto. econstructor; simpl.
            + rewrite Regmap.gso, GSR0; [|extlia]. simpl. now rewrite Ptrofs.add_zero.
            + simpl. erewrite Mem.load_free, Mem.load_store_same. 2:eapply STORE'. all:eauto.
          - eapply exec_Iop; eauto. reflexivity.
          - eapply exec_Iop; eauto. simpl.
            rewrite Regmap.gso, 2 Regmap.gss; try extlia. simpl.
            now rewrite Int.xor_commut, <-Int.xor_assoc, Int.xor_idem, Int.xor_zero_l.
          - eapply exec_Icond with (b:=false); eauto. simpl.
            rewrite Regmap.gss, ? Regmap.gso, GSRV0; try extlia. simpl.
            now rewrite Int.eq_true.
          - eapply exec_Istore; eauto; simpl.
            + rewrite ? Regmap.gso, GSR0; try extlia. simpl.
              now rewrite Ptrofs.add_zero.
            + simpl. rewrite ? Regmap.gso, GSRV0; try extlia; eauto.
          - eapply exec_Ireturn; eauto.
          - eapply match_return_unprotected; eauto.
            + constructor; eauto.
              * erewrite Mem.nextblock_free; eauto. extlia.
              * erewrite Mem.nextblock_free, Mem.nextblock_store, Mem.nextblock_free with (m1:=m1'), Mem.nextblock_store with (m1:=m'); eauto.
                extlia.
            + destruct or; simpl; auto.
              eapply max_reg_function_use in H7 as LE; simpl; eauto.
              rewrite H6.
              inv WTST. inv WT_STK. rewrite H3; simpl.
              rewrite 3 Regmap.gso, Regmap.gss, 3 Regmap.gso; try extlia.
              apply REGS; auto.
        }
        { do 2 esplit; [apply plus_one|].
          - eapply exec_Ireturn; eauto.
            rewrite ? Z.add_0_r in FREE'. erewrite transf_protected_stacksize; eauto.
          - eapply match_return_protected; eauto; try congruence.
            + eapply match_stacks_bound, match_stacks_mem; eauto using STACKS.
              * erewrite Mem.nextblock_free; eauto. extlia.
              * erewrite Mem.nextblock_free, Mem.nextblock_store; eauto. extlia.
              * eauto using Mem.perm_free_3.
              * intros * LT OUT PERM.
                eapply Mem.perm_free_1, Mem.perm_store_1, PERM; eauto; extlia.
              * intros * LT OUT.
                erewrite Mem.load_free, Mem.load_store_other; eauto. 1,2:left; extlia.
            + intros VOID. inv WTST.
              eapply wt_instrs in H7; eauto. inv H7; simpl; auto; congruence.
            + destruct or; simpl; [|constructor].
              eapply max_reg_function_use in H7; [|simpl; eauto].
              rewrite ? Regmap.gso. eapply REGS. all:extlia.
            + eapply Mem.valid_access_free_1; eauto using Mem.store_valid_access_1.
            + erewrite Mem.load_free, Mem.load_store_same; eauto. reflexivity.
            + intros ??? J PERM. eapply GSRINJ; eauto using Mem.perm_free_3.
        }

  - (* Calling unprotected function *)
    inv STEP.
    exploit transf_unprotected_entry; eauto.
    intros (?&?&?&?&(OPGSR&STORE&OPSTACK)&(ros'&?&?&?&?&?&?&?&?&ROS&NOP&ENTRYS&XOR1&CALL&LOAD&EXITS&XOR2&CHECK&STORE2)&RET).
    rewrite HARD in ROS; inv ROS.
    assert (stk0 = Mem.nextblock m) by (eapply Mem.alloc_result; eauto); subst.

    edestruct (Mem.alloc m' 0 (Memdata.size_chunk Mint32)) as (m1'&nb1') eqn:ALLOC1.
    assert (Mem.valid_access m1' Mint32 nb1' 0 Writable) as PERM1.
    { eapply Mem.valid_access_freeable_any, Mem.valid_access_alloc_same; eauto.
      1,2:lia.
      apply Z.divide_0_r.
    }
    edestruct (Mem.valid_access_store m1' Mint32 nb1' 0 (Vint (hash_entry_sig id))) as (?&MSTORE); eauto.
    assert (forall delta, Events.loc_out_of_reach j m nb1' delta) as SPOUT.
    { intros ??? INJ PERM (* LT *).
      apply Mem.fresh_block_alloc in ALLOC1. eapply ALLOC1, Mem.perm_valid_block, Mem.perm_inject; eauto. }

    exploit protected_entry_step_simulation. 1,2:eauto. all:cycle -1. intros (?&STEPS&MATCH).
    do 2 esplit; [plus_step 8; try apply STEPS|]; eauto.
    + (* callstate to unprotected function *)
      econstructor.
      erewrite transf_unprotected_stacksize; eauto.
    + (* initialize GSR *)
      eapply exec_Iop; eauto. reflexivity.
    + (* store GSR *)
      eapply exec_Istore; eauto. simpl; eauto.
      rewrite Regmap.gss, Ptrofs.add_zero. simpl. rewrite Ptrofs.unsigned_zero.
      apply MSTORE.
    + (* get stack pointer on GSR *)
      eapply exec_Iop; eauto. reflexivity.
    + (* call nop *)
      eapply exec_Inop; eauto.
    + (* set entry sig *)
      eapply exec_Iop; try eapply ENTRYS; simpl; eauto.
    + (* pre-call xor *)
      eapply exec_Iop; eauto.
      simpl. rewrite ? Regmap.gss, 2 Regmap.gso, Regmap.gss. 2,3:unfold rts, gsrv, gsr; lia.
      simpl. reflexivity.
    + (* call to copied function *)
      destruct TR' as (?&?&?).
      eapply exec_Icall; eauto using transf_protected_sig.
    + (* match regs *)
      instantiate (1:=j). intros ? LE.
      erewrite map_ext_in with (g:=fun x => _ # x).
      2:{ intros ? IN. apply max_reg_function_params in IN; unfold Ple in *.
          rewrite 4 Regmap.gso. reflexivity.
          all:unfold rts, gsrv, gsr; lia. }
      erewrite transf_unprotected_params with (f':=f'); eauto.
      eapply match_regs_init_twice; eauto.
    + (* match_stacks_protected *)
      apply Mem.alloc_result in ALLOC1 as ?; subst.
      econstructor; eauto with ipcfc.
      * eapply match_stacks_mem; eauto using STACKS, Pos.le_refl, Int.zero.
        -- intros * LT OUT PERM.
           eapply Mem.perm_store_1, Mem.perm_alloc_1; eauto.
        -- intros * LT OUT.
           erewrite Mem.load_store_other, Mem.load_alloc_unchanged; eauto.
           left. extlia.
      * erewrite Mem.nextblock_store with (m2:=x11); eauto.
        erewrite Mem.nextblock_alloc with (m2:=m1'); eauto using Plt_succ.
      * intros ? OFS. eapply Mem.perm_store_1, Mem.perm_alloc_2; eauto.
        erewrite transf_unprotected_stacksize in OFS; eauto.
      * rewrite 2 Regmap.gso, Regmap.gss; simpl; auto.
        1,2:unfold rts, gsrv; lia.
      * reflexivity.
      * erewrite Mem.nextblock_store with (m2:=x11); eauto.
        erewrite Mem.nextblock_alloc with (m2:=m1'); eauto using Plt_succ.
      * rewrite 3 Regmap.gso, Regmap.gss; auto. all:extlia.
    + (* memory injection *)
      eapply Mem.store_outside_inject; [| |eauto]; eauto using Mem.alloc_right_inject.
      intros. eapply SPOUT; eauto.
      instantiate (1:=ofs'+delta). replace (ofs'+delta-delta) with ofs' by lia.
      eauto using Mem.perm_cur_max, Mem.perm_implies, perm_order.
    + (* gsr *)
      apply Mem.alloc_result in ALLOC1; subst.
      split; [|split; [|split]]; eauto.
      * rewrite 2 Regmap.gso, Regmap.gss. 2,3:unfold rts, gsrv; lia.
        simpl. now rewrite Ptrofs.add_zero.
      * eapply Mem.store_valid_access_1; eauto.
      * apply Mem.load_store_same in MSTORE. eauto.
    + (* arg2 *)
      now rewrite Regmap.gss.
    + (* alloc *) auto.

  - (* Calling protected function *)
    inv STEP.
    assert (stk0 = Mem.nextblock m) by (eapply Mem.alloc_result; eauto); subst.
    eapply protected_entry_step_simulation; eauto.
    + (* registers *)
      apply match_regs_init; auto.

  - (* External callstate *)
    inv STEP.
    eapply Events.external_call_mem_inject_gen in H5 as EXT'; eauto.
    2:eapply globals_symbols_inject, match_stacks_preserves_globals with (bgsr:=xH) (vgsr:=Int.zero); eauto.
    Unshelve. 2:apply Tvoid. 2:exact (exist _ [xH] eq_refl).
    destruct EXT' as (inj&?&?&EXT'&VINJ&MINJ&MUNC1&MUNC2&INCR&EINJ); eauto.
    do 2 esplit; [apply plus_one; econstructor; eauto|].
    eapply match_return_unprotected; eauto.
    + eapply match_stacks_bound, match_stacks_incr with j, match_stacks_mem_external_call, STACKS; eauto using Events.external_call_nextblock.
      all:try exact Tvoid; try exact xH; try exact Int.zero; try exact (exist _ [xH] eq_refl).
      intros. exploit EINJ; eauto. intros [P Q].
      unfold Mem.valid_block in *; extlia.
  - (* Returnstate (from protected function) *)
    inv STEP. inv STACKS.
    + (* to a protected function *)
      eapply Mem.valid_access_store in GSRPERM as STORE'. destruct STORE' as (m2'&STORE').
      do 2 esplit; [plus_step 5; try apply plus_one|].
      * econstructor; eauto.
      * eapply exec_Iload; eauto.
        econstructor; simpl.
        -- rewrite Regmap.gso; [|extlia].
           rewrite GSR; simpl. rewrite Ptrofs.add_zero; eauto.
        -- simpl. eauto.
      * eapply exec_Iop; eauto. reflexivity.
      * eapply exec_Iop; eauto. simpl.
        rewrite Regmap.gso, 2 Regmap.gss; [|extlia]. eauto.
      * eapply exec_Icond with (b:=false); eauto. simpl.
        rewrite Regmap.gss, ? Regmap.gso, GSRV; simpl. 2-5:extlia.
        now rewrite Int.xor_commut, <-Int.xor_assoc, Int.xor_idem, Int.xor_zero_l, Int.eq_true.
      * eapply exec_Istore; eauto; simpl.
        -- rewrite ? Regmap.gso; try extlia.
           rewrite GSR; simpl. now rewrite Ptrofs.add_zero.
        -- simpl. rewrite ? Regmap.gso; try extlia. rewrite GSRV. eauto.
      * eapply match_states_protected with (id:=cid0); eauto.
        -- eapply match_stacks_mem; eauto using STACKS0, Mem.perm_store_1.
           intros * LT OUT. erewrite Mem.load_store_other; eauto. left; extlia.
        -- erewrite Mem.nextblock_store; eauto.
        -- apply match_regs_assign', match_regs_assign', match_regs_assign', match_regs_assign; eauto.
           all:extlia.
        -- eapply Mem.store_outside_inject; eauto.
           intros * J PERM BOUNDS. eapply GSROUT; eauto.
           instantiate (1:=ofs'+delta). replace (ofs'+delta-delta) with ofs' by lia; auto.
           eauto using Mem.perm_cur_max, Mem.perm_implies, perm_any_N.
        -- eapply match_gsr_assign, match_gsr_assign, match_gsr_assign, match_gsr_assign; eauto. 1-4:extlia.
           split; [|split; [|split]]; eauto using Mem.store_valid_access_1.
           erewrite Mem.load_store_same; eauto. simpl. auto.
        -- rewrite ? Regmap.gso; eauto; extlia.
        -- rewrite ? Regmap.gso; eauto; extlia.
    + (* to an unprotected function *)
      inv STACKS0.
      eapply Mem.valid_access_store in GSRPERM as STORE'. destruct STORE' as (m2'&STORE').
      assert (Mem.range_perm m2' sp' 0 (fn_stacksize f') Cur Freeable) as SPPERM'.
      { intros ? OFF. specialize (SPPERM _ OFF); eauto using Mem.perm_store_1. }
      eapply Mem.range_perm_free in SPPERM' as (m3'&FREE').
      assert (Mem.inject j m m3') as MEMINJ3.
      { eapply Mem.free_right_inject; [|eauto|].
        2:{ intros * J PERM OFF. erewrite transf_unprotected_stacksize in OFF; eauto.
            eapply SPOUT; eauto.
            replace (ofs + delta - delta) with ofs by lia.
            eauto using Mem.perm_max, Mem.perm_implies, perm_order. }
        eapply Mem.store_outside_inject; eauto.
        intros * J PERM BOUNDS. eapply GSROUT; eauto.
        instantiate (1:=ofs'+delta). replace (ofs'+delta-delta) with ofs' by lia; auto.
        eauto using Mem.perm_cur_max, Mem.perm_implies, perm_any_N.
      }

      do 2 esplit; [plus_step 7; try apply plus_one|].
      * econstructor; eauto.
      * eapply exec_Iload; eauto.
        econstructor; simpl.
        -- rewrite Regmap.gso; [|extlia].
           rewrite GSR; simpl. rewrite Ptrofs.add_zero; eauto.
        -- simpl. eauto.
      * eapply exec_Iop; eauto. reflexivity.
      * eapply exec_Iop; eauto. simpl.
        rewrite Regmap.gso, 2 Regmap.gss; [|extlia]. simpl.
        now rewrite Int.xor_commut, <-Int.xor_assoc, Int.xor_idem, Int.xor_zero_l.
      * eapply exec_Icond with (b:=false); eauto. simpl.
        rewrite Regmap.gss, ? Regmap.gso, GSRV; simpl. 2-5:extlia.
        now rewrite Int.eq_true.
      * eapply exec_Istore; eauto; simpl.
        -- rewrite ? Regmap.gso; try extlia.
           rewrite GSR; simpl. now rewrite Ptrofs.add_zero.
        -- simpl. rewrite ? Regmap.gso; try extlia. rewrite GSRV. eauto.
      * eapply exec_Ireturn; eauto.
      * eapply exec_return.
      * eapply match_states_protected; eauto.
        -- eapply match_stacks_mem; eauto using STACKS.
           ++ intros. eapply Mem.perm_free_1, Mem.perm_store_1; eauto.
              left. extlia.
           ++ intros. erewrite Mem.load_free, Mem.load_store_other; eauto; left; extlia.
        -- erewrite Mem.nextblock_free, Mem.nextblock_store; eauto. extlia.
        -- apply match_regs_assign; auto. simpl.
           destruct (sig_res (fn_sig f0)) eqn:SIG; simpl.
           all:try rewrite 3 Regmap.gso, Regmap.gss; auto; try extlia.
           now rewrite WTV.
        -- eapply match_gsr_assign; try extlia.
           eapply match_gsr_mem in GSR0; eauto.
           ++ intros *. destruct GSR0 as (?&?&?&OUT).
              erewrite Mem.load_free, Mem.load_store_other; eauto; left; extlia.
           ++ intros * OUT PERM.
              eapply Mem.perm_free_1, Mem.perm_store_1; eauto.
              left. extlia.
        -- rewrite ? Regmap.gso; eauto; extlia.
        -- rewrite ? Regmap.gso; eauto; extlia.

  - (* return from unprotected function *)
    inv STEP. inv STACKS.
    do 2 esplit; [eapply plus_one, exec_return|]; eauto.
    econstructor; eauto using match_regs_assign.
    + eapply match_gsr_assign; eauto. extlia.
    + rewrite Regmap.gso; try extlia; eauto.
    + rewrite Regmap.gso; try extlia; eauto.
Qed.

(** Correctness theorem *)

Theorem transf_program_correct:
  forward_simulation (semantics p) (semantics tp).
Proof.
  assert (wt_program p) as WTP by now inv TRANSL.
  eapply forward_simulation_plus
    with (match_states := fun st1 st2 => wt_state st1 /\ match_states st1 st2).
  - apply public_symbol_preserved.
  - intros * INIT.
    exploit transf_initial_states; eauto. intros (?&?&?).
    eauto using wt_initial_state.
  - intros * (_&MATCH) FINAL.
    eapply transf_final_states; eauto.
  - intros * STEP * (WT&MATCH).
    exploit step_simulation; eauto. intros (?&?&?).
    eauto using subject_reduction.
Qed.

End IPCFC.

(** Linking *)

Transparent Linker_def Linker_fundef Linker_vardef.

Global Instance TransfLinkIPCFC : TransfLink IPCFCproof.match_prog.
Proof.
  red; intros * LINK MATCH1 MATCH2.
  assert (forall id f f',
             is_transf_function_protected p1 id f f' \/ is_transf_function_protected p2 id f f' ->
             is_transf_function_protected p id f f') as LINKPROTECTED.
  { intros * [ISC|ISC]; destruct ISC as (?&IN&?); do 2 esplit; eauto.
    all:apply link_prog_inv in LINK as (MAIN&EQ&?); subst; simpl.
    all:intros * NNONE; specialize (IN _ NNONE) as (?&IN).
    all:apply QITree_Properties.of_list_norepet in IN; [|eauto using match_prog_norepet1].
    1:destruct ((prog_defmap p2)!.id0) eqn:GET2. 3:destruct ((prog_defmap p1)!.id0) eqn:GET2.
    all:try (edestruct EQ as (_&_&(?&LINK)); [now eauto|now eauto|]).
    all:esplit; apply QITree.elements_correct; rewrite QITree.gcombine; auto.
    all:setoid_rewrite IN; try setoid_rewrite GET2; simpl; eauto.
    all:destruct g as [[|[]]|]; simpl in *; inv LINK; eauto.
  }

  apply link_prog_inv in LINK as (MAIN&EQ&?); subst.
  inversion MATCH1. inversion MATCH2.
  setoid_rewrite link_prog_succeeds.
  - do 2 esplit; eauto.
    constructor; simpl; auto.
    + congruence.
    + unfold prog_defmap. simpl. intros id.
      specialize (match_prog_def0 id). specialize (match_prog_def1 id).
      destruct (QITree.get id (prog_defmap p1)) as [[[]|]|] eqn:GET1,
               (QITree.get id (prog_defmap p2)) as [[[]|]|] eqn:GET2;
      inv match_prog_def0; inv match_prog_def1; unfold prog_defmap in *; try congruence.
      all:repeat
            match goal with
            | H: _ \/ _ |- _ => destruct H
            | H: _ /\ _ |- _ => destruct H
            | H: exists _, _ |- _ => destruct H
            | H1: ?x = _, H2: ?x = _ |- _ => rewrite H1 in H2; inv H2
            | H1: harden_name _ = Errors.OK ?id, H2: harden_name _ = Errors.OK ?id |- _ =>
                eapply harden_name_inj in H1; eauto; subst
            end; try congruence.
      Ltac match_solve EQ :=
        unfold prog_defmap; simpl;
        rewrite ? QITree_Properties.of_list_elements, ? QITree.gcombine;
        repeat (match goal with
                | H: _=  None |- _ => rewrite H
                | H: _ = Some _ |- _ => rewrite H
                end); auto.
      all:try (edestruct EQ as (?&?&?&LINK); eauto; [idtac]; try now inv LINK).
      all:try now (exfalso; eapply harden_name_qualident_prefix; eauto; [idtac];
                   qualident_not_prefix id).
      all:repeat
            (match goal with
             | ef: external_function |- _ => destruct ef; inv LINK; [idtac]
             end).
      1-3:(eapply match_def_internal; unfold prog_defmap; simpl; eauto; repeat match_solve EQ;
           match goal with
           | |- context [prog_defs ?p] =>
               destruct ((QITree_Properties.of_list (prog_defs p))!.id') eqn:GET; try reflexivity
           end;
           try (eapply match_prog_harden_name_inv in GET as (?&?); eauto;
                unfold prog_defmap in *; congruence)).
      * simpl in *. destruct (external_function_eq ef ef0) eqn:EXT; inv LINK.
        eapply match_def_external; repeat match_solve EQ; rewrite EXT; eauto.
      * eapply match_def_external; now repeat match_solve EQ.
      * simpl in *. destruct (link_vardef v1 v2) eqn:LINKV; inv LINK.
        eapply match_def_var; repeat match_solve EQ; simpl; now rewrite LINKV.
      * eapply match_def_var; now repeat match_solve EQ.
      * eapply match_def_internal; eauto; repeat match_solve EQ.
        destruct ((QITree_Properties.of_list (prog_defs tp1))!.id') eqn:GET; try reflexivity.
        eapply match_prog_harden_name_inv in GET as (?&?); eauto.
        unfold prog_defmap in *. congruence.
      * exfalso. eapply harden_name_not_twice; [|eauto]; eauto.
      * eapply match_def_external; now repeat match_solve EQ.
      * eapply match_def_var; now repeat match_solve EQ.
      * eapply match_def_none1; now repeat match_solve EQ.
      * eapply match_def_none2 with (id':=id'); eauto; repeat match_solve EQ.
        destruct ((QITree_Properties.of_list (prog_defs p1))!.id') eqn:GET; try reflexivity.
        edestruct (EQ id') as (?&?&?&LINK); eauto. setoid_rewrite LINK.
        destruct g as [[|[]]|]; simpl in *; inv LINK; auto.
      * eapply match_def_none2 with (id':=id'); eauto; repeat match_solve EQ.
        destruct ((QITree_Properties.of_list (prog_defs p2))!.id') eqn:GET; try reflexivity.
        edestruct (EQ id') as (?&?&?&LINK); eauto. setoid_rewrite LINK.
        destruct g as [[|[]]|]; simpl in *; inv LINK; auto.
    + (* wt_program *)
      intros ?? IN; simpl in *.
      apply QITree.elements_complete in IN. rewrite QITree.gcombine in IN; auto.
      destruct ((prog_defmap p1)!.i) as [(* [[|[]]|] *)|] eqn:P1,
               ((prog_defmap p2)!.i) as [(* [[|[]]|] *)|] eqn:P2;
        simpl in IN; try congruence;
        repeat
          match goal with
          | H: Some _ = Some _ |- _ => inv H
          | H:(prog_defmap _)!._ = Some _ |- _ => apply in_prog_defmap in H
          end; eauto.
      destruct g, g0; simpl in *; try now inv IN.
      * destruct f0 as [|], f1 as [|]; simpl in *; try congruence.
        1,2:destruct e; inv IN; eauto.
        destruct (external_function_eq _ _); inv IN; eauto.
      * destruct (link_vardef _ _); inv IN.
    + unfold prog_defs_names. simpl.
      apply QITree.elements_keys_norepet.
    + unfold prog_defs_names. simpl.
      apply QITree.elements_keys_norepet.
    + intros * IN. apply in_map_iff in IN as ((?&?)&?&IN); subst.
      apply QITree.elements_complete in IN.
      rewrite QITree.gcombine in IN; auto.
      destruct (QITree.get q (prog_defmap p1)) eqn:P1, (QITree.get q (prog_defmap p2)) eqn:P2; simpl in *;
        try now (inv IN).
      all:qualident_not_prefix q.
    + intros ? In. apply in_app_iff in In as [|]; auto.
  - congruence.
  - intros * EQ1 EQ2.
    specialize (match_prog_def0 id). specialize (match_prog_def1 id).
    inv match_prog_def0; inv match_prog_def1;
      repeat
        match goal with
        | H: _ \/ _ |- _ => destruct H
        | H: _ /\ _ |- _ => destruct H
        | H: exists _, _ |- _ => destruct H
        | H1: harden_name _ = Errors.OK ?id, H2: harden_name _ = Errors.OK ?id |- _ =>
            eapply harden_name_inj in H1; eauto; subst
        | H1: ?x = _, H2: ?x = _ |- _ => rewrite H1 in H2; inv H2
        | H1: QITree.get ?id (prog_defmap p1) = Some _,
            H2: QITree.get ?id (prog_defmap p2) = Some _ |- _ =>
            specialize (EQ id _ _ H1 H2) as (?P1&?P2&?&?LINK); simpl in *;
            try now inv LINK
        | H1: harden_name _ = Errors.OK ?id |- _ =>
            exfalso; eapply harden_name_qualident_prefix; [eapply H1|];
            qualident_not_prefix id
        end; try congruence.
  all:repeat split; auto; try congruence.
  1,2:destruct ef; inv LINK; intros LINK'; inv LINK'.
Qed.
