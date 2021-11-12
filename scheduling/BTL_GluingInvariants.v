(** Definitions and Operations on Symbolic Values and Gluing Invariants

 TODO: a few words on symbolic values ?

  We add a "Gluing Invariant" (GI) to each entry block, 
  relating the source variables (variables of the source function)
  to the target variables (variables of the target function).

  A GI (empty by default) is a map associating to some target variable a symbolic value on the source variables.

  The symbolic simulation verifies the preservation of GIs by the following comparison:
      S;J => I;T
  where 
  - S : symbolic execution of the source
  - I : input invariant
  - J : ouput invariant
  - T : symbolic execution of the target
  - => : is a relation on the target variables.

  Liveness is checked from GIs preservation.

  Example of valid liveness checking:  {x} y := x+1 {y}
     input GI: {x := x}  output GI: { y := y }
     SJ res: { y := x+1 } 
     IT res: { y := x+1 }

  Example of invalid liveness checking: {} y := x+1 {y}
     input GI: { }  output GI: { y := y }
     SJ res: { y := x+1 } 
     IT res: { y := dead+1 }  REJECTED

  Example of invalid liveness checking: {} y := x+1 {}
     input GI: { }  output GI: { }
     SJ res: { } 
     IT res: { y := dead+1 }  REJECTED

  Example of valid renaming:  
               { y := x }
     y := x + 1     versus    z := y + 1
               { z := y }
     SJ res: { z := x+1 } 
     IT res: { z := x+1 }

  Example of valid renaming (but with wrong liveness info):  
               { }
     y := x + 1     versus    z := y + 1
               { z := y }
     SJ res: { z := x + 1} 
     IT res: { z := dead+1 } REJECTED

  Example of invalid renaming (but with good liveness info):
               { y := x }
     y := x + 1     versus    z := y
               { z := y }
     SJ res: { z := x + 1} 
     IT res: { z := x }


  Example of valid transformation:

            { x := x } 
     y := load [x];    versus z := load[x]
            { z := y }

     SJ res: { ok(load[x]); z := x }
     IT res: { ok(load[x]); z := x }

  Example of invalid transformation (with bad liveness info):

            { x := x } 
     y := load [z1];    versus   y := load [z2];
     y := x        ;    versus   y := x
            { y := y }
     SJ res: { ok(load[z1]);  y := x }
     IT res: { ok(load[dead]); y := x } REJECTED

  Example of valid transformation (dead code elimination):

            { x := x } 
     y := load [z1];    versus
     y := x        ;    versus   y := x
            { y := y }

     SJ res: { ok(load[z1]);  y := x }
     IT res: { y := x }


  Example of weird but valid transformation:

              { x } 
     y := x  versus  y := x+1
            { y := x+1 }

     SJ res: { y := x+1 }
     IT res: { y := x+1 }

  Rem: this transformation simply considers 
  that the "y" on the source code is dead
  and use "y" as a precomputation on the target code.

  REM: liveness check cannot use rewriting rules ??? (TODO: a verifier avec Léo).

                    {  }
      y := x-x      versus   y := mayundef x 0
                    { y := y }
      with a rewriting rule:  x-x -> mayundef x 0

      SJ res: { y := mayundef x 0 }
      IT res: { y := mayundef dead 0 }  REJECTED

*)




Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import OptionMonad.
Require Export Impure.ImpHCons.
Import HConsing.

(** * Syntax of symbolic values *)

(** symbolic value *)
Inductive sval :=
  | Sinput (r: reg) (hid: hashcode)
  | Sop (op:operation) (lsv: list_sval) (hid: hashcode)
  | Sload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (hid: hashcode)
  | Sold (sv:sval) (* NO HID because this is not expected to be in hash-consed nodes, only in "sequential" invariants *)
(** list of symbolic values *)
with list_sval :=
  | Snil (hid: hashcode)
  | Scons (sv: sval) (lsv: list_sval) (hid: hashcode)
(** symbolic memory *)
with smem :=
  | Sinit (hid: hashcode)
  | Sstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) (hid: hashcode)
.

(** "fake" smart-constructors using an [unknown_hid] instead of the one provided by hash-consing.
These smart-constructors are those used in the abstract model of symbolic execution.
They will also appear in the implementation of rewriting rules (in order to avoid hash-consing handling 
in proofs of rewriting rules) and in the invariants provided by oracles.
*)

Definition fSinput (r: reg) := Sinput r unknown_hid.
Definition fSop (op:operation) (lsv: list_sval) := Sop op lsv unknown_hid.
Definition fSload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval)
 := Sload sm trap chunk addr lsv unknown_hid.

Definition fSnil := Snil unknown_hid.
Definition fScons (sv: sval) (lsv: list_sval) := Scons sv lsv unknown_hid.

Definition fSinit := Sinit unknown_hid.
Definition fSstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) 
  := Sstore sm chunk addr lsv srce unknown_hid.

Scheme sval_mut := Induction for sval Sort Prop
with list_sval_mut := Induction for list_sval Sort Prop
with smem_mut := Induction for smem Sort Prop.

(** * Representations and syntax of symbolic invariants *)

(* TODO: rename "glueinv" into "fpasv" (finite parallel assignment of symbolic values)
         also rename "gi" in "si" (for symbolic invariant).

This is an "abstract" representation of symbolic invariants as finite "parallel assignments" of symbolic values (into registers).

In other words, such an invariants relates (a finite set) of "output" variables in function of "input" variables and an "input" memory.
Such invariant also express an implicit precondition on the "inputs" that the symbolic values do not trap. 

*)
Definition glueinv := PTree.t sval.

(* implicit coercion into an even more abstract representation as [reg -> option sval] (here we loose the information that there is a finite set of output variables) *)
Definition si_apply (si: glueinv) r: option sval := si!r.
Coercion si_apply: glueinv >-> Funclass.

(** * A more "compact" (and "dynamic") representation of symbolic invariants as:
 - a sequence [seq] of assignments of symbolic values
 - "exporting" a finite set of [outputs].

This is the (abstract) syntax of invariants for oracles !

In the set of output registers, we distinguish those not defined in [seq] (which thus satisfy [r=fSinput r]).

Important remark: lazily, the simulation checker will consider that the set of register [r] such that [r = fSinput r] is those not defined in [seq] !

This means that an oracle should not put in [seq] an assignment like [r := Old(fSinput r)].
This may lead the simulation checker to reject the invariant while checking "only liveness" constraints.

More generally, "useless" assignments in [seq] should be avoided.
*)

Record csasv := {
  seq: list (reg * sval);
  outputs: Regset.t;
}.

Definition default (si: reg -> option sval) (r: reg): sval :=
  match si r with 
  | Some sv' => sv' 
  | None => fSinput r
  end.

(* Subst in invariants except under [Sold] operator (semantics of [Sold] in invariants) *)
Fixpoint sv_subst_xold (subst: reg -> sval) (sv: sval): sval :=
  match sv with
  | Sinput r _ => subst r
  | Sop op lsv _ =>
     let lsv' := lsv_subst_xold subst lsv in
     fSop op lsv'
  | Sload sm trap chunk addr lsv _ =>
     let sm' := sm_subst_xold subst sm in
     let lsv' := lsv_subst_xold subst lsv in
     fSload sm' trap chunk addr lsv'
  | Sold sv => sv_subst_xold fSinput sv
    (* NOTE: this is equivalent to [sv] but probably more convenient in proofs *)
  end
with lsv_subst_xold (subst: reg -> sval) (lsv0: list_sval): list_sval :=
  match lsv0 with
  | Snil _ => fSnil
  | Scons sv lsv _ => 
    let sv' := sv_subst_xold subst sv in
    let lsv' := lsv_subst_xold subst lsv in
    fScons sv' lsv'
  end
with sm_subst_xold (subst: reg -> sval) (sm0: smem): smem :=
  match sm0 with
  | Sinit _ => fSinit
  | Sstore sm chunk addr lsv sv _ =>
     let sm' := sm_subst_xold subst sm in
     let lsv' := lsv_subst_xold subst lsv in
     let sv' := sv_subst_xold subst sv in
     fSstore sm' chunk addr lsv' sv'
  end.

Fixpoint csasv_exec_seq (l: list (reg*sval)) (si: glueinv): glueinv :=
  match l with
  | nil => si
  | (r,sv)::l => csasv_exec_seq l (PTree.set r (sv_subst_xold (default si) sv) si)
  end.

Definition si_empty: glueinv := (@PTree.empty _).

Lemma si_gempty r: si_empty r = None.
Proof.
 apply PTree.gempty.
Qed.

Fixpoint build_alive (subst: reg -> sval) (l: list reg) :=
  match l with
  | nil => si_empty
  | r::l => PTree.set r (subst r) (build_alive subst l)
  end.

(** Semantics of csasv as "abstract" symbolic invariants *)
Definition siof (csi: csasv): glueinv :=
  let si := csasv_exec_seq csi.(seq) si_empty in
  build_alive (default si) (Regset.elements csi.(outputs)).
Coercion siof: csasv >-> glueinv.

(** * Some basic properties about sequential invariants *)

Lemma build_alive_In subst r l: List.In r l -> build_alive subst l r = Some (subst r).
Proof.
  unfold si_apply; induction l; simpl; try tauto.
  intros H.
  destruct (Pos.eq_dec a r).
  - subst; rewrite PTree.gss; auto.
  - rewrite PTree.gso; auto. intuition.
Qed.

Lemma build_alive_alive subst r l: forall sv, (build_alive subst l r) = Some sv -> List.In r l.
Proof.
  unfold si_apply; induction l; simpl.
  - rewrite PTree.gempty. congruence.
  - destruct (Pos.eq_dec a r).
    + subst; intuition.
    + rewrite PTree.gso; eauto.
Qed.


(* TODO: move this in Register ? *)
Lemma RegsetIn_elements_equiv x (s: Regset.t):
  Regset.In x s <-> List.In x (Regset.elements s).
Proof.
  split.
  - intros; exploit Regset.elements_1; eauto.
    generalize (Regset.elements s); simpl.
    induction 1; simpl; intuition.
  - intros H0; exploit Regset.elements_2; eauto.
    generalize H0; clear H0.
    induction (Regset.elements s); simpl; intuition eauto.
Qed.

Lemma csi_In (csi: csasv) r:
  Regset.In r csi.(outputs) -> csi r = Some (default (csasv_exec_seq csi.(seq) si_empty) r).
Proof.
  intros; eapply build_alive_In; simpl.
  rewrite <- RegsetIn_elements_equiv; eauto.
Qed.

Lemma csi_alive (csi: csasv) r sv:
  csi r = Some sv -> Regset.In r csi.(outputs).
Proof.
  intros; exploit build_alive_alive; eauto.
  rewrite -> RegsetIn_elements_equiv; eauto.
Qed.

Lemma csi_alive_get (csi: csasv) r sv:
  csi r = Some sv -> sv = default (csasv_exec_seq csi.(seq) si_empty) r.
Proof.
  intros; exploit csi_alive; eauto.
  intros; exploit csi_In; eauto.
  congruence.
Qed.

Lemma csi_notIn (csi: csasv) r:
  ~(Regset.In r csi.(outputs)) -> csi r = None.
Proof.
  intros. destruct (csi r) eqn: X; auto.
  destruct H.
  exploit csi_alive; eauto.
Qed.

Definition csi_empty: csasv := {| seq:= nil; outputs := Regset.empty |}.

Lemma csi_gempty r: csi_empty r = None.
Proof.
  eapply csi_notIn; simpl; eauto.
  eapply Regset.empty_1; eauto.
Qed.

Definition csi_remove r (csi: csasv) : csasv := 
  {| seq:= csi.(seq); outputs := Regset.remove r csi.(outputs) |}. 

Lemma csi_grs csi r: (csi_remove r csi) r = None.
Proof.
  eapply csi_notIn; simpl.
  intro X; eapply Regset.remove_1; eauto.
Qed.

Lemma csi_gro csi r1 r2:
  r1 <> r2 -> (csi_remove r1 csi) r2 = csi r2.
Proof.
  intros. destruct ((csi_remove r1 csi) r2) eqn: H0.
  - exploit csi_alive_get; eauto.
    simpl; intros; subst.
    exploit csi_alive; eauto.
    unfold csi_remove; simpl.
    intros; exploit Regset.remove_3; eauto.
    intros; erewrite csi_In; eauto.
  - intros; erewrite csi_notIn; eauto.
    intros X. exploit Regset.remove_2; eauto.
    intros; exploit (csi_In (csi_remove r1 csi)); eauto.
    congruence.
Qed.

Definition gluemap := PTree.t csasv.  (* symbolic invariants map *)

Definition gm_empty: gluemap := (@PTree.empty _).

Definition gm_apply (gm: gluemap) (pc: positive) :=
  match gm!pc with
  | Some csi => csi
  | _ => csi_empty  (* by default: the csi is empty *)
  end.
Coercion gm_apply: gluemap >-> Funclass.

(** * A few syntactic properties on invariants that we need to check on invariants during the symbolic test *)

Inductive only_live_input (r: reg): sval -> Prop :=
  | only_live_input_intro hid: only_live_input r (Sinput r hid).

Lemma only_live_input_dec r sv: { only_live_input r sv } + { ~(only_live_input r sv) }.
Proof.
  destruct sv; try (right; intro H; inv H; fail).
  destruct (Pos.eq_dec r r0); try (right; intro H; inv H; congruence).
  subst. left; constructor.
Qed.

Fixpoint svfree (sv: sval) (r:reg): Prop :=
  match sv with
  | Sinput r' _ => r <> r'
  | Sop _ l _ =>
     lsvfree l r
  | Sload sm _ _ _ lsv _ =>
     smfree sm r /\ lsvfree lsv r
  | Sold sv => svfree sv r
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

Fixpoint svfreem (sv: sval): Prop :=
  match sv with
  | Sop op l _ =>
     op_depends_on_memory op = false
     /\ lsvfreem l
  | Sload _ _ _ _ _ _ => False
  | Sold sv => svfreem sv
  | _ => True
  end
with lsvfreem (lsv: list_sval): Prop :=
  match lsv with
  | Snil _ => True
  | Scons sv lsv' _ =>
    svfreem sv /\ lsvfreem lsv'
  end.

(* NB: in this definition, a constraint in [si] written [r := Sinput r] is considered
       as not constraining [r] (in input), because it is considered as a trivial equation "r = r".
*)
Definition sifree (si: reg -> option sval) (res: reg): Prop :=
  forall r sv, si r = Some sv -> ~(only_live_input r sv) -> svfree sv res.

Definition sifreem (si: reg -> option sval): Prop :=
  forall r sv, si r = Some sv -> svfreem sv.

Record clobbered_compat (csi: csasv) (res: reg): Prop := { 
  res_is_free: sifree csi res;
  mem_is_free: sifreem csi;
  res_only_live: forall sv, csi res = Some sv -> sv = fSinput res
}.

Open Scope lazy_bool_scope.

Lemma andb_rew (a b: bool): (a &&& b) = true <-> (a=true /\ b=true).
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Lemma negb_rew a: negb a = true <-> a = false.
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Hint Rewrite andb_rew negb_rew Pos.eqb_neq Pos.eqb_eq: bools.


Lemma sv_subst_preserv_freem sv: forall (subst: reg -> sval),
  svfreem sv ->
  (forall r, svfreem (subst r)) ->
  svfreem (sv_subst_xold subst sv).
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => forall subst, lsvfreem lsv -> (forall r, svfreem (subst r)) -> lsvfreem (lsv_subst_xold subst lsv))
    (P1 := fun sm => True);
  simpl; intuition eauto.
  exploit IHsv. 3: eauto. all: simpl; eauto.
Qed.

Lemma default_preserves_freem si r:
  sifreem si -> svfreem (default si r).
Proof.
  unfold default, sifreem; autodestruct; simpl; eauto.
Qed.

Lemma sifreem_si_empty: sifreem si_empty.
Proof.
  intros r sv H. rewrite si_gempty in *. congruence.
Qed.

Fixpoint test_svfreem (sv: sval): bool :=
  match sv with
  | Sop op l _ => negb (op_depends_on_memory op) &&& test_lsvfreem l
  | Sload _ _ _ _ _ _ => false
  | Sold sv => test_svfreem sv
  | _ => true
  end
with test_lsvfreem (lsv: list_sval): bool :=
  match lsv with
  | Snil _ => true
  | Scons sv lsv' _ => test_svfreem sv &&& test_lsvfreem lsv'
  end.

Lemma test_svfreem_correct sv: test_svfreem sv = true -> svfreem sv.
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => test_lsvfreem lsv = true -> lsvfreem lsv)
    (P1 := fun sm => True); simpl; autorewrite with bools; 
  intuition (congruence || eauto).
Qed.

Fixpoint test_seqfreem (l: list (reg*sval)): bool :=
  match l with
  | nil => true
  | (_,sv)::l => test_svfreem sv &&& test_seqfreem l
  end.

Local Hint Resolve sifreem_si_empty sv_subst_preserv_freem default_preserves_freem: core.

Lemma test_seqfreem_correct (l: list (reg*sval)): forall (si: glueinv),
  sifreem si -> (test_seqfreem l = true -> sifreem (csasv_exec_seq l si)).
Proof.
  induction l as [|(r,sv) l]; simpl; auto.
  intros si FREEsi; autorewrite with bools.
  intros (TESTSV & TESTL).
  apply test_svfreem_correct in TESTSV.
  intros r1 sv1.
  eapply IHl in TESTL; eauto. clear r1 sv1.
  intros r1 sv1.
  unfold si_apply at 1; simpl. 
  destruct (Pos.eq_dec r r1).
  + subst. rewrite PTree.gss.
    intros; try_simplify_someHyps.
  + erewrite PTree.gso; eauto.
Qed.

(** NB: test_csifreem is linear in the size of [csi] *)
Definition test_csifreem (csi: csasv): bool := test_seqfreem csi.(seq).

Theorem test_csifreem_correct csi: test_csifreem csi = true -> sifreem csi.
Proof.
  unfold test_csifreem; intros SEQ. 
  eapply (test_seqfreem_correct (seq csi) si_empty) in SEQ; eauto.
  intros r sv H.
  erewrite csi_alive_get; eauto.
Qed.



Fixpoint test_svfree sv (r:reg): bool :=
  match sv with
  | Sinput r' _ => negb (Pos.eqb r r')
  | Sop op l _ => test_lsvfree l r
  | Sload sm _ _ _ lsv _ => 
       test_smfree sm r
       &&& test_lsvfree lsv r
  | Sold sv => test_svfree sv r
  end
with test_lsvfree (lsv: list_sval) r: bool :=
  match lsv with
  | Snil _ => true
  | Scons sv lsv _ =>
      test_svfree sv r
      &&& test_lsvfree lsv r
  end
with test_smfree (sm: smem) r: bool :=
  match sm with
  | Sinit _ => true
  | Sstore sm _ _ lsv srce _ =>
      test_smfree sm r
      &&& test_lsvfree lsv r
      &&& test_svfree srce r
  end.

Lemma test_svfree_correct sv r:
  forall subst,
  (forall r', r <> r' -> svfree (subst r') r) ->
  test_svfree sv r = true -> svfree (sv_subst_xold subst sv) r.
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => forall subst, 
                      (forall r', r <> r' -> svfree (subst r') r) ->
                      test_lsvfree lsv r = true -> lsvfree (lsv_subst_xold subst lsv) r)
    (P1 := fun sm => forall subst,
                      (forall r', r <> r' -> svfree (subst r') r) ->
                      test_smfree sm r = true -> smfree (sm_subst_xold subst sm) r);
    simpl; intros; autorewrite with bools in *; intuition (congruence || eauto).
Qed.

Fixpoint test_seq_rclobberable (l: list (reg*sval)) r: bool :=
  match l with
  | nil => true
  | (r',sv)::l => 
      negb (Pos.eqb r r')
      &&& test_svfree sv r
      &&& test_seq_rclobberable l r
  end.

Lemma default_preserves_free si r r':
  r <> r' ->
  sifree si r -> 
  svfree (default si r') r.
Proof.
  unfold default, sifree.
  intros DIFF H.
  autodestruct.
  intros EQ.
  destruct (only_live_input_dec r' s) as [X|X].
  { inv X. simpl. congruence. }
  eapply H; eauto.
Qed.

Local Hint Resolve test_svfree_correct default_preserves_free si_gempty: core.

Lemma test_seq_rclobberable_correct (l: list (reg*sval)) r: forall (si: glueinv),
  sifree si r ->
  si r = None ->
  test_seq_rclobberable l r = true -> sifree (csasv_exec_seq l si) r /\ (csasv_exec_seq l si r)=None.
Proof.
  induction l as [|(r',sv) l]; simpl; auto.
  intros si SVFREE EQNONE1; autorewrite with bools.
  intros ((DIFF & TESTsv) & TESTl).
  eapply IHl; eauto.
  - intros r1. unfold si_apply at 1; simpl.
    destruct (Pos.eq_dec r' r1).
    + subst. erewrite PTree.gss; eauto.
      intros; try_simplify_someHyps.
    + rewrite PTree.gso; eauto.
  - unfold si_apply at 1; simpl.
    rewrite PTree.gso; eauto.
Qed.

(** NB: test_rclobberable is linear in the size of [csi] *)
Definition test_rclobberable (csi: csasv) r: bool := test_seq_rclobberable csi.(seq) r.

Theorem test_rclobberable_only_liveness csi r sv: test_rclobberable csi r = true -> csi r = Some sv -> sv = fSinput r.
Proof.
  unfold test_rclobberable; intros SEQ EQ.
  eapply (test_seq_rclobberable_correct (seq csi) r si_empty) in SEQ; eauto.
  + destruct SEQ as (_&EQNONE).
    exploit csi_alive_get; eauto.
    intros; subst.
    unfold default. rewrite EQNONE. auto.
  + intros r' sv'. erewrite si_gempty. congruence.
Qed.

Lemma sifree_si_empty r: sifree si_empty r.
Proof.
  intros r' sv H. rewrite si_gempty in *. congruence.
Qed.
Local Hint Resolve sifree_si_empty: core.

Theorem test_rclobberable_sifree csi r: test_rclobberable csi r = true -> sifree csi r.
Proof.
  unfold test_rclobberable; intros SEQ r' sv EQ ONLY.
  exploit csi_alive_get; eauto.
  intros; subst.
  eapply (test_seq_rclobberable_correct (seq csi) r si_empty) in SEQ; eauto.
  destruct SEQ as (SIFREE&EQNONE).
  generalize ONLY; clear ONLY.
  unfold default.
  autodestruct.
  - intros; exploit SIFREE; eauto.
  - simpl. intros ONLY X H; subst. destruct X. constructor.
Qed.


Definition only_liveness (si: glueinv): Prop :=
  forall r sv, si r = Some sv -> sv=fSinput r.

Definition test_only_liveness (csi: csasv): bool := csi.(seq) &&& true.

Theorem test_only_liveness_correct csi: test_only_liveness csi = true -> only_liveness csi.
Proof.
  unfold test_only_liveness; intros H1 r sv H2.
  exploit csi_alive_get; eauto. intros; subst.
  destruct (seq csi); try congruence.
  unfold default; simpl. rewrite si_gempty; auto.
Qed.

Definition test_clobberable (csi: csasv) (res: reg): bool 
  := test_rclobberable csi res &&& test_csifreem csi.

Local Hint Resolve test_rclobberable_only_liveness test_rclobberable_sifree test_csifreem_correct: core.

Theorem test_clobberable_correct res csi:
  test_clobberable csi res = true -> clobbered_compat csi res.
Proof.
  unfold test_clobberable; autorewrite with bools.
  intuition; constructor; eauto.
Qed.

(*
(** SIMPLE TESTS OF test_clobberable (checking that it does not return always "false") *)
Local Open Scope positive.
Import ListNotations.

Definition essai := Eval vm_compute in {| seq := [(2,(fSinput 3))]; outputs := Regset.add 1 (Regset.add 2 (Regset.singleton 3)) |}.

Eval vm_compute in (essai 1).
Eval vm_compute in (essai 2).
Eval vm_compute in (essai 3).
Eval vm_compute in (essai 4).

Eval vm_compute in (test_clobberable essai 1).
Eval vm_compute in (test_clobberable essai 2).
Eval vm_compute in (test_clobberable essai 3).
Eval vm_compute in (test_clobberable essai 4).
*)