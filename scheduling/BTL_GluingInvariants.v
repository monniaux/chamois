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

(* A more "compact" (and "dynamic") representation of symbolic invariants as a sequential assignments of symbolic values, with a finite output

This is the (abstract) syntax of invariants for oracles !

*) 
Record sasv := {
  seq: list (reg * sval);
  outputs: Regset.t;
}.

Definition default (si: reg -> option sval) (r: reg): sval :=
  match si r with 
  | Some sv' => sv' 
  | None => fSinput r
  end.

(* subst in invariants except under Old operator *)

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
  | Sold sv => sv_subst_xold (fun r => fSinput r) sv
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

Fixpoint sasv_exec_rec (l: list (reg*sval)) (si: glueinv): glueinv :=
  match l with
  | nil => si
  | (r,sv)::l => sasv_exec_rec l (PTree.set r (sv_subst_xold (default si) sv) si)
  end.

Definition si_empty: glueinv := (@PTree.empty _).

Fixpoint build_alive (subst: reg -> sval) (l: list reg) :=
  match l with
  | nil => si_empty
  | r::l => PTree.set r (subst r) (build_alive subst l)
  end.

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

Definition siof (osi: sasv): glueinv :=
  let si := sasv_exec_rec osi.(seq) si_empty in
  build_alive (default si) (Regset.elements osi.(outputs)).

Lemma osi_In (osi: sasv) r:
  Regset.In r osi.(outputs) -> siof osi r = Some (default (sasv_exec_rec osi.(seq) si_empty) r).
Proof.
  intros; eapply build_alive_In; simpl.
  rewrite <- RegsetIn_elements_equiv; eauto.
Qed.

Lemma osi_alive (osi: sasv) r sv:
  siof osi r = Some sv -> Regset.In r osi.(outputs).
Proof.
  intros; exploit build_alive_alive; eauto.
  rewrite -> RegsetIn_elements_equiv; eauto.
Qed.

Lemma osi_alive_get (osi: sasv) r sv:
  siof osi r = Some sv -> sv = default (sasv_exec_rec osi.(seq) si_empty) r.
Proof.
  intros; exploit osi_alive; eauto.
  intros; exploit osi_In; eauto.
  congruence.
Qed.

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

(* WARNING: free except in "live inputs" constraints *)
Definition sifree (si: reg -> option sval) (res: reg): Prop :=
  forall r sv, si r = Some sv -> ~(only_live_input r sv) -> svfree sv res.

Definition sifreem (si: reg -> option sval): Prop :=
  forall r sv, si r = Some sv -> svfreem sv.

(** An internal representation of invariants in the simulation checker.

In the set of output registers, we distinguish those not defined in [seq] (which thus satisfy [r=fSinput r]).

Remark: lazily, the simulation checker will consider that the set of register [r] such that [r = fSinput r] is those not defined in [seq] !

This means that an oracle should not put in [seq] an assignment like [r := Old(fSinput r)].
This may not behave as expected in the simulation checker.

*)

(* static information on symbolic values and invariants *)
Record svinfo: Type := {
  svi_inputs: Regset.t ; (* the set of input registers *)
  svi_nomem: bool;       (* true if no access to the memory *)
}.

Definition svinfo_correct (svi: svinfo) (FREEr: reg -> Prop) (FREEM: Prop) : Prop :=
  (forall r, ~Regset.In r (svi_inputs svi) -> FREEr r) /\ (svi_nomem svi = true -> FREEM).

Record xsasv := {
  the_sasv:> sasv;
  in_seq: Regset.t;
  the_svi:> svinfo;
  svi_aux_correct: svinfo_correct the_svi (sifree (siof the_sasv)) (sifreem (siof the_sasv));
  not_in_seq_correct: forall r, ~Regset.In r in_seq -> sasv_exec_rec the_sasv.(seq) si_empty r = None
}.

Definition siofx (xsi: xsasv): glueinv := siof xsi.
Coercion siofx: xsasv >-> glueinv.

Lemma xsi_svi_inputs (xsi: xsasv) r: ~Regset.In r xsi.(svi_inputs) -> sifree xsi r.
Proof.
  intros H; destruct (svi_aux_correct xsi); eauto.
Qed.

Lemma xsi_svi_nomem (xsi: xsasv): xsi.(svi_nomem)=true -> sifreem xsi.
Proof.
  intros H; destruct (svi_aux_correct xsi); eauto.
Qed.

Open Scope lazy_bool_scope.

Lemma andb_rew (a b: bool): (a &&& b) = true <-> (a=true /\ b=true).
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Lemma negb_rew a: negb a = true <-> a = false.
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Hint Rewrite andb_rew negb_rew: bools.

Definition test_xsifree (xsi: xsasv) (res: reg): bool := negb (Regset.mem res xsi.(svi_inputs)).

Lemma test_xsifree_correct xsi res: test_xsifree xsi res = true -> sifree xsi res.
Proof.
  unfold test_xsifree; autorewrite with bools.
  intros H.
  apply xsi_svi_inputs; eauto.
  intro I; exploit Regset.mem_1; eauto.
  congruence.
Qed.

Lemma xsi_In (xsi: xsasv) r:
  Regset.In r xsi.(outputs) -> xsi r = Some (default (sasv_exec_rec xsi.(seq) si_empty) r).
Proof.
  intros; exploit osi_In; eauto.
Qed.

Lemma xsi_alive (xsi: xsasv) r sv:  
  xsi r = Some sv -> Regset.In r xsi.(outputs).
Proof.
  intros; exploit osi_alive; eauto.
Qed.

Lemma xsi_notIn (xsi: xsasv) r:
  ~(Regset.In r xsi.(outputs)) -> xsi r = None.
Proof.
  intros. destruct (xsi r) eqn: X; auto.
  destruct H.
  exploit xsi_alive; eauto.
Qed.

Lemma only_live_correct (xsi: xsasv) r sv: xsi r = Some sv -> ~(Regset.In r xsi.(in_seq)) -> sv = (fSinput r).
Proof.
  intros; exploit osi_alive_get; eauto.
  unfold default. erewrite not_in_seq_correct; eauto.
Qed.

Definition test_only_live_input (xsi: xsasv) r: bool := negb (Regset.mem r xsi.(in_seq)).

Lemma test_only_live_input_correct xsi r sv: 
  test_only_live_input xsi r = true -> 
  xsi r = Some sv -> sv = (fSinput r).
Proof.
  unfold test_only_live_input; autorewrite with bools.
  intros; exploit only_live_correct; eauto.
  intro I; exploit Regset.mem_1; eauto.
  congruence.
Qed.

Definition only_liveness (si: glueinv): Prop :=
  forall r sv, si r = Some sv -> sv=fSinput r.

Definition test_only_liveness (xsi: xsasv): bool := Regset.is_empty xsi.(in_seq).

Lemma test_only_liveness_correct xsi: test_only_liveness xsi = true -> only_liveness xsi.
Proof.
  unfold test_only_liveness; intros H1 r sv H2.
  exploit only_live_correct; eauto.
  intro I; exploit Regset.is_empty_2; eauto.
Qed.

Definition svi_empty := {| svi_inputs:=Regset.empty; svi_nomem := true |}.

Lemma svi_empty_correct:
  svinfo_correct svi_empty (sifree si_empty) (sifreem si_empty).
Proof.
  unfold si_apply; split.
  - intros res H r sv H1. rewrite PTree.gempty in *; congruence.
  - intros H r sv H1. rewrite PTree.gempty in *; congruence.
Qed.

Program Definition xsi_empty: xsasv := 
  {| the_sasv := {| seq:= nil; outputs := Regset.empty |}; 
     the_svi := svi_empty;
     in_seq := Regset.empty |}.
Obligation 1.
  unfold siof; simpl.
  apply svi_empty_correct.
Qed.
Obligation 2.
  exploit PTree.gempty; eauto.
Qed.

Lemma xsid_gempty r: xsi_empty r = None.
Proof.
  eapply xsi_notIn; simpl; eauto.
  eapply Regset.empty_1; eauto.
Qed.

Local Open Scope option_monad_scope.

Program Definition xsi_remove r (xsi: xsasv) : xsasv :=
  {| the_sasv := {| seq:= xsi.(seq); outputs := Regset.remove r xsi.(outputs) |}; 
     the_svi := xsi; 
     in_seq := xsi.(in_seq) |}
.
Obligation 1.
  unfold si_apply; split.
  - intros res H r0 sv H1.
    exploit osi_alive_get; eauto. simpl. intros EQ.
    exploit osi_alive; eauto.
    simpl.
    destruct (Pos.eq_dec r r0).
    + subst; intros.
      exploit Regset.remove_1; eauto.
      intuition.
    + intros H3; exploit Regset.remove_3; eauto.
      intros; exploit xsi_svi_inputs; eauto.
      subst; apply xsi_In; auto.
  - intros H r0 sv H1.
    exploit osi_alive_get; eauto. simpl. intros EQ.
    exploit osi_alive; eauto.
    simpl.
    destruct (Pos.eq_dec r r0).
    + subst; intros.
      exploit Regset.remove_1; eauto.
      intuition.
    + intros H3; exploit Regset.remove_3; eauto.
      intros; exploit xsi_svi_nomem; eauto.
      subst; apply xsi_In; auto.
Qed.
Obligation 2.
  exploit not_in_seq_correct; eauto.
Qed.

Lemma xsi_grs xsi r: (xsi_remove r xsi) r = None.
Proof.
  eapply xsi_notIn; simpl.
  intro X; eapply Regset.remove_1; eauto.
Qed.

Lemma xsi_gro xsi r1 r2:
  r1 <> r2 -> (xsi_remove r1 xsi) r2 = xsi r2.
Proof.
  intros. destruct ((xsi_remove r1 xsi) r2) eqn: H0.
  - exploit osi_alive_get; eauto.
    simpl; intros; subst.
    exploit xsi_alive; eauto.
    unfold xsi_remove; simpl.
    intros; exploit Regset.remove_3; eauto.
    intros; erewrite xsi_In; eauto.
  - intros; erewrite xsi_notIn; eauto.
    intros X. exploit Regset.remove_2; eauto.
    intros; exploit (xsi_In (xsi_remove r1 xsi)); eauto.
    congruence.
Qed.

Record clobbered_compat (xsi: xsasv) (res: reg): Prop := { 
  res_is_free: sifree (xsi_remove res xsi) res;
  mem_is_free: sifreem (xsi_remove res xsi);
  res_only_live: forall sv, xsi res = Some sv -> sv = fSinput res
}.

Definition xsi_clobber (res: reg) (xsi: xsasv) : option xsasv :=
  let xsi' := xsi_remove res xsi in
  ASSERT test_xsifree xsi' res IN
  ASSERT xsi'.(svi_nomem) IN
  ASSERT test_only_live_input xsi res IN
  Some xsi'.

Lemma xsi_clobber_correct res xsi xsi':
  xsi_clobber res xsi = Some xsi'
  -> clobbered_compat xsi res /\ forall r, (xsi_remove res xsi r) = (xsi' r).
Proof.
  unfold xsi_clobber.
  repeat autodestruct.
  intros; try_simplify_someHyps; simpl; intuition.
  constructor; eauto.
  - eapply (test_xsifree_correct (xsi_remove res xsi) res); eauto.
  - eapply (xsi_svi_nomem (xsi_remove res xsi)); eauto.
  - intros; exploit test_only_live_input_correct; eauto.
Qed.

Definition gluemap := PTree.t xsasv.  (* symbolic invariants map *)

Definition gm_empty: gluemap := (@PTree.empty _).

Definition gm_apply (gm: gluemap) (pc: positive) :=
  match gm!pc with
  | Some xsi => xsi
  | _ => xsi_empty  (* by default: the xsi is empty *)
  end.
Coercion gm_apply: gluemap >-> Funclass.

(** * Computing xsasv from sasv *)

(** Update svinfos on sasv assignment *)

Fixpoint svi_subst (inputs: reg -> Regset.t) (sv: sval) (svi:svinfo): svinfo :=
  match sv with
  | Sinput r _ => {| svi_inputs := Regset.union (inputs r)  svi.(svi_inputs);
                     svi_nomem := svi.(svi_nomem) |}
  | Sop op l _ =>
     lsvi_subst inputs l 
         {| svi_inputs := svi.(svi_inputs);
            svi_nomem := svi.(svi_nomem) &&& negb (op_depends_on_memory op) |}
  | Sload sm _ _ _ lsv _ =>
     lsvi_subst inputs lsv 
        {| svi_inputs := smupdate_inputs inputs sm svi.(svi_inputs);
           svi_nomem := false |}
  | Sold sv => svi_subst Regset.singleton sv svi
  end
with lsvi_subst inputs (lsv: list_sval) (svi:svinfo): svinfo :=
  match lsv with
  | Snil _ => svi
  | Scons sv lsv' _ =>
    lsvi_subst inputs lsv' (svi_subst inputs sv svi)
  end
with smupdate_inputs inputs (sm: smem) (i: Regset.t) : Regset.t :=
  match sm with
  | Sinit _ => i
  | Sstore sm _ _ lsv srce _ =>
     let svi1 := svi_subst inputs srce {| svi_inputs := i; svi_nomem := false;  |} in
     let svi2 := lsvi_subst inputs lsv svi1 in
     smupdate_inputs inputs sm svi2.(svi_inputs)
  end.

Local Hint Resolve Regset.union_2 Regset.union_3 Regset.singleton_2: core.

Lemma svi_subst_correct sv:
  forall (subst: reg -> sval) (inputs: reg -> Regset.t) (Hsubst: forall r1 r2, ~Regset.In r2 (inputs r1) -> svfree (subst r1) r2) svi,
      (forall r, svi.(svi_nomem) = true -> svfreem (subst r)) ->
      svinfo_correct (svi_subst inputs sv svi) 
                (fun r => svfree (sv_subst_xold subst sv) r /\ ~Regset.In r (svi_inputs svi)) 
                (svfreem (sv_subst_xold subst sv) /\ svi_nomem svi = true).
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => forall (subst: reg -> sval) (inputs: reg -> Regset.t) (Hsubst: forall r1 r2, ~Regset.In r2 (inputs r1) -> svfree (subst r1) r2) svi,
           (forall r, svi.(svi_nomem) = true -> svfreem (subst r)) ->
           svinfo_correct (lsvi_subst inputs lsv svi) 
                          (fun r => lsvfree (lsv_subst_xold subst lsv) r /\ ~Regset.In r (svi_inputs svi))
                          (lsvfreem (lsv_subst_xold subst lsv) /\ svi_nomem svi = true))
    (P1 := fun sm => forall (subst: reg -> sval) (inputs: reg -> Regset.t) (Hsubst: forall r1 r2, ~Regset.In r2 (inputs r1) -> svfree (subst r1) r2) i r, 
           ~Regset.In r (smupdate_inputs inputs sm i) -> (smfree (sm_subst_xold subst sm) r /\ ~Regset.In r i)); 
    unfold svinfo_correct in *; simpl in *; (try tauto); intros.
  + (* Sinput *)
    constructor; simpl in *; intuition eauto.
  + (* Sop *)
    exploit IHsv.
    3: {  intros (X & Y); constructor.
          - intros r H0; exploit X; eauto.
          - intros H0; exploit Y; eauto.
            simpl in *; autorewrite with bools in *; intuition.
    }
    all: simpl in *; intros; autorewrite with bools in *; intuition. 
  + (* Sload *) admit.
  + (* Sold *)
    exploit IHsv.
    3: {  intros (X & Y); constructor; eauto. }
    all: simpl; intuition (subst; eauto).
  + (* Scons *) admit.
  + (* Sstore *) admit.
Admitted.

Definition svi_subst_main (inputs: reg -> Regset.t) (nomem: bool) (sv: sval): svinfo 
 := svi_subst inputs sv {| svi_inputs := Regset.empty; svi_nomem := nomem |}.

Lemma svi_subst_main_correct (inputs: reg -> Regset.t) (nomem: bool) (subst: reg -> sval) (sv: sval) 
  (Hsubst_reg: forall r1 r2, ~Regset.In r2 (inputs r1) -> svfree (subst r1) r2)
  (Hsubst_mem: forall r1, nomem = true -> svfreem (subst r1))
  : svinfo_correct (svi_subst_main inputs nomem sv) 
                (fun r => svfree (sv_subst_xold subst sv) r) 
                (svfreem (sv_subst_xold subst sv) /\ nomem = true).
Proof.
  unfold svi_subst_main. exploit svi_subst_correct; eauto.
  2: { unfold svinfo_correct. 
       intros (REG&MEM). constructor.
       + intros; exploit REG; intuition eauto.
       + intros; exploit MEM; intuition eauto.
     }
  simpl; intros; eauto.
Qed.

Local Definition ext (inputs:PTree.t Regset.t) (r: reg): Regset.t :=
  match inputs!r with
  | Some i => i
  | None => Regset.singleton r
  end.

Fixpoint svi_exec_rec (l: list (reg*sval)) (inputs: PTree.t Regset.t) (nomem: bool): (PTree.t Regset.t)*bool :=
  match l with
  | nil => (inputs, nomem)
  | (r,sv)::l => 
     let svi := svi_subst_main (ext inputs) nomem sv in
     svi_exec_rec l (PTree.set r svi.(svi_inputs) inputs) svi.(svi_nomem)
  end.

Definition svi_match (res: PTree.t Regset.t * bool) (si: glueinv) :=
    (forall r1 r2, ~Regset.In r2 (ext (fst res) r1) -> svfree (default si r1) r2)
 /\ (forall r1, snd res = true -> svfreem (default si r1))
 /\ (forall r, (fst res)!r=None <-> si!r=None).


Lemma svi_exec_rec_correct (l: list (reg*sval)): forall inputs nomem (si: glueinv),
   svi_match (inputs, nomem) si
   -> svi_match (svi_exec_rec l inputs nomem) (sasv_exec_rec l si).
Proof.
  induction l as [|(r,sv)]; simpl; auto.
  intros; eapply IHl; eauto.
  destruct H as (REG&MEM&DOM). simpl in *.
  exploit (svi_subst_main_correct (ext inputs) nomem (default si) sv); eauto.
  intros (REG0&MEM0); constructor; [| constructor]; simpl.
  - intros r1 r2 X.
    destruct (Pos.eq_dec r r1).
    + subst.
      unfold si_apply at 1, default at 1; simpl.
      erewrite PTree.gss; eauto.
      exploit REG0; eauto.
      intros H. apply X.
      unfold ext at 1; simpl.
      rewrite PTree.gss; eauto.
    + unfold si_apply at 1, default at 1; simpl.
      rewrite PTree.gso; eauto.
      eapply REG.
      intros H. apply X.
      unfold ext. erewrite PTree.gso; eauto.
  - intros r1 H. exploit MEM0; eauto.
    intros (H1 & NOMEM).
    unfold si_apply at 1, default at 1; simpl.
    destruct (Pos.eq_dec r r1).
    + subst. erewrite PTree.gss; eauto.
    + erewrite PTree.gso; eauto.
  - intros r0. destruct (Pos.eq_dec r0 r).
    + subst; rewrite !PTree.gss; intuition congruence.
    + rewrite !PTree.gso; eauto.
Qed.

(** TODO: tail-recursive function using PTree.fold directly ? *)

Fixpoint svi_alive (outputs: Regset.t) (inputs: list (reg * Regset.t)) : Regset.t * Regset.t :=
  match inputs with
  | nil => (Regset.empty, Regset.empty)
  | (r,s)::l =>
     let (ins, inp) := svi_alive outputs l in
     if Regset.mem r outputs then
         (Regset.add r ins, Regset.union s inp)
     else (Regset.add r ins, inp)
  end.

Local Hint Resolve Regset.add_1 Regset.add_2 Regset.add_3 Regset.union_2 Regset.union_3: core.

Lemma svi_alive_in_seq inputs outputs r: List.In r (List.map fst inputs) -> Regset.In r (fst (svi_alive outputs inputs)).
Proof.
  induction inputs as [|(r1,s1) l]; simpl; try tauto.
  destruct (svi_alive outputs l) as (ins, inp). simpl in *.
  intros [H|H]; autodestruct; simpl; auto.
Qed.

Lemma svi_alive_inputs inputs outputs r1 r s1:
  List.In (r1,s1) inputs ->
  Regset.In r1 outputs ->
  Regset.In r s1 ->
  Regset.In r (snd (svi_alive outputs inputs)).
Proof.
  induction inputs as [|(r2,s2) l]; simpl; try tauto.
  destruct (svi_alive outputs l) as (ins, inp). simpl in *.
  intros [H|H] H1 H2.
  { inv H. rewrite Regset.mem_1; simpl; auto. }
  autodestruct; simpl; auto.
Qed.


Definition make_infos (osi: sasv): svinfo * Regset.t :=
  let (inputs, nomem) := svi_exec_rec osi.(seq) (PTree.empty _) true in
  let (is, i) := svi_alive osi.(outputs) (PTree.elements inputs) in
  ({| svi_inputs := i; svi_nomem := nomem |}, is).

Lemma svi_match_si_empty: svi_match (PTree.empty _, true) si_empty.
Proof.
  constructor; [| constructor]; simpl; intros; try constructor; unfold ext, default, si_apply, si_empty in *;
  try rewrite !PTree.gempty in *; simpl in *; auto.
Qed.

Local Hint Resolve svi_match_si_empty PTree.elements_correct: core.

Lemma make_infos_correct osi:
    svinfo_correct (fst (make_infos osi)) (sifree (siof osi)) (sifreem (siof osi))
 /\ forall r, ~Regset.In r (snd (make_infos osi)) -> sasv_exec_rec (seq osi) si_empty r = None.
Proof.
  unfold make_infos; 
  intros; exploit (svi_exec_rec_correct (seq osi)); eauto.
  repeat autodestruct; simpl.
  intros ALIVE EXECREC (INFOS&INSEQ&DOM). unfold siof. repeat constructor; simpl in *.
  - intros r H r1 sv H1 NOLIVENESS.
    exploit build_alive_alive; eauto.
    intros; exploit build_alive_In; eauto.
    erewrite H1; try_simplify_someHyps.
    intros; eapply INFOS.
    unfold ext. autodestruct.
    + intros H3 INPUTS. eapply H. clear H.
      exploit (svi_alive_inputs (PTree.elements t0) (outputs osi) r1); eauto.
      { rewrite RegsetIn_elements_equiv; auto. }
      rewrite ALIVE; simpl. auto.
    + (* absurd case because of NOLIVENESS hypothesis from sifree definition ! *)
      intros X H2. exploit Regset.singleton_1; eauto.
      intros; subst. apply NOLIVENESS.
      unfold default, si_apply. rewrite DOM in X.
      rewrite X. constructor.
  - intros H r sv H1; subst.
    exploit build_alive_alive; eauto.
    intros; exploit build_alive_In; eauto.
    erewrite H1; try_simplify_someHyps.
  - intros r H; unfold si_apply; rewrite <- DOM.
    destruct (PTree.get _ _) as [s|] eqn: X; auto.
    destruct H. exploit (svi_alive_in_seq (PTree.elements t0) (outputs osi) r).
    + rewrite in_map_iff. exists (r, s); intuition auto.
    + rewrite ALIVE; simpl; auto.
Qed.


Program Definition make_xsi (osi: sasv) : xsasv :=
  match make_infos osi with
  | (svi, is) => {| the_sasv := osi; the_svi := svi; in_seq := is |}
  end.
Obligation 1.
  destruct (make_infos_correct osi).
  rewrite <- Heq_anonymous in *. simpl in *. auto.
Qed.
Obligation 2.
  destruct (make_infos_correct osi).
  rewrite <- Heq_anonymous in *. simpl in *. auto.
Qed.

(*
(** SIMPLE TESTS OF xsi_clobber (checking that it does not return always "None") *)
Local Open Scope positive.
Import ListNotations.

Definition essai := Eval vm_compute in (make_xsi {| seq := [(2,(fSinput 3))]; outputs := Regset.add 1 (Regset.add 2 (Regset.singleton 3)) |}).

Eval vm_compute in (essai 1).
Eval vm_compute in (essai 2).
Eval vm_compute in (essai 3).
Eval vm_compute in (essai 4).

Eval vm_compute in (SOME xsi <- xsi_clobber 1 essai IN Some (siof xsi)).
Eval vm_compute in (SOME xsi <- xsi_clobber 2 essai IN Some (siof xsi)).
Eval vm_compute in (SOME xsi <- xsi_clobber 3 essai IN Some (siof xsi)).
Eval vm_compute in (SOME xsi <- xsi_clobber 4 essai IN Some (siof xsi)).
*)
