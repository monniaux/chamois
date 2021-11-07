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

(** * Syntax of symbolic values and Invariants *)

(** symbolic value *)
Inductive sval :=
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


Scheme sval_mut := Induction for sval Sort Prop
with list_sval_mut := Induction for list_sval Sort Prop
with smem_mut := Induction for smem Sort Prop.

Definition glueinv := PTree.t sval.     (* gluing invariant at one control point *)

(** * A few syntactic properties on invariants *)

(* gluing invariant at the function entry-point:
   should only contain liveness information.
*)
Inductive only_live_input (r: reg): sval -> Prop :=
  | only_live_input_intro hid: only_live_input r (Sinput r hid).

Fixpoint svfree (sv: sval) (r:reg): Prop :=
  match sv with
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

(**

We compute some global informations about invariants for fast syntactic checks.
This should be generalizable when we will switch for a "compact" representation of invariants.

*)

Record svinfo: Type := {
  svi_inputs: Regset.t ;
  svi_nomem: bool;
  svi_isinput: option reg;
}.

Definition sv_empty := {| svi_inputs:=Regset.empty; svi_nomem := true; svi_isinput := None |}.

Open Scope lazy_bool_scope.

Fixpoint svupdate_info (sv: sval) (svi:svinfo): svinfo :=
  match sv with
  | Sinput r _ => {| svi_inputs := Regset.add r svi.(svi_inputs);
                     svi_nomem := svi.(svi_nomem);
                     svi_isinput := Some r |}
  | Sop op l _ =>
     lsvupdate_info l {| svi_inputs := svi.(svi_inputs);
                         svi_nomem := svi.(svi_nomem) &&& negb (op_depends_on_memory op);
                         svi_isinput := None |}
  | Sload sm _ _ _ lsv _ =>
     lsvupdate_info lsv {| svi_inputs := smupdate_inputs sm svi.(svi_inputs);
                           svi_nomem := false;
                           svi_isinput := None |}
  end
with lsvupdate_info (lsv: list_sval) (svi:svinfo): svinfo :=
  match lsv with
  | Snil _ => svi
  | Scons sv lsv' _ =>
    lsvupdate_info lsv' (svupdate_info sv svi)
  end
with smupdate_inputs (sm: smem) (inputs: Regset.t) : Regset.t :=
  match sm with
  | Sinit _ => inputs
  | Sstore sm _ _ lsv srce _ =>
     let svi1 := svupdate_info srce {| svi_inputs := inputs; svi_nomem := false; svi_isinput := None |} in
     let svi2 := lsvupdate_info lsv svi1 in
     smupdate_inputs sm svi2.(svi_inputs)
  end.


Definition svinfo_correct (svi: svinfo) (FREEr ISINPUT: reg -> Prop) (FREEM: Prop) : Prop :=
  (forall r, ~Regset.In r (svi_inputs svi) -> FREEr r) /\ (forall r, svi_isinput svi = Some r -> ISINPUT r) /\ (svi_nomem svi = true -> FREEM).

Lemma andb_rew (a b: bool): (a &&& b) = true <-> (a=true /\ b=true).
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Lemma negb_rew a: negb a = true <-> a = false.
Proof.
  destruct a; simpl; intuition congruence.
Qed.

Hint Rewrite andb_rew negb_rew: bools.

Local Hint Constructors only_live_input: core.

Lemma svupdate_info_correct sv:
  forall svi, svinfo_correct (svupdate_info sv svi) 
                (fun r => svfree sv r /\ ~Regset.In r (svi_inputs svi)) 
                (fun r => only_live_input r sv) 
                (svfreem sv /\ svi_nomem svi = true).
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => forall svi, svinfo_correct (lsvupdate_info lsv svi) 
                                  (fun r => lsvfree lsv r /\ ~Regset.In r (svi_inputs svi))
                                  (fun r => False)
                                  (lsvfreem lsv /\ svi_nomem svi = true))
    (P1 := fun sm => forall i r, ~Regset.In r (smupdate_inputs sm i) -> (smfree sm r /\ ~Regset.In r i)); 
    unfold svinfo_correct in *; simpl in *; try tauto.
  + intros svi; constructor; simpl in *; intuition subst.
    - exploit Regset.add_1; eauto.
    - exploit Regset.add_2; eauto.
    - inv H; auto.
  + intros svi; constructor; simpl in *.
    - exploit IHsv; eauto.
      intros (X & _) r H; exploit X; eauto.
    - constructor; simpl in *.
      -- exploit IHsv; eauto.
         intros (_ & X & _) r H. exploit X; intuition eauto.
      -- exploit IHsv; eauto.
         intros (_ & _ & X) H.  exploit X; eauto.
         simpl in *; autorewrite with bools in *; intuition.
Admitted.


Definition gi_apply (gi: glueinv) r: option sval := gi!r.
Coercion gi_apply: glueinv >-> Funclass.

Definition gi_empty: glueinv := (@PTree.empty _).

Definition gi_remove (r: reg) (gi: glueinv): glueinv :=
  PTree.remove r gi.

Lemma gi_gro gi r1 r2:
  r1 <> r2 -> ((gi_remove r1 gi) r2) = (gi r2).
Proof.
  unfold gi_apply, gi_remove.
  intros; rewrite PTree.gro; auto.
Qed.

Lemma gi_grs gi r: (gi_remove r gi) r = None.
Proof.
  unfold gi_apply, gi_remove.
  intros; rewrite PTree.grs; auto.
Qed.


Record xglueinv:= {
  the_gi:> glueinv;
  svinfos: PTree.t svinfo;
  svinfos_correct: forall r sv, the_gi r = Some sv -> 
   exists svi, svinfos!r = Some svi /\ svinfo_correct svi (svfree sv) (fun r => only_live_input r sv) (svfreem sv) 
}.

Program Definition xgi_build gi := {| the_gi := gi; svinfos := PTree.map1 (fun sv => svupdate_info sv sv_empty) gi |}.
Obligation 1.
  rewrite PTree.gmap1. unfold gi_apply in *.
  try_simplify_someHyps.
  intros; eexists; split; eauto.
  exploit svupdate_info_correct. unfold svinfo_correct; intuition eauto.
  - exploit H1; intuition eauto.
  - exploit H3; intuition eauto.
Qed.

Program Definition xgi_remove r (xgi: xglueinv) :=  
  {| the_gi := gi_remove r xgi; 
     svinfos := PTree.remove r xgi.(svinfos) |}.
Obligation 1.
  destruct (Pos.eq_dec r r0).
  + subst. rewrite gi_grs in *. congruence.
  + rewrite gi_gro in *; eauto. exploit svinfos_correct; eauto.
    rewrite PTree.gro; auto.
Qed.

(** TODO: Put this in PTree ? *)
Definition pforall1 {A} (p: A -> bool)  (t: PTree.t A): bool := 
 PTree.fold1 (fun (b:bool) x => b &&& p x) t true.

Lemma ptree_forall1_correct A (p: A -> bool) t: pforall1 p t = true -> forall r x, t!r = Some x -> p x = true.
Proof.
  unfold pforall1. 
  intros X r x H.
  exploit PTree.elements_correct; eauto.
  generalize x; clear x H.
  generalize X; clear X.
  rewrite PTree.fold1_spec.
  set (b:=true).
  unfold b at 2 3.
  intros X.
  change (if b then forall x : A, In (r, x) (PTree.elements t) -> p x = true else False).
  generalize b X; clear b X.
  induction (PTree.elements _) as [|l]; simpl; intuition subst.
  + intros; intuition.
  + exploit IHl; eauto.
    simpl.
    repeat autodestruct; simpl; intuition.
    inv H1. auto.
Qed.

Definition pforall {A} (p: positive -> A -> bool)  (t: PTree.t A): bool := 
 PTree.fold (fun (b:bool) r x => b &&& p r x) t true.

Definition gifree (gi: glueinv) (res: reg): Prop :=
  forall r sv, (gi!r) = Some sv -> svfree sv res.

Definition test_gifree xgi (res: reg): bool :=
  pforall1 (fun svi => negb (Regset.mem res svi.(svi_inputs))) xgi.(svinfos).

Lemma test_gifree_correct xgi res: test_gifree xgi res = true -> gifree xgi res.
Proof.
  unfold test_gifree, gifree.
  intros X r sv H.
  exploit svinfos_correct; eauto. clear H.
  intros (svi & EQsvi & Hsvi).
  exploit ptree_forall1_correct; eauto.
  simpl in *. autorewrite with bools in *.
  intros; destruct Hsvi as (Z & _ & _).
  eapply Z; eauto.
  intro I; exploit Regset.mem_1; eauto.
  congruence.
Qed.

Definition gifreem (gi: glueinv): Prop :=
  forall r sv, gi!r=Some sv -> svfreem sv.

Definition test_gifreem xgi: bool :=
  pforall1 svi_nomem xgi.(svinfos).

Lemma test_gifreem_correct xgi: test_gifreem xgi = true -> gifreem xgi.
Admitted.


Definition test_only_live_input r svi := match svi.(svi_isinput) with Some r' => Pos.eqb r r' | None => false end.

Lemma test_only_live_input_correct FREEr FREEm r svi sv: 
  test_only_live_input r svi = true -> 
  svinfo_correct svi FREEr (fun r => only_live_input r sv) FREEm ->
  only_live_input r sv.
Proof.
  unfold test_only_live_input.
  intros H (_ & X & _).
  eapply X.
  destruct (svi_isinput svi); simpl in *; try congruence.
  exploit Ndec.Peqb_complete; eauto.
  intros; congruence.
Qed.

Definition test_only_liveness xgi: bool :=
  pforall test_only_live_input xgi.(svinfos).

Definition only_liveness (gi: glueinv): Prop :=
  forall r sv, gi r = Some sv -> only_live_input r sv.

Lemma test_only_liveness_correct xgi: test_only_liveness xgi = true -> only_liveness xgi.
Admitted.

Record clobbered_compat (gi: glueinv) (res: reg): Prop := { 
  res_is_free: gifree (gi_remove res gi) res;
  mem_is_free: gifreem (gi_remove res gi);
  res_only_live: forall sv, gi!res = Some sv -> only_live_input res sv
}.

Local Open Scope option_monad_scope.

Definition xgi_clobber (res: reg) (xgi: xglueinv) : option xglueinv :=
  let xgi' := xgi_remove res xgi in
  ASSERT test_gifree xgi' res IN
  ASSERT test_gifreem xgi' IN
  match xgi.(svinfos)!res with
  | Some svi => ASSERT test_only_live_input res svi IN
               Some xgi'
  | None => Some xgi'
  end.

Lemma xgi_clobber_correct res xgi xgi':
  xgi_clobber res xgi = Some xgi'
  -> clobbered_compat xgi res /\ (gi_remove res xgi) = xgi'.
Proof.
  unfold xgi_clobber.
  repeat autodestruct.
  + intros; try_simplify_someHyps; simpl. intuition.
    constructor; eauto.
    - eapply (test_gifree_correct (xgi_remove res xgi) res); eauto.
    - eapply (test_gifreem_correct (xgi_remove res xgi)); eauto.
    - intros.
      exploit svinfos_correct; eauto.
      intros (svo & Hsvi & INFO).
      try_simplify_someHyps.
      intros; eapply test_only_live_input_correct; eauto.
  + intros; try_simplify_someHyps; simpl. intuition.
    constructor; eauto.
    - eapply (test_gifree_correct (xgi_remove res xgi) res); eauto.
    - eapply (test_gifreem_correct (xgi_remove res xgi)); eauto.
    - intros.
      exploit svinfos_correct; eauto.
      intros (svo & Hsvi & INFO).
      try_simplify_someHyps.
Qed.

Definition xgi_empty := xgi_build gi_empty.

Definition gluemap := PTree.t xglueinv.  (* gluing invariants map *)

Definition gm_empty: gluemap := (@PTree.empty _).

Definition gm_apply (gm: gluemap) (pc: positive) :=
  match gm!pc with
  | Some gi => gi
  | _ => xgi_empty  (* by default: the gi is empty *)
  end.
Coercion gm_apply: gluemap >-> Funclass.
