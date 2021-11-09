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
  sas_seq: list (reg * sval);
  sas_outputs: list reg;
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

Definition sasv_run (osi: sasv): glueinv :=
  let si := sasv_exec_rec osi.(sas_seq) si_empty in
  build_alive (default si) osi.(sas_outputs).

(** An internal representation of invariants in the simulation checker.

In the set of output registers we distinguish those not defined in [seq] (which thus satisfy [r=fSinput r])

Remark: lazily, the simulation checker will consider that not_in_seq contains all the set of [r] such that [r = fSinput r]

This means that an oracle should not put in [sas_seq] an assignment like [r := Old(fSinput r)].
This may not behave as expected in the simulation checker.

*)

(* static information on symbolic values *)
Record svinfo: Type := {
  svi_inputs: Regset.t ; (* the set of input registers *)
  svi_nomem: bool;       (* true if the symbolic does not access the input memory *)
}.

Record xsasv_data := {
  seq: list (reg * sval);
  not_in_seq: Regset.t;
  svinfos: PTree.t svinfo;
}.

Local Definition siof (xsi: xsasv_data): glueinv := 
  sasv_run {| sas_seq := xsi.(seq);
              sas_outputs := List.map fst (PTree.elements xsi.(svinfos)) |}.

Lemma xsi_data_In (xsi: xsasv_data) r svi:
  xsi.(svinfos)!r = Some svi -> siof xsi r = Some (default (sasv_exec_rec xsi.(seq) si_empty) r).
Proof.
  intros; eapply build_alive_In; simpl.
  exploit PTree.elements_correct; eauto.
  intros; apply (in_map fst (PTree.elements (svinfos xsi)) (r, svi)); auto.
Qed.

Lemma xsi_data_alive (xsi: xsasv_data) r sv:  
  siof xsi r = Some sv -> exists svi, xsi.(svinfos)!r = Some svi.
Proof.
  intros; exploit build_alive_alive; eauto.
  simpl. intros; exploit list_in_map_inv; eauto.
  intros ((a & svi) & H1 & H2). simpl in *; subst.
  exploit PTree.elements_complete; eauto.
Qed.

Lemma xsi_data_notIn (xsi: xsasv_data) r:
  xsi.(svinfos)!r = None -> siof xsi r = None.
Proof.
  intros; destruct (siof xsi r) eqn: X; auto.
  exploit xsi_data_alive; eauto.
  intros []. congruence.
Qed.

Lemma xsi_data_alive_get (xsi: xsasv_data) r sv:  
  siof xsi r = Some sv -> sv = default (sasv_exec_rec xsi.(seq) si_empty) r.
Proof.
  intros; exploit xsi_data_alive; eauto.
  intros (svi & X); exploit xsi_data_In; eauto.
  congruence.
Qed.

(** * A few syntactic properties on invariants that we check with the help of svinfos *)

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

Definition svinfo_correct (svi: svinfo) (FREEr: reg -> Prop) (FREEM: Prop) : Prop :=
  (forall r, ~Regset.In r (svi_inputs svi) -> FREEr r) /\ (svi_nomem svi = true -> FREEM).

Record xsasv := {
  the_xasv:> xsasv_data;
  svinfos_weak_correct: forall r sv svi, siof the_xasv r = Some sv -> the_xasv.(svinfos)!r = Some svi -> svinfo_correct svi (svfree sv) (svfreem sv);
  not_in_seq_svinfos: forall r, Regset.In r the_xasv.(not_in_seq) -> exists svi, the_xasv.(svinfos)!r = Some svi;
  not_in_seq_correct: forall r, Regset.In r the_xasv.(not_in_seq) -> sasv_exec_rec the_xasv.(seq) si_empty r = None;
}.

Definition siofx (xsi: xsasv): glueinv := siof xsi.
Coercion siofx: xsasv >-> glueinv.

Lemma only_live_correct (xsi: xsasv): forall r, Regset.In r xsi.(not_in_seq) -> xsi r = Some (fSinput r).
Proof.
  intros; exploit not_in_seq_svinfos; eauto.
  intros (svi & Hsvi).
  exploit xsi_data_In; eauto.
  unfold default. erewrite not_in_seq_correct; eauto.
Qed.

Lemma svinfos_correct (xsi: xsasv): forall r sv, xsi r = Some sv -> exists svi, xsi.(svinfos)!r = Some svi /\ svinfo_correct svi (svfree sv) (svfreem sv).
Proof.
  intros r sv X; exploit xsi_data_alive; eauto.
  intros (svi & H). exploit svinfos_weak_correct; eauto.
Qed.

Program Definition xsi_empty: xsasv := {| the_xasv := {| seq:= nil; not_in_seq := Regset.empty; svinfos := PTree.empty _ |} |}.
Obligation 1.
  rewrite PTree.gempty in *; congruence.
Qed.
Obligation 2.
  exploit Regset.empty_1; eauto. intuition.
Qed.
Obligation 3.
  exploit Regset.empty_1; eauto. intuition.
Qed.

Lemma xsid_gempty r: xsi_empty r = None.
Proof.
  eapply xsi_data_notIn; simpl.
  rewrite PTree.gempty; auto.
Qed.

Program Definition xsi_remove r (xsi: xsasv) :=  
 {| the_xasv := {| seq:= xsi.(seq); not_in_seq := Regset.remove r xsi.(not_in_seq); svinfos := PTree.remove r xsi.(svinfos) |} |}.
Obligation 1.
  destruct (Pos.eq_dec r r0).
  + subst. rewrite PTree.grs in *. congruence.
  + rewrite PTree.gro in *; eauto.
    exploit xsi_data_alive_get; eauto.
    simpl.
    intros; exploit svinfos_weak_correct; eauto.
    exploit xsi_data_In; eauto.
    congruence.
Qed.
Obligation 2.
  destruct (Pos.eq_dec r r0).
  + exploit Regset.remove_1; eauto. intuition.
  + exploit Regset.remove_3; eauto.
    intros. exploit not_in_seq_svinfos; eauto.
    intros (svi & Hsvi).
    rewrite PTree.gro; eauto.
Qed.
Obligation 3.
  destruct (Pos.eq_dec r r0).
  + exploit Regset.remove_1; eauto. intuition.
  + exploit Regset.remove_3; eauto.
    intros. exploit not_in_seq_correct; eauto.
Qed.

Lemma xsi_gro xsi r1 r2:
  r1 <> r2 -> ((xsi_remove r1 xsi) r2) = (xsi r2).
Proof.
  unfold siofx. intros. destruct ((xsi_remove r1 xsi).(svinfos)!r2) eqn: X.
  - erewrite xsi_data_In; eauto.
    simpl in X. rewrite PTree.gro in X; auto.
    erewrite xsi_data_In; eauto.
  - erewrite xsi_data_notIn; eauto.
    simpl in X. rewrite PTree.gro in X; auto.
    erewrite xsi_data_notIn; eauto.
Qed.

Lemma xsi_grs xsi r: (xsi_remove r xsi) r = None.
Proof.
  eapply xsi_data_notIn. simpl.
  rewrite PTree.grs; auto.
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

Definition sifree (si: reg -> option sval) (res: reg): Prop :=
  forall r sv, si r = Some sv -> svfree sv res.

Definition test_xsifree (xsi: xsasv) (res: reg): bool :=
  pforall1 (fun svi => negb (Regset.mem res svi.(svi_inputs))) xsi.(svinfos).

Lemma test_xsifree_correct xsi res: test_xsifree xsi res = true -> sifree xsi res.
Proof.
  unfold test_xsifree, sifree.
  intros X r sv H.
  exploit svinfos_correct; eauto. clear H.
  intros (svi & EQsvi & Hsvi).
  exploit ptree_forall1_correct; eauto.
  simpl in *. autorewrite with bools in *.
  intros; destruct Hsvi as (Z & _).
  eapply Z; eauto.
  intro I; exploit Regset.mem_1; eauto.
  congruence.
Qed.

Definition sifreem (si: reg -> option sval): Prop :=
  forall r sv, si r=Some sv -> svfreem sv.

Definition test_xsifreem (xsi: xsasv): bool :=
  pforall1 svi_nomem xsi.(svinfos).

Lemma test_xsifreem_correct xsi: test_xsifreem xsi = true -> sifreem xsi.
Admitted.

Definition test_only_live_input (xsi: xsasv) r := Regset.mem r xsi.(not_in_seq).

Lemma test_only_live_input_correct xsi r: 
  test_only_live_input xsi r = true -> 
  xsi r = Some (fSinput r).
Proof.
  unfold test_only_live_input.
  intros; apply only_live_correct.
  apply Regset.mem_2; auto.
Qed.

Definition test_only_liveness (xsi: xsasv): bool :=  (* TODO: bof bof. On pourra faire ça de façon plus simple et plus efficace *)
  pforall (fun r _ => test_only_live_input xsi r) xsi.(svinfos).

Definition only_liveness (si: glueinv): Prop :=
  forall r sv, si r = Some sv -> sv=fSinput r.

Lemma test_only_liveness_correct xsi: test_only_liveness xsi = true -> only_liveness xsi.
Admitted.

Record clobbered_compat (xsi: xsasv) (res: reg): Prop := { 
  res_is_free: sifree (xsi_remove res xsi) res;
  mem_is_free: sifreem (xsi_remove res xsi);
  res_only_live: forall sv, xsi res = Some sv -> sv = fSinput res
}.

Local Open Scope option_monad_scope.

Definition xsi_clobber (res: reg) (xsi: xsasv) : option xsasv :=
  let xsi' := xsi_remove res xsi in
  ASSERT test_xsifree xsi' res IN
  ASSERT test_xsifreem xsi' IN
  ASSERT test_only_live_input xsi res IN  (* FIXME: a revoir: trop fort! on force ici res a voir res=fSinput res *)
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
  - eapply (test_xsifreem_correct (xsi_remove res xsi)); eauto.
  - intros.
    exploit svinfos_correct; eauto.
    intros (svo & Hsvi & INFO).
    try_simplify_someHyps.
    intros; exploit test_only_live_input_correct; eauto.
    try_simplify_someHyps.
Qed.

Definition gluemap := PTree.t xsasv.  (* symbolic invariants map *)

Definition gm_empty: gluemap := (@PTree.empty _).

Definition gm_apply (gm: gluemap) (pc: positive) :=
  match gm!pc with
  | Some si => si
  | _ => xsi_empty  (* by default: the si is empty *)
  end.
Coercion gm_apply: gluemap >-> Funclass.

(**

We compute some global informations about invariants for fast syntactic checks.
This should be generalizable when we will switch for a "compact" representation of invariants.

*)


Definition sv_empty := {| svi_inputs:=Regset.empty; svi_nomem := true |}.


Fixpoint svupdate_info (sv: sval) (svi:svinfo): svinfo :=
  match sv with
  | Sinput r _ => {| svi_inputs := Regset.add r svi.(svi_inputs);
                     svi_nomem := svi.(svi_nomem);
                     |}
  | Sop op l _ =>
     lsvupdate_info l {| svi_inputs := svi.(svi_inputs);
                         svi_nomem := svi.(svi_nomem) &&& negb (op_depends_on_memory op);
                         |}
  | Sload sm _ _ _ lsv _ =>
     lsvupdate_info lsv {| svi_inputs := smupdate_inputs sm svi.(svi_inputs);
                           svi_nomem := false;
                           |}
  | Sold sv => svupdate_info sv svi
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
     let svi1 := svupdate_info srce {| svi_inputs := inputs; svi_nomem := false;  |} in
     let svi2 := lsvupdate_info lsv svi1 in
     smupdate_inputs sm svi2.(svi_inputs)
  end.

Lemma svupdate_info_correct sv:
  forall svi, svinfo_correct (svupdate_info sv svi) 
                (fun r => svfree sv r /\ ~Regset.In r (svi_inputs svi)) 
                (svfreem sv /\ svi_nomem svi = true).
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => forall svi, svinfo_correct (lsvupdate_info lsv svi) 
                                  (fun r => lsvfree lsv r /\ ~Regset.In r (svi_inputs svi))
                                  (lsvfreem lsv /\ svi_nomem svi = true))
    (P1 := fun sm => forall i r, ~Regset.In r (smupdate_inputs sm i) -> (smfree sm r /\ ~Regset.In r i)); 
    unfold svinfo_correct in *; simpl in *; try tauto.
  + intros svi; constructor; simpl in *; intuition subst.
    - exploit Regset.add_1; eauto.
    - exploit Regset.add_2; eauto.
  + intros svi; constructor; simpl in *.
    - exploit IHsv; eauto.
      intros (X & _) r H; exploit X; eauto.
    - exploit IHsv; eauto.
      intros (_ & X) H.  exploit X; eauto.
      simpl in *; autorewrite with bools in *; intuition.
Admitted.

(* A REVOIR
Program Definition xsi_build si := {| the_si := si; svinfos := PTree.map1 (fun sv => svupdate_info sv sv_empty) si |}.
Obligation 1.
  rewrite PTree.gmap1. unfold si_apply in *.
  try_simplify_someHyps.
  intros; eexists; split; eauto.
  exploit svupdate_info_correct. unfold svinfo_correct; intuition eauto.
  - exploit H1; intuition eauto.
  - exploit H3; intuition eauto.
Qed.
*)