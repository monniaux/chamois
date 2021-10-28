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


  Example explaining while syntactic rejection of 
  dead symbolic expressions is necessary:

                    { } 
     y := load[0];  versus  y := load[x];
                   { y := y }

     SJ res: { y := load[0] }
     IT res: { y := load[dead] }  REJECTED  (this is needed !)

    The issue in this example: 
      the symbolic value of [y] differs in the syntax
      but they are equivalent in the semantics (evaluation to None). 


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
Require Import RTL BTL OptionMonad.
Require Export Impure.ImpHCons.
Import HConsing.

(** * Syntax and semantics of symbolic values *)

(** symbolic value *)
Inductive sval :=
  | Sdead (** NB: Sdead has no hid, because it is only used in the abstract model 
                  -- as a kind of lazy livenesschecking error -- 
                  not in the hash-consing implementation *)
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

Definition fSinput (r: reg) := Sinput r unknown_hid.
Definition fSop (op:operation) (lsv: list_sval) := Sop op lsv unknown_hid.
Definition fSload (sm: smem) (trap: trapping_mode) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval)
 := Sload sm trap chunk addr lsv unknown_hid.

Definition fSnil := Snil unknown_hid.
Definition fScons (sv: sval) (lsv: list_sval) := Scons sv lsv unknown_hid.

Definition fSinit := Sinit unknown_hid.
Definition fSstore (sm: smem) (chunk:memory_chunk) (addr:addressing) (lsv:list_sval) (srce: sval) 
  := Sstore sm chunk addr lsv srce unknown_hid.

Local Open Scope option_monad_scope.

(** Semantics *)
Fixpoint eval_sval ctx (sv: sval): option val :=
  match sv with
  | Sdead => None
  | Sinput r _ => Some ((crs0 ctx)#r)
  | Sop op l _ =>
     SOME args <- eval_list_sval ctx l IN
     eval_operation (cge ctx) (csp ctx) op args (cm0 ctx)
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


(** * Theory of "alive" symbolic values, e.g. not containing "Sdead" syntactically *)

Fixpoint svalive (sv: sval): Prop :=
  match sv with
  | Sdead => False
  | Sinput _ _ => True
  | Sop _ l _ =>
     lsvalive l
  | Sload sm _ _ _ lsv _ =>
     smalive sm /\ lsvalive lsv
  end
with lsvalive (lsv: list_sval): Prop :=
  match lsv with
  | Snil _ => True
  | Scons sv lsv' _ =>
    svalive sv /\ lsvalive lsv'
  end
with smalive (sm: smem): Prop :=
  match sm with
  | Sinit _ => True
  | Sstore sm _ _ lsv srce _ =>
     smalive sm /\ lsvalive lsv /\ svalive srce
  end.

Scheme sval_mutT := Induction for sval Sort Type
with list_sval_mutT := Induction for list_sval Sort Type
with smem_mutT := Induction for smem Sort Type.

(* svalive is decidable, but its (linear) cost is prohibitive, for use in the implementation *)
Lemma svalive_dec sv: { svalive sv } + { ~svalive sv }.
Proof.
  induction sv using sval_mutT with (P0 := fun lsv =>  { lsvalive lsv } + { ~lsvalive lsv })
  (P1 := fun sm => { smalive sm } + { ~smalive sm } ); simpl in *; intuition auto.
Qed.

Lemma lsvalive_dec lsv: { lsvalive lsv } + { ~lsvalive lsv }.
Proof.
  induction lsv; simpl; intuition auto.
  destruct (svalive_dec sv); intuition auto.
Qed.

Lemma smalive_dec sm: { smalive sm } + { ~smalive sm }.
Proof.
  induction sm; simpl; intuition auto.
  destruct (svalive_dec srce); intuition auto.
  destruct (lsvalive_dec lsv); intuition auto.
Qed.

Lemma neg_svalive_eval_None sv ctx:
  ~(svalive sv) -> eval_sval ctx sv = None.
Proof.
  induction sv using sval_mut with (P0 := fun lsv => ~lsvalive lsv -> eval_list_sval ctx lsv = None)
  (P1 := fun sm => ~smalive sm -> eval_smem ctx sm = None); simpl in *; 
   intuition auto.
  + autodestruct; congruence.
  + destruct (smalive_dec sm); intuition auto.
    - rewrite H0; simpl; auto.
    - rewrite H; simpl; repeat autodestruct.
  + destruct (svalive_dec sv); intuition auto.
    - rewrite H0; simpl; repeat autodestruct.
    - rewrite H; simpl; repeat autodestruct; auto.
  + destruct (smalive_dec sm); intuition auto.
    - destruct (lsvalive_dec lsv); intuition auto.
      * rewrite H0; simpl; repeat autodestruct.
      * rewrite H; simpl; repeat autodestruct; auto.
    - rewrite H; simpl; repeat autodestruct; auto.
Qed.

Lemma neg_lsvalive_eval_None lsv ctx:
  ~(lsvalive lsv) -> eval_list_sval ctx lsv = None.
Proof.
  induction lsv; simpl; intuition auto.
  + destruct (svalive_dec sv); intuition auto.
    - rewrite H0; simpl; repeat autodestruct.
    - rewrite neg_svalive_eval_None; simpl; eauto.
Qed.

Lemma neg_smalive_eval_None sm ctx:
  ~(smalive sm) -> eval_smem ctx sm = None.
Proof.
  induction sm; simpl; intuition auto.
  + destruct (smalive_dec sm); intuition auto.
    - destruct (lsvalive_dec lsv); intuition auto.
      * rewrite neg_svalive_eval_None; simpl; repeat autodestruct; auto.
      * rewrite neg_lsvalive_eval_None; simpl; repeat autodestruct; auto.
    - rewrite H; simpl; repeat autodestruct; auto.
Qed.

(* a simple semantics way to ensure alive *)
Lemma svalive_from_eval sv ctx v:
  eval_sval ctx sv = Some v -> svalive sv.
Proof.
  destruct (svalive_dec sv); eauto.
  rewrite neg_svalive_eval_None; congruence.
Qed.

Lemma lsvalive_from_eval lsv ctx l:
  eval_list_sval ctx lsv = Some l -> lsvalive lsv.
Proof.
  destruct (lsvalive_dec lsv); eauto.
  rewrite neg_lsvalive_eval_None; congruence.
Qed.

Lemma smalive_from_eval sm ctx m:
  eval_smem ctx sm = Some m -> smalive sm.
Proof.
  destruct (smalive_dec sm); eauto.
  rewrite neg_smalive_eval_None; congruence.
Qed.

(** Operations on GIs *)

Definition gi_empty: glueinv := (@PTree.empty _).

Definition gm_apply (gm: gluemap) (pc: node) :=
  match gm!pc with
  | Some gi => gi
  | _ => gi_empty  (* by default: the gi is empty *)
  end.
Coercion gm_apply: gluemap >-> Funclass.

Definition gi_apply (gi: glueinv) (r: reg) :=
  match gi!r with
  | Some sv => sv
  | _ => Sdead
  end.
(*
Coercion gi_apply: glueinv >-> Funclass.
*)

Definition gi_remove (r: reg) (gi: glueinv): glueinv :=
  PTree.remove r gi.

(* not useful ?
Lemma gi_gro gi r1 r2:
  r1 <> r2 -> ((gi_remove r1 gi) r2) = (gi r2).
Proof.
  unfold gi_apply, gi_remove.
  intros; rewrite PTree.gro; auto.
Qed.
*)

(** The semantics of GIs.

Remark: having x not defined is not the same than x:= Sdead in GI.

  x := Sdead constraints to the concrete value of x to be exactly Vundef
  whereas x not defined in GI allows the concrete value to be anything.

*)
Definition match_gi ctx (gi: glueinv) (rs: regset): Prop :=
  forall r sv, gi!r=Some sv -> eval_sval ctx sv = Some (rs#r).


(* gluing invariant at the function entry-point:
   should only contain liveness information.
*)
Definition only_live_input (r: reg) (osv: option sval): Prop :=
  forall sv, osv = Some sv-> sv = fSinput r.

Definition only_liveness (gi: glueinv): Prop :=
  forall r, only_live_input r (gi!r).

Lemma only_liveness_match_gi ctx gi 
  (ONLY: only_liveness gi):
  match_gi ctx gi (crs0 ctx).
Proof.
  intros r sv EQ.
  rewrite (ONLY r sv); simpl; eauto.
Qed.


Fixpoint svfree (sv: sval) (r:reg): Prop :=
  match sv with
  | Sdead => True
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

Definition gifree (gi: glueinv) (res: reg): Prop :=
  forall r sv, (gi!r) = Some sv -> svfree sv res.

Lemma matchgi_update_r ge sp rs1 rs2 m res (gi: glueinv)
   (FREE: gifree (gi_remove res gi) res)
   (ONLYLIVEr: only_live_input res (gi!res))
   (MATCH: match_gi (Bcctx ge sp rs1 m) (gi_remove res gi) rs2)
   :
    forall v, match_gi (Bcctx ge sp (rs1#res <- v) m) gi (rs2#res <- v).
Proof.
  unfold match_gi, gifree, gi_remove in *.
  intros v r.
  destruct (Pos.eq_dec res r) as [EQ|DIFF].
  + subst.
    rewrite PMap.gss.
    intros sv EQ; rewrite ONLYLIVEr; simpl; auto.
    rewrite PMap.gss; eauto.
  + rewrite PMap.gso; eauto.
    intros sv EQ; erewrite <- PTree.gro in EQ; eauto.
    erewrite <- MATCH; eauto.
    intros; erewrite svfree_preserv; eauto.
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
  forall r sv, gi!r=Some sv -> svfreem sv.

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
  res_only_live: only_live_input res (gi!res)
}.

Lemma clobbered_compat_gifreem gi res: clobbered_compat gi res -> gifreem gi.
Proof.
  intros [_ FREEm ONLY].
  unfold gifreem, gi_remove in *.
  intros r; destruct (Pos.eq_dec r res) as [EQ|DIFF].
  + subst. intros sv EQ.
    rewrite (ONLY sv); simpl; auto.
  + erewrite <- PTree.gro; eauto.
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

(** * A theory of build_frame and eqlive_reg *) 

Definition build_frame (gi: glueinv) (r: reg): Prop := if gi!r then True else False.

Lemma match_gi_eqlive ctx gi rs1 rs2:
  match_gi ctx gi rs1 ->
  eqlive_reg (build_frame gi) rs1 rs2 ->
  match_gi ctx gi rs2.
Proof.
  unfold match_gi, eqlive_reg, build_frame.
  intros MATCH EQLIVE r sv EQ.
  erewrite <- EQLIVE, <- MATCH; eauto.
  try_simplify_someHyps.
Qed.

Lemma eval_sval_ext ctx rs sv:
  eqlive_reg (fun _ => True) (crs0 ctx) rs ->
  eval_sval ctx sv = eval_sval (Bcctx (cge ctx) (csp ctx) rs (cm0 ctx)) sv.
Proof.
  unfold eqlive_reg; simpl; intros EXT.
  induction sv using sval_mut with (P0 := fun lsv => eval_list_sval ctx lsv = eval_list_sval (Bcctx (cge ctx) (csp ctx) rs (cm0 ctx)) lsv)
  (P1 := fun sm => eval_smem ctx sm = eval_smem (Bcctx (cge ctx) (csp ctx) rs (cm0 ctx)) sm); simpl in *; repeat autodestruct; try congruence.
  rewrite EXT; auto.
Qed.

Lemma eq_ext_match_gi ctx gi rs1 rs2:
  eqlive_reg (fun _ => True) (crs0 ctx) rs1 ->
  match_gi (Bcctx (cge ctx) (csp ctx) rs1 (cm0 ctx)) gi rs2 ->
  match_gi ctx gi rs2.
Proof.
  intros EXT MATCH r sv EQ.
  erewrite <- MATCH, eval_sval_ext; eauto.
Qed.

(* substitutions in invariants *)

Fixpoint sv_subst (subst: reg -> sval) (sv: sval): sval :=
  match sv with
  | Sdead => Sdead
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

(* not useful ?
Definition gi_subst (subst: reg -> sval) (gi: glueinv): glueinv 
  := PTree.map1 (sv_subst subst) gi.
*)
