Require Import Coqlib AST Maps.
Require Import Op Registers.
Require Import RTL BTL Errors.
Require Import BTL_SEsimuref BTL_SEtheory OptionMonad.
Require Import BTL_SEsimplify.

Require Import Impure.ImpHCons.
Import Notations.
Import HConsing.

Import ListNotations.
Local Open Scope list_scope.
Local Open Scope lazy_bool_scope.
Local Open Scope option_monad_scope.
Local Open Scope impure.
Local Open Scope hse.

Local Hint Resolve substitution_rule_si_empty: core.

(** Debug printer *)
Definition XDEBUG {A} (x:A) (k: A -> ?? pstring): ?? unit := RET tt. (* TO REMOVE DEBUG INFO *)
(*Definition XDEBUG {A} (x:A) (k: A -> ?? pstring): ?? unit := DO s <~ k x;; println ("DEBUG simu_check:" +; s). (* TO INSERT DEBUG INFO *)*)

Definition DEBUG (s: pstring): ?? unit := XDEBUG tt (fun _ => RET s).

(** * Implementation of Data-structure use in Hash-consing *)

Definition sval_get_hid (sv: sval): hashcode :=
  match sv with
  | Sinput _ hid => hid
  | Sop _ _ hid => hid
  | Sload _ _ _ _ _ hid => hid
  end.

Definition list_sval_get_hid (lsv: list_sval): hashcode :=
  match lsv with
  | Snil hid => hid
  | Scons _ _ hid => hid
  end.

Definition smem_get_hid (sm: smem): hashcode :=
  match sm with
  | Sinit hid => hid
  | Sstore _ _ _ _ _ hid => hid
  end.

Definition sval_set_hid (sv: sval) (hid: hashcode): sval :=
  match sv with
  | Sinput r _ => Sinput r hid
  | Sop o lsv _ => Sop o lsv hid
  | Sload sm trap chunk addr lsv _ => Sload sm trap chunk addr lsv hid
  end.

Definition list_sval_set_hid (lsv: list_sval) (hid: hashcode): list_sval :=
  match lsv with
  | Snil _ => Snil hid
  | Scons sv lsv _ => Scons sv lsv hid
  end.

Definition smem_set_hid (sm: smem) (hid: hashcode): smem :=
  match sm with
  | Sinit _ => Sinit hid
  | Sstore sm chunk addr lsv srce _ => Sstore sm chunk addr lsv srce hid
  end.

Lemma sval_set_hid_correct ctx x y:
  sval_set_hid x unknown_hid = sval_set_hid y unknown_hid ->
  sval_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Local Hint Resolve sval_set_hid_correct: core.

Lemma list_sval_set_hid_correct ctx x y:
  list_sval_set_hid x unknown_hid = list_sval_set_hid y unknown_hid ->
  list_sval_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Local Hint Resolve list_sval_set_hid_correct: core.

Lemma smem_set_hid_correct ctx x y:
  smem_set_hid x unknown_hid = smem_set_hid y unknown_hid ->
  smem_equiv ctx x y.
Proof.
  destruct x, y; intro H; inversion H; subst; simpl; auto.
Qed.
Local Hint Resolve smem_set_hid_correct: core.

(** Now, we build the hash-Cons value from a "hash_eq".

  Informal specification: 
    [hash_eq] must be consistent with the "hashed" constructors defined above.

  We expect that hashinfo values in the code of these "hashed" constructors verify:
    (hash_eq (hdata x) (hdata y) ~> true) <-> (hcodes x)=(hcodes y)
*)

Definition sval_hash_eq (sv1 sv2: sval): ?? bool :=
  match sv1, sv2 with
  | Sinput r1 _, Sinput r2 _ => struct_eq r1 r2 (* NB: really need a struct_eq here ? *)
  | Sop op1 lsv1 _, Sop op2 lsv2 _  =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     if b1
     then struct_eq op1 op2 (* NB: really need a struct_eq here ? *)
     else RET false
  | Sload sm1 trap1 chk1 addr1 lsv1 _, Sload sm2 trap2 chk2 addr2 lsv2 _ =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     DO b2 <~ phys_eq sm1 sm2;;
     DO b3 <~ struct_eq trap1 trap2;;
     DO b4 <~ struct_eq chk1 chk2;;
     if b1 && b2 && b3 && b4
     then struct_eq addr1 addr2
     else RET false
  | _,_ => RET false
  end.

(* TODO move? *)
Lemma and_true_split a b: a && b = true <-> a = true /\ b = true.
Proof.
  destruct a; simpl; intuition.
Qed.

Lemma sval_hash_eq_correct x y:
  WHEN sval_hash_eq x y ~> b THEN 
  b = true -> sval_set_hid x unknown_hid = sval_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; try ( rewrite !and_true_split in * ); intuition; subst; try congruence.
Qed.
Global Opaque sval_hash_eq.
Local Hint Resolve sval_hash_eq_correct: wlp.

Definition list_sval_hash_eq (lsv1 lsv2: list_sval): ?? bool :=
  match lsv1, lsv2 with
  | Snil _, Snil _ => RET true
  | Scons sv1 lsv1' _, Scons sv2 lsv2' _  =>
     DO b <~ phys_eq lsv1' lsv2';;
     if b 
     then phys_eq sv1 sv2
     else RET false
  | _,_ => RET false
  end.

Lemma list_sval_hash_eq_correct x y:
  WHEN list_sval_hash_eq x y ~> b THEN 
  b = true -> list_sval_set_hid x unknown_hid = list_sval_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; try ( rewrite !and_true_split in * ); intuition; subst; try congruence.
Qed.
Global Opaque list_sval_hash_eq.
Local Hint Resolve list_sval_hash_eq_correct: wlp.

Definition smem_hash_eq (sm1 sm2: smem): ?? bool :=
  match sm1, sm2 with
  | Sinit _, Sinit _ => RET true
  | Sstore sm1 chk1 addr1 lsv1 sv1 _, Sstore sm2 chk2 addr2 lsv2 sv2 _ =>
     DO b1 <~ phys_eq lsv1 lsv2;;
     DO b2 <~ phys_eq sm1 sm2;;
     DO b3 <~ phys_eq sv1 sv2;;
     DO b4 <~ struct_eq chk1 chk2;;
     if b1 && b2 && b3 && b4
     then struct_eq addr1 addr2
     else RET false
  | _,_ => RET false
  end.

Lemma smem_hash_eq_correct x y:
  WHEN smem_hash_eq x y ~> b THEN 
  b = true -> smem_set_hid x unknown_hid = smem_set_hid y unknown_hid.
Proof.
  destruct x, y; wlp_simplify; try ( rewrite !and_true_split in * ); intuition; subst; try congruence.
Qed.
Global Opaque smem_hash_eq.
Local Hint Resolve smem_hash_eq_correct: wlp.

Definition hSVAL: hashP sval := {| hash_eq := sval_hash_eq; get_hid:=sval_get_hid; set_hid:=sval_set_hid |}. 
Definition hLSVAL: hashP list_sval := {| hash_eq := list_sval_hash_eq; get_hid:= list_sval_get_hid; set_hid:= list_sval_set_hid |}.
Definition hSMEM: hashP smem := {| hash_eq := smem_hash_eq; get_hid:= smem_get_hid; set_hid:= smem_set_hid |}.

Program Definition mk_hash_params: Dict.hash_params sval :=
 {|
    Dict.test_eq := phys_eq;
    Dict.hashing := fun (sv: sval) => RET (sval_get_hid sv);
    Dict.log := fun sv =>
         DO sv_name <~ string_of_hashcode (sval_get_hid sv);;
         println ("unexpected undef behavior of hashcode:" +; (CamlStr sv_name)) |}.
Next Obligation.
  wlp_simplify.
Qed.

(** * Implementation of symbolic execution *)
Section CanonBuilding.

Variable hC_sval: hashinfo sval -> ?? sval.

Hypothesis hC_sval_correct: forall s,
  WHEN hC_sval s ~> s' THEN forall ctx,
  sval_equiv ctx (hdata s) s'.

Variable hC_list_sval: hashinfo list_sval -> ?? list_sval.
Hypothesis hC_list_sval_correct: forall lh,
  WHEN hC_list_sval lh ~> lh' THEN forall ctx,
  list_sval_equiv ctx (hdata lh) lh'.

Variable hC_smem: hashinfo smem -> ?? smem.
Hypothesis hC_smem_correct: forall hm,
  WHEN hC_smem hm ~> hm' THEN forall ctx,
  smem_equiv ctx (hdata hm) hm'.

(** First, we wrap constructors for hashed values! *)

Definition reg_hcode := 1.
Definition op_hcode := 2.
Definition load_hcode := 3.
Definition undef_code := 4.

(** ** Hashing functions *)

Definition hSinput_hcodes (r: reg) :=
   DO hc <~ hash reg_hcode;;
   DO sv <~ hash r;;
   RET [hc;sv].
Extraction Inline hSinput_hcodes.

Definition hSinput (r:reg): ?? sval :=
   DO sv <~ hSinput_hcodes r;;
   hC_sval {| hdata:=Sinput r unknown_hid; hcodes :=sv; |}.

Lemma hSinput_correct r:
  WHEN hSinput r ~> sv THEN forall ctx,
  sval_equiv ctx sv (Sinput r unknown_hid).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSinput.
Local Hint Resolve hSinput_correct: wlp.

Definition hSop_hcodes (op:operation) (lsv: list_sval) :=
   DO hc <~ hash op_hcode;;
   DO sv <~ hash op;;
   RET [hc;sv;list_sval_get_hid lsv].
Extraction Inline hSop_hcodes.

Definition hSop (op:operation) (lsv: list_sval): ?? sval :=
   DO sv <~ hSop_hcodes op lsv;;
   hC_sval {| hdata:=Sop op lsv unknown_hid; hcodes :=sv |}.

Lemma hSop_fSop_correct op lsv:
  WHEN hSop op lsv ~> sv THEN forall ctx,
  sval_equiv ctx sv (fSop op lsv).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSop.
Local Hint Resolve hSop_fSop_correct: wlp_raw.

Lemma hSop_correct op lsv1:
  WHEN hSop op lsv1 ~> sv THEN forall ctx lsv2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2),
  sval_equiv ctx sv (Sop op lsv2 unknown_hid).
Proof.
  wlp_xsimplify ltac:(intuition eauto with wlp wlp_raw).
  rewrite <- ELSVEQ. erewrite H; eauto.
Qed.
Local Hint Resolve hSop_correct: wlp.

Definition hSload_hcodes (sm: smem) (trap: trapping_mode) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval):=
   DO hc <~ hash load_hcode;;
   DO sv1 <~ hash trap;;
   DO sv2 <~ hash chunk;;
   DO sv3 <~ hash addr;;
   RET [hc; smem_get_hid sm; sv1; sv2; sv3; list_sval_get_hid lsv].
Extraction Inline hSload_hcodes.

Definition hSload (sm: smem) (trap: trapping_mode) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval): ?? sval :=
   DO sv <~ hSload_hcodes sm trap chunk addr lsv;;
   hC_sval {| hdata := Sload sm trap chunk addr lsv unknown_hid; hcodes := sv |}.

Lemma hSload_correct sm1 trap chunk addr lsv1:
  WHEN hSload sm1 trap chunk addr lsv1 ~> sv THEN forall ctx lsv2 sm2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2)
  (EMEQ: smem_equiv ctx sm1 sm2),
  sval_equiv ctx sv (Sload sm2 trap chunk addr lsv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ELSVEQ, <- EMEQ.
  auto.
Qed.
Global Opaque hSload.
Local Hint Resolve hSload_correct: wlp.

Definition hSnil (_: unit): ?? list_sval :=
   hC_list_sval {| hdata := Snil unknown_hid; hcodes := nil |}.

Lemma hSnil_correct:
  WHEN hSnil() ~> sv THEN forall ctx,
  list_sval_equiv ctx sv (Snil unknown_hid).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSnil.
Local Hint Resolve hSnil_correct: wlp.

Definition hScons (sv: sval) (lsv: list_sval): ?? list_sval :=
   hC_list_sval
   {| hdata := Scons sv lsv unknown_hid; hcodes := [sval_get_hid sv; list_sval_get_hid lsv] |}.

Lemma hScons_correct sv1 lsv1:
  WHEN hScons sv1 lsv1 ~> lsv1' THEN forall ctx sv2 lsv2
  (ESVEQ: sval_equiv ctx sv1 sv2)
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2),
  list_sval_equiv ctx lsv1' (Scons sv2 lsv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ESVEQ, <- ELSVEQ.
  auto.
Qed.
Global Opaque hScons.
Local Hint Resolve hScons_correct: wlp.

Definition hSinit (_: unit): ?? smem :=
   hC_smem {| hdata := Sinit unknown_hid; hcodes := nil |}.

Lemma hSinit_correct:
  WHEN hSinit() ~> hm THEN forall ctx,
  smem_equiv ctx hm (Sinit unknown_hid).
Proof.
  wlp_simplify.
Qed.
Global Opaque hSinit.
Local Hint Resolve hSinit_correct: wlp.

Definition hSstore_hcodes (sm: smem) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval) (srce: sval):=
   DO sv1 <~ hash chunk;;
   DO sv2 <~ hash addr;;
   RET [smem_get_hid sm; sv1; sv2; list_sval_get_hid lsv; sval_get_hid srce].
Extraction Inline hSstore_hcodes.

Definition hSstore (sm: smem) (chunk: memory_chunk)
  (addr: addressing) (lsv: list_sval) (srce: sval): ?? smem :=
   DO sv <~ hSstore_hcodes sm chunk addr lsv srce;;
   hC_smem {| hdata := Sstore sm chunk addr lsv srce unknown_hid; hcodes := sv |}.

Lemma hSstore_correct sm1 chunk addr lsv1 sv1:
  WHEN hSstore sm1 chunk addr lsv1 sv1 ~> sm1' THEN forall ctx lsv2 sm2 sv2
  (ELSVEQ: list_sval_equiv ctx lsv1 lsv2)
  (EMEQ: smem_equiv ctx sm1 sm2)
  (ESVEQ: sval_equiv ctx sv1 sv2),
  smem_equiv ctx sm1' (Sstore sm2 chunk addr lsv2 sv2 unknown_hid).
Proof.
  wlp_simplify.
  rewrite <- ELSVEQ, <- EMEQ, <- ESVEQ.
  auto.
Qed.
Global Opaque hSstore.
Local Hint Resolve hSstore_correct: wlp.

(* Convert a "fake" hash-consed term into a "real" hash-consed term *)

(* TODO we should not use this while our SE does not support expansions
Fixpoint fsval_proj sv: ?? sval :=
  match sv with
  | Sinput r hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then hSinput r (* was not yet really hash-consed *)
      else RET sv (* already hash-consed *)
  | Sop op hl hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then (* was not yet really hash-consed *) 
        DO hl' <~ fsval_list_proj hl;;
        hSop op hl'
      else RET sv (* already hash-consed *)
  | Sload hm t chk addr hl _ => RET sv (* FIXME TODO gourdinl ? *)
  end
with fsval_list_proj sl: ?? list_sval :=
  match sl with
  | Snil hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then hSnil() (* was not yet really hash-consed *)
      else RET sl (* already hash-consed *)
  | Scons sv hl hc => 
      DO b <~ phys_eq hc unknown_hid;;
      if b then (* was not yet really hash-consed *)
        DO sv' <~ fsval_proj sv;;
        DO hl' <~ fsval_list_proj hl;;
        hScons sv' hl' 
      else RET sl (* already hash-consed *)
  end.

Lemma fsval_proj_correct sv:
  WHEN fsval_proj sv ~> sv' THEN forall ctx,
  sval_equiv ctx sv sv'.
Proof.
 induction sv using sval_mut 
 with (P0 := fun lsv => 
       WHEN fsval_list_proj lsv ~> lsv' THEN forall ctx,
         eval_list_sval ctx lsv = eval_list_sval ctx lsv')
       (P1 := fun sm => True); try (wlp_simplify; tauto).
 - wlp_xsimplify ltac:(intuition eauto with wlp_raw wlp).
   rewrite H, H0; auto.
 - wlp_simplify; erewrite H0, H1; eauto.
Qed.
Global Opaque fsval_proj.
Local Hint Resolve fsval_proj_correct: wlp.

Lemma fsval_list_proj_correct lsv:
  WHEN fsval_list_proj lsv ~> lsv' THEN forall ctx,
  list_sval_equiv ctx lsv lsv'.
Proof.
  induction lsv; wlp_simplify.
  erewrite H0, H1; eauto.
Qed.
Global Opaque fsval_list_proj.
Local Hint Resolve fsval_list_proj_correct: wlp.
 *)

(** ** Access of registers *)

(** TODO to remove: this is a defensive check to assert
*   that every value is already hash-consed. *)
Definition is_hash_consed sv: ?? bool :=
  match sv with
  | Sinput _ hc
  | Sop _ _ hc
  | Sload _ _ _ _ _ hc =>
      DO b <~ phys_eq hc unknown_hid;;
      RET (negb b)
  end.

Definition hrs_sreg_get (hrs: ristate) r: ?? sval :=
   match hrs.(ris_sreg)!r with
   | None => if ris_input_init hrs then hSinput r
             else FAILWITH "hrs_sreg_get: dead variable"
   | Some sv =>
       DO is_hc <~ is_hash_consed sv;; RET sv
   end.

(* TODO remove?
Lemma hrs_sreg_get_empty (hrs: ristate) sim r
  (HRS: hrs = {| ris_smem:=fSinit; ris_input_init:=true; si_mode:=sim; ok_rsval:=[]; ris_sreg:=PTree.empty _ |})
  :WHEN hrs_sreg_get hrs r ~> hsv THEN forall ctx,
  osval_equiv ctx (Some hsv) (Some (fSinput r)).
Proof.
  wlp_simplify. rewrite PTree.gEmpty in H; congruence.
Qed.
 *)

Lemma hrs_sreg_get_nofail hrs r:
  WHEN hrs_sreg_get hrs r ~> hsv THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  sis r = None -> False.
Proof.
  wlp_simplify; inv RR;
  rewrite <- ALIVE_EQ in *; auto;
  unfold ris_sreg_get in *.
  - rewrite H in H0; congruence.
  - rewrite H, H0 in H2; congruence.
Qed.

Lemma hrs_sreg_get_correct hrs r:
  WHEN hrs_sreg_get hrs r ~> hsv THEN forall ctx (sreg: reg -> option sval)
  (ESVEQ: forall r, osval_equiv ctx (hrs r) (sreg r)),
  osval_equiv ctx (Some hsv) (sreg r).
Proof.
  unfold ris_sreg_get; wlp_simplify; specialize ESVEQ with r;
  rewrite H in ESVEQ; try_simplify_someHyps;
  rewrite H0 in ESVEQ; rewrite <- ESVEQ; simpl; auto.
Qed.
Local Hint Resolve hrs_sreg_get_correct: wlp.
Global Opaque hrs_sreg_get.

(** ** Hash-consed operations on [list_sval] *)

Fixpoint hlist_sreg_get (hrs: ristate) (l: list reg): ?? list_sval :=
  match l with
  | nil => hSnil()
  | r::l =>
    DO v <~ hrs_sreg_get hrs r;;
    DO lsv <~ hlist_sreg_get hrs l;;
    hScons v lsv
  end.

Lemma hlist_sreg_get_nofail hrs l:
  WHEN hlist_sreg_get hrs l ~> lsv THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (LMAP: lmap_sv sis l = None), False.
Proof.
  induction l; wlp_simplify.
  - inv LMAP.
  - generalize LMAP; clear LMAP.
    repeat autodestruct; intros; eauto.
    exploit hrs_sreg_get_nofail; eauto.
Qed.

Lemma hlist_sreg_get_correct hrs l:
  WHEN hlist_sreg_get hrs l ~> lsv THEN forall ctx (sreg: reg -> option sval) lsv'
  (ESVEQ: forall r, osval_equiv ctx (hrs r) (sreg r))
  (LMAP: lmap_sv sreg l = Some lsv'),
  list_sval_equiv ctx lsv lsv'.
Proof.
  induction l; wlp_simplify.
  - inv LMAP; auto.
  - generalize LMAP; clear LMAP.
    repeat autodestruct; intros. inv LMAP; simpl.
    erewrite H1; eauto. erewrite H, EQ0; eauto.
Qed.
Global Opaque hlist_sreg_get. 
Local Hint Resolve hlist_sreg_get_correct: wlp.

(* Useful Ltac when an impure lemma conclude to a contradiction. *)
Ltac wlp_exploit hint := try intros; exploit hint; eauto; try contradiction.

(** ** Hash-consed operations on [ireg] *)

Definition hrs_ir_get hrs hrs_old ir: ?? sval :=
  if force_input ir then hrs_sreg_get hrs_old (regof ir) else
  hrs_sreg_get hrs (regof ir).

Lemma hrs_ir_get_subst ctx hrs hrs_old sis (si: fpasv) ir:
  WHEN hrs_ir_get hrs hrs_old ir ~> s THEN forall
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  sval_equiv ctx s (sv_subst (sis_smem sis) sis (ir_subst (ext si) ir)).
Proof.
  wlp_simplify; inversion RR_OLD; unfold ir_subst; rewrite H.
  - erewrite H0; eauto. rewrite REG_EQ; auto; simpl.
    autodestruct; try (rewrite <- ALIVE_EQ; auto; fail).
    wlp_exploit hrs_sreg_get_nofail.
  - erewrite H0; eauto.
Qed.

(* TODO remove?
Lemma hrs_ir_get_nofail hrs hrs_old ir:
  WHEN hrs_ir_get hrs hrs_old ir ~> hsv THEN forall ctx sis
  (FINPUT: force_input ir = false)
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  sis ir = None -> False.
Proof.
  wlp_simplify; try congruence.
  exploit hrs_sreg_get_nofail; eauto.
Qed.

Lemma hrs_ir_get_input_correct hrs hrs_old ir:
  WHEN hrs_ir_get hrs hrs_old ir ~> hsv THEN forall ctx (sreg: reg -> option sval)
  (FINPUT: force_input ir = true)
  (EOSVEQ: forall r, osval_equiv ctx (hrs_old r) (sreg r)),
  osval_equiv ctx (Some hsv) (sreg ir).
Proof.
  unfold ris_sreg_get; wlp_simplify; congruence.
Qed.

Lemma hrs_ir_get_last_correct hrs hrs_old ir:
  WHEN hrs_ir_get hrs hrs_old ir ~> hsv THEN forall ctx (sreg: reg -> option sval)
  (FINPUT: force_input ir = false)
  (EOSVEQ: forall r, osval_equiv ctx (hrs r) (sreg r)),
  osval_equiv ctx (Some hsv) (sreg ir).
Proof.
  unfold ris_sreg_get; wlp_simplify; congruence.
Qed.

Lemma hrs_ir_get_subst ctx (hrs hrs_old: ristate) sis (si: fpasv) ir
  (ROK: ris_ok ctx hrs_old)
  (RR: ris_refines ctx hrs_old sis)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  :WHEN hrs_ir_get hrs hrs_old ir ~> s THEN
  sval_equiv ctx s (sv_subst (sis_smem sis) sis (ir_subst (ext si) ir)).
Proof.
  inversion RR; unfold ir_subst; wlp_simplify;
  rewrite H; simpl.
  - erewrite H0; eauto; unfold eval_osv; autodestruct.
    wlp_exploit hrs_sreg_get_nofail.
  - rewrite <- REG_SUBST; eauto.
Qed.
 *)

Fixpoint hrs_lir_get hrs hrs_old (lir: list ireg): ?? list_sval :=
  match lir with
  | nil => hSnil()
  | ir::lir =>
      DO lsv <~ hrs_lir_get hrs hrs_old lir;;
      DO sv <~ hrs_ir_get hrs hrs_old ir;;
      hScons sv lsv
  end.

Lemma hrs_lir_get_lmap_nofail hrs hrs_old lir
  :WHEN hrs_lir_get hrs hrs_old lir ~> lsv THEN forall ctx sis si
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (LMAP: lmap_sv (ir_subst_si sis si) lir  = None), False.
Proof.
  induction lir; wlp_simplify; try (inv LMAP; fail);
  revert LMAP; unfold ir_subst_si;
  repeat autodestruct; intros; eauto.
  exploit hrs_sreg_get_nofail; eauto.
Qed.

Lemma hrs_lir_get_eval_nofail lir: forall hrs hrs_old,
  WHEN hrs_lir_get hrs hrs_old lir ~> lsv THEN forall ctx lsv' sis si
  (SOK: sis_ok ctx sis)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (LMAP: lmap_sv (ir_subst_si sis si) lir  = Some lsv')
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (OK_SUBST : forall sv : sval, In sv (fpa_ok si) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None),
  eval_list_sval ctx lsv <> None.
Proof.
  induction lir; wlp_simplify;
  [ inv LMAP; rewrite H in H0; congruence | idtac | idtac ].
  all:
    revert LMAP; unfold ir_subst_si;
    repeat autodestruct; intros; eauto;
    inv LMAP; erewrite H2 in H3; eauto; erewrite H1 in H3; eauto.
  - erewrite REG_EQ in H3; eauto. rewrite EQ0 in H3.
    eapply OK_SREG in EQ0 as NF; eauto.
    revert H3; simpl; repeat autodestruct.
    intros; exploit H; eauto.
  - erewrite REG_SUBST in H3; eauto. revert H3; autodestruct.
    + autodestruct; intros; exploit H; eauto.
    + unfold ext; destruct (si (regof a)) eqn:EQSI.
      * destruct s; simpl.
        2,3:
          apply si_wf in EQSI; [| intros ISINPUT; inv ISINPUT ];
          intros CONTRA _; apply OK_SUBST in EQSI; auto.
        autodestruct; simpl; try congruence; intros.
        eapply OK_SREG in EQ1; eauto.
      * simpl; autodestruct; simpl; try congruence; intros.
        eapply OK_SREG in EQ1; eauto.
Qed.

Lemma hrs_lir_get_input_correct ctx (hrs hrs_old: ristate) lr (sis: sistate)
  :WHEN hrs_lir_get hrs hrs_old (ir_input_of lr) ~> lsv THEN forall si lsv'
  (ESVEQ: forall r, osval_equiv ctx (hrs_old r) (sis r))
  (LMAP: lmap_sv (ir_subst_si sis si) (ir_input_of lr) = Some lsv'),
  list_sval_equiv ctx lsv lsv'.
Proof.
  induction lr; wlp_simplify; try (inv LMAP; auto; fail); try (inv H0; fail).
  generalize LMAP; clear LMAP.
  repeat autodestruct; intros; inv LMAP; simpl.
  erewrite H2; eauto. erewrite H1; eauto.
  unfold ir_subst_si in EQ0; inv EQ0.
  fold (eval_osv ctx (Some s)); rewrite <- H4; eauto.
Qed.

Lemma hrs_lir_get_correct ctx (hrs hrs_old: ristate) lir (sis: sistate)
  :WHEN hrs_lir_get hrs hrs_old lir ~> lsv THEN forall (si: fpasv) lsv'
  (ESVEQ: forall r, osval_equiv ctx (hrs_old r) (sis r))
  (LMAP: lmap_sv (ir_subst_si sis si) lir = Some lsv')
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  list_sval_equiv ctx lsv lsv'.
Proof.
  induction lir; wlp_simplify; try (inv LMAP; auto; fail);
  unfold ir_subst_si in *; revert LMAP; rewrite H0;
  repeat autodestruct; intros; inv LMAP; simpl;
  erewrite H2; eauto; erewrite H1; eauto.
  rewrite EQ0; simpl; reflexivity.
Qed.

Lemma hrs_lir_get_exists_rop ctx lir hrs hrs_old (rop: root_op) sis si:
  WHEN hrs_lir_get hrs hrs_old lir ~> hrs' THEN forall
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis),
  exists sv, rop lir sis si = Some sv.
Proof.
  wlp_simplify.
  destruct (rop lir sis si) eqn:RSV.
  - eexists; eauto.
  - revert RSV; unfold root_sapply.
    autodestruct; [ autodestruct |].
    wlp_exploit hrs_lir_get_lmap_nofail.
Qed.

Lemma hrs_lir_get_subst args (hrs hrs_old: ristate)
  :WHEN hrs_lir_get hrs hrs_old args ~> l THEN forall ctx sis (si: fpasv)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  list_sval_equiv ctx l (lsv_subst (sis_smem sis) sis (lsvof (ext si) args)).
Proof.
  induction args; wlp_simplify; unfold ir_subst; intros; rewrite H0;
  erewrite H2; eauto; erewrite H1; eauto.
  inversion RR_OLD; simpl; autodestruct; intros.
  - fold (eval_osv ctx (Some s)); rewrite <- EQ; eauto.
  - wlp_exploit hrs_sreg_get_nofail.
Qed.
Global Opaque hrs_ir_get hrs_lir_get.

(* TODO move with sv_subst *)
Lemma sv_subst_sis_empty ctx sv:
  sval_equiv ctx (sv_subst fSinit sis_empty sv) (sv).
Proof.
  induction sv using sval_mut with
    (P0 := fun lsv => list_sval_equiv ctx (lsv_subst fSinit sis_empty lsv) lsv)
    (P1 := fun sm => smem_equiv ctx (sm_subst fSinit sis_empty sm) sm);
    intros; unfold ext; try rewrite H; simpl in *; eauto.
  all: erewrite IHsv; auto; erewrite IHsv0; auto; erewrite IHsv1; auto.
Qed.
Hint Resolve sv_subst_sis_empty: special.
Hint Rewrite sv_subst_sis_empty: special.

(* TODO move code below *)
Lemma sis_ok_empty ctx:
  sis_ok ctx sis_empty.
Proof.
  unfold sis_empty; constructor; simpl; try congruence; auto.
  intros r sv HINV; inv HINV; simpl; congruence.
Qed.

Lemma ris_ok_empty ctx:
  ris_ok ctx ris_empty.
Proof.
  unfold ris_empty; constructor; simpl; congruence.
Qed.

Lemma ris_refines_empty ctx:
  ris_refines ctx ris_empty sis_empty.
Proof.
  unfold ris_empty, sis_empty; constructor; auto; simpl.
  - split; intros OK; inv OK; constructor; simpl in *; auto.
    intros r sv H; inv H; simpl; congruence.
  - intros; unfold ris_sreg_get; simpl; split; auto.
Qed.
Hint Resolve sis_ok_empty ris_ok_empty ris_refines_empty: special.

Lemma lmap_sv_empty_lsv_subst args: forall (si: fpasv),
  lmap_sv (ir_subst_si sis_empty si) args =
  Some (lsv_subst (sis_smem sis_empty) sis_empty (lsvof (ext si) args)).
Proof.
  induction args; simpl; try congruence.
  unfold ir_subst_si at 1, sis_empty at 1; simpl.
  unfold ir_subst; simpl. autodestruct; intros;
  rewrite IHargs; eauto.
Qed.
Hint Resolve lmap_sv_empty_lsv_subst: special.

Lemma lmap_sv_lsv_subst args: forall ctx l (si: fpasv) sis,
  lmap_sv (ir_subst_si sis si) args = Some l ->
  list_sval_equiv ctx (lsv_subst (sis_smem sis) sis (lsvof (ext si) args)) l.
Proof.
  induction args; simpl.
  - intros; inv H; simpl; reflexivity.
  - intros until sis.
    unfold ir_subst_si at 1; unfold ir_subst.
    autodestruct; simpl.
    + do 2 autodestruct; intros LMAP SIR FINPUT HINV; inv HINV.
      erewrite IHargs; simpl; eauto.
    + autodestruct; intros LMAP FINPUT HINV; inv HINV. erewrite IHargs; simpl; eauto.
Qed.

Lemma lsv_subst_sis_empty args: forall ctx si,
  list_sval_equiv ctx (lsv_subst (sis_smem sis_empty) sis_empty (lsvof (ext si) args))
    (lsvof (ext si) args).
Proof.
  induction args; simpl; auto; intros until si.
  rewrite IHargs. unfold ir_subst; destruct (force_input a) eqn:FINPUT.
  - simpl; reflexivity.
  - autorewrite with special using reflexivity.
Qed.
Hint Resolve lsv_subst_sis_empty: special.
Hint Rewrite lsv_subst_sis_empty: special.

(** ** Normalization and rewritings *)

Definition root_happly (rsv: root_op) (lsv: list_sval) (sm: smem): ?? sval :=
  match rsv with
  | Rop op => hSop op lsv
  | Rload trap chunk addr => hSload sm trap chunk addr lsv
  end.

Lemma root_happly_input_correct (rsv: root_op) lr hrs hrs_old:
  WHEN hrs_lir_get hrs hrs_old (ir_input_of lr) ~> lsv THEN
  WHEN root_happly rsv lsv (ris_smem hrs) ~> sv THEN forall ctx sis si sv'
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (RSV: rsv (ir_input_of lr) sis si = Some sv'),
  sval_equiv ctx sv sv'.
Proof.
  unfold root_sapply, root_happly; destruct rsv; wlp_simplify;
  generalize RSV; clear RSV; autodestruct; intros; inv RSV; inversion RR_OLD.
  all:
    simpl; erewrite H; try rewrite MEM_EQ; eauto with wlp;
    eapply hrs_lir_get_input_correct; eauto.
Qed.

Lemma root_happly_correct (rsv: root_op) lir hrs hrs_old:
  WHEN hrs_lir_get hrs hrs_old lir ~> lsv THEN
  WHEN root_happly rsv lsv (ris_smem hrs) ~> sv THEN forall ctx sis si sv'
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (RSV: rsv lir sis si = Some sv')
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  sval_equiv ctx sv sv'.
Proof.
  unfold root_sapply, root_happly; destruct rsv; wlp_simplify;
  generalize RSV; clear RSV; autodestruct; intros; inv RSV; inversion RR_OLD.
  all:
    simpl; erewrite H; try rewrite MEM_EQ; eauto with wlp;
    eapply hrs_lir_get_correct; eauto.
Qed.
Global Opaque root_happly.

Definition fst_lhsv_imp lhsv :=
  match lhsv with
  | Scons sv (Snil _) _ => RET sv
  | _ => FAILWITH "simplify: move args bug - should never occur"
  end.

Lemma fst_lhsv_imp_correct (lhsv: list_sval): forall ctx l v,
  WHEN fst_lhsv_imp lhsv ~> sv THEN forall
  (LSEVAL: eval_list_sval ctx lhsv = eval_list_sval ctx l)
  (HEVAL: eval_list_sval ctx l = Some [v]),
  eval_list_sval ctx lhsv = Some [v]
  /\ eval_sval ctx sv = Some v.
Proof.
  induction lhsv.
  - wlp_simplify; rewrite LSEVAL; auto.
  - destruct lhsv; wlp_simplify;
    revert LSEVAL; repeat autodestruct; intros.
Qed.
Global Opaque fst_lhsv_imp.

(** Simplify a symbolic value before assignment to a register *)
Definition simplify (rsv: root_op) (lir: list ireg) (lhsv: list_sval) (sm: smem): ?? sval :=
  match rsv with
  | Rop op =>
      match is_move_operation op lir with
      | Some arg => fst_lhsv_imp lhsv
      | None =>
        (*match target_op_simplify op lir hrs with*)
        (*| Some fsv => fsval_proj fsv*)
        (*| None =>*)
         hSop op lhsv
        (*end*)
      end
  | Rload _ chunk addr => 
       hSload sm NOTRAP chunk addr lhsv
  end.

Lemma simplify_input_correct ctx (rsv: root_op) lr hrs hrs_old sis si sv
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (RSV: rsv (ir_input_of lr) sis si = Some sv)
  :WHEN hrs_lir_get hrs hrs_old (ir_input_of lr) ~> lsv THEN
  WHEN simplify rsv (ir_input_of lr) lsv (ris_smem hrs) ~> sv' THEN forall
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (SEVAL: eval_sval ctx sv <> None),
  sval_equiv ctx sv sv'.
Proof.
  inversion RR_OLD; remember RSV as HRSV; clear HeqHRSV; revert HRSV;
  unfold root_sapply; autodestruct; intros.
  destruct rsv; inv HRSV.
  - (* Rop *)
    unfold simplify. destruct (is_move_operation _ _) eqn: Hmove.
    { wlp_simplify; exploit is_move_operation_correct; eauto.
      intros (Hop & Hlsv); subst; simpl in *.
      revert SEVAL; repeat autodestruct.
      exploit hrs_lir_get_input_correct; eauto.
      intros. clear SEVAL.
      exploit fst_lhsv_imp_correct; eauto; intros (HEVAL & SEVAL).
      rewrite SEVAL; reflexivity. }
      
    wlp_simplify; erewrite H; eauto; simpl.
    exploit hrs_lir_get_input_correct; eauto.
    (*intros.*)
    (*erewrite H1, <- H0, (H ctx sis), EQ; eauto.*)
    (* TODO destruct (target_op_simplify _ _ _) eqn: Htarget_op_simp; wlp_simplify.
    { destruct (eval_list_sval _ _) eqn: OKlist; try congruence.
      rewrite <- H; exploit target_op_simplify_correct; eauto. }
    inv REF; clear Htarget_op_simp.
       intuition eauto. *)
  - (* Rload *)
    destruct trap; wlp_simplify; intros.
    + revert SEVAL; simpl. repeat autodestruct.
      erewrite H; eauto. intros; erewrite hrs_lir_get_input_correct; eauto.
      simplify_option.
    + erewrite H; eauto.
      * erewrite hrs_lir_get_input_correct; eauto.
      * rewrite MEM_EQ; auto.
Qed.

Lemma simplify_correct ctx (rsv: root_op) lir hrs hrs_old sis si sv
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (RSV: rsv lir sis si = Some sv)
  :WHEN hrs_lir_get hrs hrs_old lir ~> lsv THEN
  WHEN simplify rsv lir lsv (ris_smem hrs) ~> sv' THEN forall
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (SEVAL: eval_sval ctx sv <> None)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  sval_equiv ctx sv sv'.
Proof.
  inversion RR_OLD; remember RSV as HRSV; clear HeqHRSV; revert HRSV;
  unfold root_sapply; autodestruct; intros.
  destruct rsv; inv HRSV.
  - (* Rop *)
    unfold simplify. destruct (is_move_operation _ _) eqn: Hmove.
    { wlp_simplify; exploit is_move_operation_correct; eauto.
      intros (Hop & Hlsv); subst; simpl in *.
      revert SEVAL; repeat autodestruct. intros _ _ LSEVAL _.
      revert EQ; autodestruct; intros IRS HL; inv HL.
      revert RSV; unfold root_sapply. autodestruct; intros LMAP HL.
      inv HL. exploit hrs_lir_get_correct; eauto; intros LSEVAL_EQ. 
      exploit (fst_lhsv_imp_correct exta ctx (fScons s fSnil)); eauto.
      intros (HEVAL & SEVAL). symmetry; assumption. }
      
    wlp_simplify; erewrite H; eauto; simpl.
    exploit hrs_lir_get_correct; eauto.
    (*intros.*)
    (*erewrite H1, <- H0, (H ctx sis), EQ; eauto.*)
    (* TODO destruct (target_op_simplify _ _ _) eqn: Htarget_op_simp; wlp_simplify.
    { destruct (eval_list_sval _ _) eqn: OKlist; try congruence.
      rewrite <- H; exploit target_op_simplify_correct; eauto. }
    inv REF; clear Htarget_op_simp.
       intuition eauto. *)
  - (* Rload *)
    destruct trap; wlp_simplify; intros.
    + revert SEVAL; simpl. repeat autodestruct.
      erewrite H; eauto. intros; erewrite hrs_lir_get_correct; eauto.
      simplify_option.
    + erewrite H; eauto.
      * erewrite hrs_lir_get_correct; eauto.
      * rewrite MEM_EQ; auto.
Qed.
Local Hint Resolve simplify_input_correct: wlp.
Global Opaque simplify.

Definition red_PTree_set (r: reg) (sv: sval) (hrs: ristate): PTree.t sval :=
  match (ris_input_init hrs), sv with
  | true, Sinput r' _ =>
      if Pos.eq_dec r r' 
      then PTree.remove r' hrs.(ris_sreg)
      else PTree.set r sv hrs.(ris_sreg)
  (* TODO | false, Sdead _ =>*)
      (*PTree.remove r hrs*)
  | _, _ => PTree.set r sv hrs.(ris_sreg)
  end.

Lemma red_PTree_set_correct (r r0:reg) sv usv usv' (hrs: ristate) ctx: forall
  (RED: (ris_sreg_set hrs (red_PTree_set r sv hrs)) r0 = Some usv)
  (SET: (ris_sreg_set hrs (PTree.set r sv hrs.(ris_sreg))) r0 = Some usv'),
  sval_equiv ctx usv usv'.
Proof.
  unfold red_PTree_set, ris_sreg_set, ris_sreg_get; simpl.
  destruct (ris_input_init hrs) eqn:Hinit, sv; simpl; auto.
  1: destruct (Pos.eq_dec r r1); auto; subst; [ rename r1 into r |].
  all: destruct (Pos.eq_dec r r0); auto;
       [ subst; rewrite PTree.gss; try rewrite PTree.grs; try_simplify_someHyps |
         rewrite PTree.gso; try rewrite PTree.gro; simpl; auto; autodestruct ].
  (* TODO all: destruct (Pos.eq_dec r r0); auto;*)
       (*[ subst; rewrite PTree.grs, PTree.gss; simpl; auto |*)
         (*rewrite PTree.gro, PTree.gso; simpl; auto].*)
Qed.

Lemma red_PTree_set_refines_none (r r0:reg) hrs sv:
  ris_sreg_set hrs (red_PTree_set r sv hrs) r0 = None <->
  ris_sreg_set hrs (PTree.set r sv hrs.(ris_sreg)) r0 = None.
Proof.
  split; intros HUSV1;
  generalize HUSV1; clear HUSV1; unfold red_PTree_set, ris_sreg_set, ris_sreg_get;
  repeat autodestruct; subst; intros; simpl in EQ0; discriminate.
Qed.

Lemma red_PTree_set_refines_sval (r r0:reg) ctx hrs sis sv1 sv2 ousv
  (ESVEQ: sval_equiv ctx sv1 sv2)
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (RED: ris_sreg_set hrs (red_PTree_set r sv1 hrs) r0 = ousv)
  :osval_equiv ctx ousv (if Pos.eq_dec r r0 then Some sv2 else sis r0).
Proof.
  destruct ousv.
  - assert (SET: exists usv', (ris_sreg_set hrs (PTree.set r sv1 hrs.(ris_sreg))) r0 = Some usv').
    { generalize RED; clear RED. unfold red_PTree_set, ris_sreg_set, ris_sreg_get.
      simplify_option. }
    destruct SET as (usv & SET). unfold eval_osv.
    erewrite red_PTree_set_correct with (usv':=usv); eauto.
    generalize SET; clear SET. unfold ris_sreg_set, ris_sreg_get.
    destruct (Pos.eq_dec r r0).
    + subst; simpl. rewrite PTree.gss; simpl; auto.
      intro SSV; inv SSV; assumption.
    + inv RR; simpl. rewrite PTree.gso; simpl; auto.
      fold (ris_sreg_get hrs r0); intros HSREG.
      fold (eval_osv ctx (Some usv)).
      fold (eval_osv ctx (sis r0)).
      rewrite <- HSREG, <- REG_EQ; auto.
  - apply red_PTree_set_refines_none in RED as SET.
    generalize SET; clear SET. unfold ris_sreg_set, ris_sreg_get.
    repeat autodestruct; subst; simpl.
    + rewrite PTree.gss. congruence.
    + rewrite PTree.gso; auto. inv RR. intros.
      assert (HN: hrs r0 = None) by (unfold ris_sreg_get; rewrite EQ0, EQ1; auto).
      apply ALIVE_EQ in HN; auto. rewrite HN; simpl; reflexivity.
Qed.

Lemma red_PTree_set_alive_eq ctx hrs sis r r0 sv res
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  :ris_sreg_set hrs (red_PTree_set r res hrs) r0 = None <->
  set_sreg r sv sis r0 = None.
Proof.
  rewrite red_PTree_set_refines_none.
   unfold ris_sreg_get, set_sreg; simpl.
   destruct (Pos.eq_dec r r0); subst; simpl.
   - rewrite PTree.gss; split; congruence.
   - rewrite PTree.gso; auto. 
     intros. inv RR; autodestruct.
     all: 
       rewrite <- ALIVE_EQ; auto; unfold ris_sreg_get;
       intros EQ; rewrite EQ; split; congruence.
Qed.

Definition cbranch_expanse (prev: ristate) (cond: condition) (args: list reg): ?? (condition * list_sval) :=
  (*match target_cbranch_expanse prev cond args with*)
    (*| Some (cond', vargs) => *)
      (*DO vargs' <~ fsval_list_proj vargs;;*)
      (*RET (cond', vargs')*)
     (*| None =>*)
      DO vargs <~ hlist_sreg_get prev args ;;
      RET (cond, vargs)
  (*end.*).

Lemma cbranch_expanse_lmap_nofail hrs c l:
  WHEN cbranch_expanse hrs c l ~> r THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  lmap_sv sis l = None -> False.
Proof.
  wlp_simplify. wlp_exploit hlist_sreg_get_nofail.
Qed.
  
Lemma cbranch_expanse_correct hrs c l:
  WHEN cbranch_expanse hrs c l ~> r THEN forall ctx sis l'
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (LMAP: lmap_sv sis l = Some l'),
  eval_scondition ctx (fst r) (snd r) =
  eval_scondition ctx c l'.
Proof.
  (* TODO destruct (target_cbranch_expanse _ _ _) eqn: TARGET;*)
  wlp_simplify; unfold eval_scondition; inv RR. erewrite H with (sreg:=sis); eauto.
  (*destruct p as [c' l']; simpl.*)
  (*exploit target_cbranch_expanse_correct; eauto.*)
Qed.
Local Hint Resolve cbranch_expanse_correct: wlp.
Global Opaque cbranch_expanse.

(** ** Assignment of registers *)

Fixpoint lsv_in_imp (sv: sval) lsv :=
  match lsv with
  | nil => RET false
  | sv'::lsv =>
      DO b <~ phys_eq sv sv';;
      if b then RET true
      else lsv_in_imp sv lsv
  end.

Lemma lsv_in_imp_correct lsv: forall sv,
  WHEN lsv_in_imp sv lsv ~> b THEN b = true ->
  In sv lsv.
Proof.
  induction lsv; wlp_simplify; congruence.
Qed.
Local Hint Resolve lsv_in_imp_correct: wlp.

Definition hrs_sv_set r sv (hrs: ristate): ?? ristate :=
  RET {| ris_smem := hrs.(ris_smem);
         ris_input_init := hrs.(ris_input_init);
         si_mode := hrs.(si_mode);
         ok_rsval := hrs.(ok_rsval);
         ris_sreg:= red_PTree_set r sv hrs |}.

Definition hrs_rsv_set_trap r (lir: list ireg) rsv (hrs hrs_old: ristate): ?? ristate :=
  DO lsv <~ hrs_lir_get hrs hrs_old lir;;
  DO sv <~ root_happly rsv lsv (ris_smem hrs);;
  DO ok_lsv <~
    (if (negb hrs.(si_mode)) then (
       XDEBUG sv (fun sv => DO sv_name <~ string_of_hashcode (sval_get_hid sv);;
                  RET ("-- insert undef behavior of hashcode:" +; (CamlStr sv_name))%string);;
       RET (sv::(ok_rsval hrs)))
     else (
       DO bin <~ lsv_in_imp sv (ok_rsval hrs);;
       if bin then RET (ok_rsval hrs)
       else FAILWITH "hrs_rsv_set: adding potential failure"));;
  DO simp <~ simplify rsv lir lsv (ris_smem hrs);;
  RET (ris_sreg_ok_set hrs (red_PTree_set r simp hrs) ok_lsv).

Definition hrs_rsv_set_notrap r (lir: list ireg) rsv (hrs hrs_old: ristate): ?? ristate :=
  DO lsv <~ hrs_lir_get hrs hrs_old lir;;
  DO simp <~ simplify rsv lir lsv (ris_smem hrs);;
  RET (ris_sreg_ok_set hrs (red_PTree_set r simp hrs) (ok_rsval hrs)).

Definition hrs_rsv_set r (lir: list ireg) rsv (hrs hrs_old: ristate): ?? ristate :=
  let mayt := may_trap rsv lir in
  if mayt then hrs_rsv_set_trap r lir rsv hrs hrs_old
  else hrs_rsv_set_notrap r lir rsv hrs hrs_old.

Definition hrs_rsv_set_input r (args: list reg) rsv hrs :=
  hrs_rsv_set r (ir_input_of args) rsv hrs hrs.

Lemma ok_hrset_sreg (rsv:root_op) ctx (sis: sistate) si r lr sv
  (RSV: rsv lr sis si = Some sv)
  :sis_ok ctx (set_sreg r sv sis)
  <-> (sis_ok ctx sis /\ eval_sval ctx sv <> None).
Proof.
  unfold set_sreg; simpl; split.
  - intros. destruct H as [[OK_SV OK_PRE] OK_SMEM OK_SREG]; simpl in *.
    repeat (split; try tauto).
    + intros r0 sv0; generalize (OK_SREG r0 sv0); clear OK_SREG;
      destruct (Pos.eq_dec r r0); subst; intros; try_simplify_someHyps.
    + generalize (OK_SREG r sv); clear OK_SREG; destruct (Pos.eq_dec r r); try_simplify_someHyps.
  - intros (OK & SEVAL). inv OK.
    repeat (split; try tauto; eauto).
    intros r0 sv0; destruct (Pos.eq_dec r r0) eqn:Heq; subst; simpl;
    rewrite Heq; eauto. intros HSV; inv HSV; assumption.
Qed.

(* TODO move? *)
Lemma eval_lmap_sv_input_nofail (lr: list reg): forall ctx sis si lsv
  (SOK: sis_ok ctx sis)
  (LMAP: lmap_sv (ir_subst_si sis si) (ir_input_of lr) = Some lsv),
  eval_list_sval ctx lsv = None -> False.
Proof.
  induction lr.
  - simpl; intros; try_simplify_someHyps.
  - intros; simplify_option.
    generalize H; clear H; repeat autodestruct; intros.
    + eapply IHlr; eauto.
    + inv SOK. generalize EQ1; clear EQ1 H.
      unfold ir_subst_si; simpl.
      intros; eapply OK_SREG in EQ; eauto.
Qed.

(* TODO remove?
Lemma hrs_sv_set_preserv_rinit r sv hrs b:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  ris_input_init hrs = b -> ris_input_init hrs' = b.
Proof.
  wlp_simplify.
Qed.

Lemma hrs_sv_set_preserv_smem r sv hrs:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  hrs.(ris_smem) = hrs'.(ris_smem).
Proof.
  wlp_simplify.
Qed.

Lemma hrs_sv_set_preserv_sim r sv hrs:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  hrs.(si_mode) = hrs'.(si_mode).
Proof.
  wlp_simplify.
Qed.

Lemma hrs_sv_set_rok_equiv ctx hrs r sv:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  ris_ok ctx hrs <-> ris_ok ctx hrs'.
Proof.
  wlp_simplify; inv H; econstructor; simpl; eauto.
Qed.

Lemma hrs_sv_set_gss ctx hrs r sv:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  eval_osv ctx (hrs' r) = eval_sval ctx sv.
Proof.
  wlp_simplify; unfold red_PTree_set, ris_sreg_get; simpl.
  repeat autodestruct; subst; auto;
  try (rewrite PTree.grs; congruence);
  try (rewrite PTree.gss; try_simplify_someHyps).
Qed.

Lemma hrs_sv_set_gso ctx hrs r r0 sv:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  r <> r0 -> eval_osv ctx (hrs r0) = eval_osv ctx (hrs' r0).
Proof.
  wlp_simplify; unfold red_PTree_set, ris_sreg_get; simpl.
  repeat autodestruct; subst; auto;
  try (rewrite PTree.gro; congruence);
  try (rewrite PTree.gso; try_simplify_someHyps).
Qed.

Lemma hrs_sv_set_nofail r sv hrs:
  WHEN hrs_sv_set r sv hrs ~> hrs' THEN
  hrs' r = None -> False.
Proof.
  wlp_simplify. generalize H; clear H.
  unfold ris_sreg_get, red_PTree_set; simpl.
  repeat autodestruct.
  rewrite PTree.gss; congruence.
Qed.

Lemma hrs_rsv_set_preserv_rok ctx r lir rsv hrs hrs_old:
  WHEN hrs_rsv_set r lir rsv hrs hrs_old ~> hrs' THEN forall
  (SIM: si_mode hrs = true)
  (ROK: ris_ok ctx hrs),
  ris_ok ctx hrs'.
Proof.
  wlp_simplify; inv ROK; constructor; auto; simpl.
  rewrite SIM in H1; simpl in H1.
  intros sv [CUR|HIN]; auto; subst.
  apply OK_RREG; auto.
Qed.*)

Lemma hrs_rsv_set_preserv_rinit r lir rsv hrs hrs_old b:
  WHEN hrs_rsv_set r lir rsv hrs hrs_old ~> hrs' THEN
  ris_input_init hrs = b -> ris_input_init hrs' = b.
Proof.
  wlp_simplify.
Qed.

(* TODO remove?
Lemma hrs_rsv_set_preserv_smem r lir rsv hrs hrs_old:
  WHEN hrs_rsv_set r lir rsv hrs hrs_old ~> hrs' THEN
  hrs.(ris_smem) = hrs'.(ris_smem).
Proof.
  wlp_simplify.
Qed.

Lemma hrs_rsv_set_preserv_sim r lir rsv hrs hrs_old:
  WHEN hrs_rsv_set r lir rsv hrs hrs_old ~> hrs' THEN
  hrs.(si_mode) = hrs'.(si_mode).
Proof.
  wlp_simplify.
Qed.
 *)

(* TODO remove?
Lemma hrs_rsv_set_gss ctx r lir rsv sv (hrs hrs_old: ristate) sis si:
  WHEN hrs_rsv_set r lir rsv hrs hrs_old ~> hrs' THEN forall
  (ROK: ris_ok ctx hrs_old)
  (RR: ris_refines ctx hrs_old sis)
  (RSV: rsv lir sis si = Some sv),
  eval_osv ctx (hrs' r) = eval_sval ctx sv.
Proof.
  wlp_simplify; unfold red_PTree_set, ris_sreg_get; simpl;
  revert RSV; unfold root_sapply; autodestruct.
  autodestruct; simpl.
  - autodestruct.
    + autodestruct; subst.
      * rewrite PTree.grs.
      rewrite PTree.gss || rewrite PTree.gso; auto.
  ris_sreg_get, root_sapply; simpl;
  repeat autodestruct; subst; auto;
  try (rewrite PTree.grs; congruence).
  try (rewrite PTree.gss; try_simplify_someHyps).
Qed.
 *)


(*
Lemma hrs_rsv_set_nofail dest args rop hrs hrs_old:
  WHEN hrs_rsv_set dest args rop hrs hrs_old ~> hrs' THEN
  hrs' dest = None -> False.
Proof.
  wlp_simplify.
  all:
    generalize H0; clear H0;
    unfold ris_sreg_get, red_PTree_set; simpl;
    repeat autodestruct;
    rewrite PTree.gss; congruence.
Qed.
 *)

Lemma hrs_rsv_set_input_lmap_nofail dest args rop hrs:
  WHEN hrs_rsv_set_input dest args rop hrs ~> hsv THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (LMAP: lmap_sv (ir_subst_si sis si_empty) (ir_input_of args) = None), False.
Proof.
  wlp_simplify; wlp_exploit hrs_lir_get_lmap_nofail.
Qed.

Lemma rsv_set_ok_equiv_trap_nosim hrs lr rsv:
  WHEN hrs_lir_get hrs hrs (ir_input_of lr) ~> lsv THEN
  WHEN root_happly rsv lsv hrs ~> sv_ra THEN
  WHEN simplify rsv (ir_input_of lr) lsv hrs ~> sv_simp THEN forall ctx sis r sv_sis
  (RSV: rsv (ir_input_of lr) sis si_empty = Some sv_sis)
  (RR: ris_refines ctx hrs sis),
  sis_ok ctx (set_sreg r sv_sis sis) <->
  ris_ok ctx (ris_sreg_ok_set hrs (red_PTree_set r sv_simp hrs) (sv_ra :: ok_rsval hrs)).
Proof.
  wlp_xsimplify ltac:(eauto with wlp); intros; inversion RR.
  rewrite ok_hrset_sreg, OK_EQUIV; eauto; split.
  - intros (ROK & SEVAL); inv ROK.
    assert (ROK: ris_ok ctx hrs) by (econstructor; eauto).
    econstructor; eauto; simpl.
    intuition (subst; eauto). remember RSV as RSV'; clear HeqRSV'.
    revert RSV; unfold root_sapply; autodestruct; intros; eauto.
    exploit hrs_lir_get_input_correct; eauto.
    intros EVAL_LIR.
    erewrite <- root_happly_input_correct with (sv':=sv_sis) in SEVAL; eauto.
  - intros (OK_RMEM & OK_RREG); simpl in *.
    assert (ROK: ris_ok ctx hrs) by (econstructor; eauto).
    erewrite <- root_happly_input_correct with (sv':=sv_sis); eauto.
Qed.

Lemma rsv_set_ok_equiv_trap_sim hrs lr rsv:
  WHEN hrs_lir_get hrs hrs (ir_input_of lr) ~> lsv THEN
  WHEN root_happly rsv lsv hrs ~> sv_ra THEN
  WHEN simplify rsv (ir_input_of lr) lsv hrs ~> sv_simp THEN forall ctx sis r sv_sis
  (RSV: rsv (ir_input_of lr) sis si_empty = Some sv_sis)
  (RR: ris_refines ctx hrs sis)
  (HIN: In sv_ra (ok_rsval hrs)),
  sis_ok ctx (set_sreg r sv_sis sis) <->
  ris_ok ctx (ris_sreg_ok_set hrs (red_PTree_set r sv_simp hrs) (ok_rsval hrs)).
Proof.
  wlp_xsimplify ltac:(eauto with wlp); intros; inversion RR.
  rewrite ok_hrset_sreg, OK_EQUIV; eauto; split.
  - intros (ROK & SEVAL); inv ROK.
    assert (ROK: ris_ok ctx hrs) by (econstructor; eauto).
    econstructor; eauto; simpl.
  - intros (OK_RMEM & OK_RREG); simpl in *.
    assert (ROK: ris_ok ctx hrs) by (econstructor; eauto).
    erewrite <- root_happly_input_correct with (sv':=sv_sis); eauto.
Qed.

Lemma rsv_set_ok_equiv_notrap hrs lr rsv:
  WHEN hrs_lir_get hrs hrs (ir_input_of lr) ~> lsv THEN
  WHEN simplify rsv (ir_input_of lr) lsv hrs ~> sv_simp THEN forall ctx sis r sv_sis
  (RSV: rsv (ir_input_of lr) sis si_empty = Some sv_sis)
  (RR: ris_refines ctx hrs sis)
  (MAYT: may_trap rsv (ir_input_of lr) = false),
  sis_ok ctx (set_sreg r sv_sis sis) <->
  ris_ok ctx (ris_sreg_ok_set hrs (red_PTree_set r sv_simp hrs) (ok_rsval hrs)).
Proof.
  wlp_xsimplify ltac:(eauto with wlp); intros; inversion RR.
  rewrite ok_hrset_sreg, OK_EQUIV; eauto; split.
  - intros (ROK & SEVAL); inv ROK.
    econstructor; eauto.
  - intros (OK_RMEM & OK_RREG).
    assert (ROK: ris_ok ctx hrs) by (econstructor; eauto).
    split; auto.
    assert (HLM: exists lsv, lmap_sv (ir_subst_si sis si_empty) (ir_input_of lr) = Some lsv).
    { destruct lmap_sv eqn:EQLM; [ eexists; eauto |].
      wlp_exploit hrs_lir_get_lmap_nofail. }
    destruct HLM as (lsv & HLM).
    intros SNONE; exploit may_trap_correct; eauto.
    + intros LNONE; eapply eval_lmap_sv_input_nofail; eauto.
      intuition.
    + rewrite <- MEM_EQ; auto.
Qed.

Lemma rsv_set_alive_eq ctx sis hrs sv_sis sv_ref r:
  ris_refines ctx hrs sis ->
  sis_ok ctx sis /\ eval_sval ctx sv_sis <> None ->
  forall r0 rsvals,
  ris_sreg_ok_set hrs (red_PTree_set r sv_ref hrs) rsvals r0 =
  None <-> set_sreg r sv_sis sis r0 = None.
Proof.
  intros RR (SOK & SEVAL) r0 rsvals; inversion RR.
  apply OK_EQUIV in SOK as ROK.
  rewrite ris_sreg_set_access.
  rewrite red_PTree_set_alive_eq; eauto.
  reflexivity.
Qed.

Lemma rsv_set_reg_eq ctx sis rsv lr (hrs: ristate) sv_sis r:
  WHEN hrs_lir_get hrs hrs (ir_input_of lr) ~> lsv THEN
  WHEN simplify rsv (ir_input_of lr) lsv hrs ~> sv_ref THEN
  rsv (ir_input_of lr) sis si_empty = Some sv_sis ->
  ris_refines ctx hrs sis ->
  sis_ok ctx sis /\ eval_sval ctx sv_sis <> None ->
  forall r0 rsvals,
  eval_osv ctx (ris_sreg_ok_set hrs (red_PTree_set r sv_ref hrs) rsvals r0) =
  eval_osv ctx (set_sreg r sv_sis sis r0).
Proof.
  do 2 (intros; subst; wlp_step ltac:(eauto with wlp)).
  intros RSV RR (SOK & SEVAL) r0 rsvals; inversion RR.
  apply OK_EQUIV in SOK as ROK.
  rewrite ris_sreg_set_access.
  erewrite red_PTree_set_refines_sval at 1; eauto.
  unfold set_sreg; simpl; autodestruct; simpl.
  erewrite <- simplify_input_correct; eauto.
Qed.

Lemma hrs_rsv_set_input_correct r lr rsv hrs:
  WHEN hrs_rsv_set_input r lr rsv hrs ~> hrs' THEN forall ctx sis sv
  (RR: ris_refines ctx hrs sis)
  (RSV: rsv (ir_input_of lr) sis si_empty = Some sv),
  ris_refines ctx hrs' (set_sreg r sv sis).
Proof.
  wlp_simplify; inversion RR;
  [ exploit rsv_set_ok_equiv_trap_nosim; eauto; intros X_OK_EQUIV
  | exploit rsv_set_ok_equiv_trap_sim; eauto; intros X_OK_EQUIV
  | exploit rsv_set_ok_equiv_notrap; eauto; intros X_OK_EQUIV ];
  split; auto; rewrite <- X_OK_EQUIV, ok_hrset_sreg; eauto.
  1,5,9: reflexivity.
  1,4,7: intuition eauto.
  1,3,5: intros; eapply rsv_set_alive_eq; eauto.
  all: intros; eapply rsv_set_reg_eq; eauto.
Qed.

(** ** Assignment of memory *)

Definition hrexec_store chunk addr args src hrs: ?? ristate :=
  DO hargs <~ hlist_sreg_get hrs args;;
  DO hsrc <~ hrs_sreg_get hrs src;;
  DO hm <~ hSstore hrs chunk addr hargs hsrc;;
  RET (rset_smem hm hrs).

Lemma hrexec_store_preserv_rinit chunk addr args src hrs b:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN
  ris_input_init hrs = b ->
  ris_input_init hrs' = b.
Proof.
  wlp_simplify.
Qed.

Lemma hrexec_store_nofail chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  sis src = None -> False.
Proof.
  wlp_simplify. wlp_exploit hrs_sreg_get_nofail.
Qed.

Lemma hrexec_store_lmap_nofail chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  lmap_sv sis args = None -> False.
Proof.
  wlp_simplify. wlp_exploit hlist_sreg_get_nofail.
Qed.

Lemma hrexec_store_correct chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> hrs' THEN forall ctx sis sis'
  (SEXEC: sexec_store chunk addr args src sis = Some sis')
  (RR: ris_refines ctx hrs sis),
  ris_refines ctx hrs' sis'.
Proof.
  wlp_simplify. generalize SEXEC; clear SEXEC.
  unfold sexec_store; repeat autodestruct; intros.
  inv SEXEC; eapply rset_mem_correct; simpl; eauto.
  - intros X; erewrite H1; eauto.
    simplify_option.
  - intros X; inversion RR.
    erewrite H1; eauto. erewrite H0 with (sreg:=sis), EQ; eauto.
Qed.
Local Hint Resolve hrexec_store_correct: wlp.

(** ** [ris_ok] preservation between implementation and refinement *)

Lemma hrs_ok_op_okpreserv ctx op args dest hrs:
  WHEN hrs_rsv_set_input dest args (Rop op) hrs ~> rst THEN
  ris_ok ctx rst -> ris_ok ctx hrs.
Proof.
  wlp_simplify; inv H0;
  try inv H1; simpl in *; constructor; eauto.
Qed.

Lemma hrs_ok_load_okpreserv ctx chunk addr args dest hrs trap:
  WHEN hrs_rsv_set_input dest args (Rload trap chunk addr) hrs ~> rst THEN
  ris_ok ctx rst -> ris_ok ctx hrs.
Proof.
  wlp_simplify; inv H0;
  try inv H1; simpl in *; econstructor; eauto.
Qed.

Lemma hrs_ok_store_okpreserv ctx chunk addr args src hrs:
  WHEN hrexec_store chunk addr args src hrs ~> rst THEN
  ris_ok ctx rst -> ris_ok ctx hrs.
Proof.
  unfold hrexec_store; wlp_simplify.
  generalize H2. erewrite ok_rset_mem; intuition.
  specialize H1 with (sm2 := hrs).
  erewrite H1; eauto. rewrite H3. repeat autodestruct.
Qed.

(** * Applying symbolic invariants *)

Definition hrs_ival_set (hrs hrs_old: ristate) (r: reg) (iv: ival): ?? ristate :=
  match iv with
  | Ireg ir =>
      DO sv <~ hrs_ir_get hrs hrs_old ir;;
      hrs_sv_set r sv hrs
  | Iop rop args => hrs_rsv_set r args rop hrs hrs_old
  end.

Lemma hrs_ival_set_preserv_rok ctx hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN forall
  (ROK: ris_ok ctx hrs)
  (SIM: si_mode hrs = true),
  ris_ok ctx hrs'.
Proof.
  unfold hrs_ival_set; destruct iv; wlp_simplify;
  inv ROK; constructor; auto.
  rewrite SIM in H0; inv H0.
Qed.

Lemma hrs_ival_set_preserv_rinit hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  hrs.(ris_input_init) = hrs'.(ris_input_init).
Proof.
  unfold hrs_ival_set; destruct iv; wlp_simplify.
Qed.

Lemma hrs_ival_set_preserv_smem hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  hrs.(ris_smem) = hrs'.(ris_smem).
Proof.
  unfold hrs_ival_set; destruct iv; wlp_simplify.
Qed.

Lemma hrs_ival_set_preserv_sim hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  hrs.(si_mode) = hrs'.(si_mode).
Proof.
  unfold hrs_ival_set; destruct iv; wlp_simplify.
Qed.

Lemma hrs_ival_set_incl hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  incl (ok_rsval hrs) (ok_rsval hrs').
Proof.
  destruct iv; wlp_simplify; try apply incl_refl.
  apply incl_tl; apply incl_refl.
Qed.

Lemma hrs_ival_set_incl_rev hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN forall
  (SIM: si_mode hrs = true),
  incl (ok_rsval hrs') (ok_rsval hrs).
Proof.
  destruct iv; wlp_simplify; try apply incl_refl.
  rewrite SIM in H0; inv H0.
Qed.

Ltac simpl_ptree_fcts :=
  try (rewrite !PTree.grs; auto; fail);
  try (rewrite !PTree.gro; auto; fail);
  try (rewrite !PTree.gss; auto; fail);
  try (rewrite !PTree.gso; auto; fail).

Lemma red_PTree_set_ir_sv_subst (r r0:reg) ctx (hrs: ristate)
  sis (si: fpasv) ir sv
  (ESVEQ: sval_equiv ctx sv (sv_subst (sis_smem sis) sis (ir_subst (ext si) ir)))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  :eval_osv ctx (ris_sreg_set hrs (red_PTree_set r sv hrs) r0) =
  eval_sval ctx (sv_subst (sis_smem sis) sis (ext (si_set r (ir_subst (ext si) ir) si) r0)).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set, ir_subst, ext in *; simpl.
  destruct (Pos.eq_dec r r0); subst; rewrite si_gss || rewrite si_gso; auto;
  repeat (autodestruct; subst; simpl_ptree_fcts).
Qed.

Lemma red_PTree_set_ir_sis_empty (r r0:reg) ctx (hrs: ristate) (si: fpasv) ir sv
  (ESVEQ: sval_equiv ctx sv (ir_subst (ext si) ir))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r))
  :eval_osv ctx (ris_sreg_set hrs (red_PTree_set r sv hrs) r0) =
  eval_sval ctx (ext (si_set r (ir_subst (ext si) ir) si) r0).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set, ir_subst, ext in *; simpl.
  destruct (Pos.eq_dec r r0); subst; rewrite si_gss || rewrite si_gso; auto;
  repeat (autodestruct; subst; simpl_ptree_fcts).
Qed.

Lemma red_PTree_set_rop_sv_subst sv sv' (r r0: reg) ctx (hrs: ristate)
  sis (si: fpasv) args (rop: root_op) lsv l
  (ESVEQ: sval_equiv ctx sv sv')
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx lsv)
  (LRSUBST: list_sval_equiv ctx l (lsv_subst (sis_smem sis) sis (lsvof (ext si) args)))
  (LMAP: lmap_sv (ir_subst_si sis si) args = Some lsv)
  (RSV: rop args sis si = Some sv)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  :eval_osv ctx (ris_sreg_set hrs (red_PTree_set r sv' hrs) r0) =
  eval_sval ctx (sv_subst (sis_smem sis) sis (ext (si_set r (rop_subst (ext si) rop args) si) r0)).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set, rop_subst, ext in *; simpl.
  revert RSV; unfold root_sapply; rewrite LMAP; intros HROP.
  destruct (Pos.eq_dec r r0); subst; rewrite si_gss || rewrite si_gso; auto.
  - repeat (autodestruct; subst;
      try (rewrite PTree.grs || rewrite PTree.gss;
           autodestruct; inv HROP; simpl in *;
           rewrite <- ESVEQ; unfold ext in *;
           rewrite <- ELSVEQ, LRSUBST; reflexivity; fail)).
  - repeat (autodestruct; subst;
      try (rewrite PTree.gro || rewrite PTree.gso; auto; eauto; fail)).
Qed.

Lemma red_PTree_set_rop_sis_empty sv sv' (r r0: reg) ctx (hrs: ristate)
  (si: fpasv) args (rop: root_op) lsv l
  (ESVEQ: sval_equiv ctx sv sv')
  (ELSVEQ: eval_list_sval ctx l = eval_list_sval ctx lsv)
  (LRSUBST: list_sval_equiv ctx l (lsvof (ext si) args))
  (LMAP: lmap_sv (ir_subst_si sis_empty si) args = Some lsv)
  (RSV: rop args sis_empty si = Some sv)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r))
  :eval_osv ctx (ris_sreg_set hrs (red_PTree_set r sv' hrs) r0) =
  eval_sval ctx (ext (si_set r (rop_subst (ext si) rop args) si) r0).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set, rop_subst, ext in *; simpl.
  revert RSV; unfold root_sapply; rewrite LMAP; intros HROP.
  destruct (Pos.eq_dec r r0); subst; rewrite si_gss || rewrite si_gso; auto.
  - repeat (autodestruct; subst;
      try (rewrite PTree.grs || rewrite PTree.gss;
           autodestruct; inv HROP; simpl in *;
           rewrite <- ESVEQ; unfold ext in *;
           rewrite <- ELSVEQ, LRSUBST; reflexivity; fail)).
  - repeat (autodestruct; subst;
      try (rewrite PTree.gro || rewrite PTree.gso; auto; eauto; fail)).
Qed.

Lemma red_PTree_set_rop_sis_empty' sv sv' (r r0: reg) ctx (hrs hrs_old: ristate)
  (si: fpasv) sis args (rop: root_op) lsv
  (ESVEQ: sval_equiv ctx sv sv')
  (ELSVEQ: list_sval_equiv ctx (lsv_subst (sis_smem sis) sis (lsvof (ext si) args)) lsv)
  (LMAP: lmap_sv (ir_subst_si sis si) args = Some lsv)
  (SMEM: sis_smem sis = fSinit)
  (RSV: rop args sis si = Some sv)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  :eval_osv ctx (ris_sreg_set hrs (red_PTree_set r sv' hrs) r0) =
  eval_sval ctx (sv_subst (sis_smem sis) sis (ext (si_set r (rop_subst (ext si) rop args) si) r0)).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set, rop_subst, ext in *; simpl.
  revert RSV; unfold root_sapply; rewrite LMAP; intros HROP.
  destruct (Pos.eq_dec r r0); subst; rewrite si_gss || rewrite si_gso; auto.
  - repeat (autodestruct; subst;
      try (rewrite PTree.grs || rewrite PTree.gss;
        autodestruct; inv HROP; try rewrite SMEM in *; simpl in *;
        rewrite ELSVEQ, ESVEQ; reflexivity; fail)).
  - repeat (autodestruct; subst;
      try (rewrite PTree.gro || rewrite PTree.gso; auto; eauto; fail)).
Qed.

(* TODO remove?
Lemma red_PTree_set_osval_equiv sv sv' ctx (r r0: reg) hrs
  (ESVEQ: sval_equiv ctx sv sv')
  :osval_equiv ctx (ris_sreg_set hrs (red_PTree_set r sv hrs) r0)
                     (ris_sreg_set hrs (red_PTree_set r sv' hrs) r0).
Proof.
  unfold ris_sreg_set, ris_sreg_get, red_PTree_set; simpl.
  destruct (Pos.eq_dec r r0); subst.
  - repeat (autodestruct; subst;
      try (rewrite PTree.grs || rewrite PTree.gss; auto); try_simplify_someHyps).
  - repeat (autodestruct; subst;
      try (rewrite PTree.gro || rewrite PTree.gso; auto); try_simplify_someHyps).
Qed.
 *)

(* TODO move? *)
Lemma rsv_sis_empty_rop_subst ctx (rop: root_op) args si sv
  (RSV: rop args sis_empty si = Some sv)
  :sval_equiv ctx sv (rop_subst (ext si) rop args).
Proof.
  revert RSV; unfold root_sapply, rop_subst.
  erewrite lmap_sv_empty_lsv_subst.
  autodestruct; intros ROP HINV; inv HINV;
  simpl; autorewrite with special using reflexivity.
Qed.

Lemma rsv_sis_rop_subst ctx (rop: root_op) args sis si sv
  (RSV: rop args sis si = Some sv)
  :sval_equiv ctx sv (sv_subst (sis_smem sis) sis (rop_subst (ext si) rop args)).
Proof.
  revert RSV; unfold root_sapply, rop_subst.
  repeat autodestruct; intros ROP LMAP HINV; inv HINV; simpl;
  erewrite lmap_sv_lsv_subst; auto.
Qed.

Lemma hrs_ival_set_target_reg_subst_rop ctx (si: fpasv) hrs r r0 rop args
  :WHEN hrs_lir_get hrs ris_empty args ~> lsv THEN
  WHEN simplify rop args lsv hrs ~> sv THEN forall
  (ROK: ris_ok ctx ris_empty)
  (RR: ris_refines ctx ris_empty sis_empty)
  (MEM_EQ: ris_smem hrs = fSinit)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r))
  (SIOK : si_ok (si_set r0 (rop_subst (ext si) rop args) si) ctx),
  eval_osv ctx
    match (red_PTree_set r0 sv hrs) ! r with
    | Some sv => Some sv
    | None => ASSERT ris_input_init hrs IN Some (fSinput r)
    end = eval_sval ctx (ext (si_set r0 (rop_subst (ext si) rop args) si) r).
Proof.
  wlp_simplify.
  exploit (hrs_lir_get_exists_rop ctx args hrs ris_empty rop sis_empty si); eauto; intros (sv & RSV).
  exploit rsv_sis_empty_rop_subst; eauto; intros ESVEQ.
  eapply red_PTree_set_rop_sis_empty with (lsv:=lsv_subst (sis_smem sis_empty) sis_empty (lsvof (ext si) args)) (sv:=sv); eauto with special.
  eapply simplify_correct; eauto; [| intros; autorewrite with special using eauto ].
  rewrite ESVEQ.
  eapply SIOK. unfold rop_subst, si_set.
  autodestruct; simpl; auto.
Qed.

Lemma hrs_ival_set_target_reg_subst_rop' ctx (si: fpasv) hrs hrs_old r r0 rop args sis
  :WHEN hrs_lir_get hrs hrs_old args ~> lsv THEN
  WHEN simplify rop args lsv hrs ~> sv THEN forall
  (ROK: ris_ok ctx hrs_old)
  (RR: ris_refines ctx hrs_old sis)
  (MEM_EQ: ris_smem hrs = ris_smem hrs_old)
  (SMEM: sis_smem sis = fSinit)
  (SIOK: forall sv, In sv (fpa_ok (si_set r0 (rop_subst (ext si) rop args) si)) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  eval_osv ctx
    match (red_PTree_set r0 sv hrs) ! r with
    | Some sv => Some sv
    | None => ASSERT ris_input_init hrs IN Some (fSinput r)
    end = eval_sval ctx (sv_subst (sis_smem sis) sis (ext (si_set r0 (rop_subst (ext si) rop args) si) r)).
Proof.
  wlp_simplify.
  exploit (hrs_lir_get_exists_rop ctx args hrs hrs_old rop sis si); eauto; intros (sv & RSV).
  exploit rsv_sis_rop_subst; eauto; intros ESVEQ.
  destruct (lmap_sv (ir_subst_si sis si) args) eqn:LMAP; [| wlp_exploit hrs_lir_get_lmap_nofail ].
  eapply red_PTree_set_rop_sis_empty' with (sv:=sv) (lsv:=l); eauto.
  - eapply simplify_correct; eauto.
    rewrite ESVEQ; intros CONTRA; eapply SIOK; eauto.
  - apply lmap_sv_lsv_subst; auto.
Qed.

Lemma hrs_ival_set_target_reg_subst hrs r0 iv
  :WHEN hrs_ival_set hrs ris_empty r0 iv ~> hrs' THEN forall ctx r (si: fpasv)
  (MEM_EQ: ris_smem hrs = fSinit)
  (SIOK: si_ok (si_set r0 (iv_subst (ext si) iv) si) ctx)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r)),
  eval_osv ctx (hrs' r) =
  eval_sval ctx (ext (si_set r0 (iv_subst (ext si) iv) si) r).
Proof.
  destruct iv; wlp_simplify.
  2,3,4: unfold ris_sreg_get; simpl; eapply hrs_ival_set_target_reg_subst_rop; eauto with special.
  intros; exploit hrs_ir_get_subst; eauto with special; intros;
  autorewrite with special using eauto.
  intros; exploit red_PTree_set_ir_sv_subst; eauto;
  intros; autorewrite with special in *; eauto.
Qed.

Lemma hrs_ival_set_target_reg_subst' hrs hrs_old r0 iv
  :WHEN hrs_ival_set hrs hrs_old r0 iv ~> hrs' THEN forall ctx r (si: fpasv) sis
  (ROK: ris_ok ctx hrs_old)
  (RR: ris_refines ctx hrs_old sis)
  (MEM_EQ: ris_smem hrs = ris_smem hrs_old)
  (SMEM: sis_smem sis = fSinit)
  (SIOK: forall sv, In sv (fpa_ok (si_set r0 (iv_subst (ext si) iv) si)) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r))),
  eval_osv ctx (hrs' r) =
  eval_sval ctx (sv_subst (sis_smem sis) sis (ext (si_set r0 (iv_subst (ext si) iv) si) r)).
Proof.
  destruct iv; wlp_simplify.
  2,3,4: unfold ris_sreg_get; simpl; eapply hrs_ival_set_target_reg_subst_rop'; eauto.
  intros; exploit hrs_ir_get_subst; eauto; intros.
  intros; exploit red_PTree_set_ir_sv_subst; eauto.
Qed.

Lemma hrs_ival_set_in hrs r iv
  :WHEN hrs_ival_set hrs ris_empty r iv ~> hrs' THEN forall ctx sv (si: fpasv)
  (HIND: In sv (ok_rsval hrs) ->
         exists sv',
           sval_equiv ctx sv sv'
           /\ In sv' (fpa_ok si))
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = fSinit)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) = eval_sval ctx (ext si r))
  (HIN: In sv (ok_rsval hrs')),
  exists sv',
    sval_equiv ctx sv sv'
    /\ In sv' (fpa_ok (si_set r (iv_subst (ext si) iv) si)).
Proof.
  destruct iv; wlp_simplify.
  1: rename H into HIND. 3: rename H2 into HIND.
  4: rename H1 into HIND. 5: rename H0 into HIND.
  1,3,4,5: destruct HIND as (sv' & SEVAL & HIN_SI); intuition eauto.
  exploit (hrs_lir_get_exists_rop ctx args hrs ris_empty rop sis_empty si); eauto with special;
  intros (sv' & RSV); subst.
  exploit rsv_sis_empty_rop_subst; eauto; intros ESVEQ1.
  exploit root_happly_correct; eauto with special;
  [ intros; autorewrite with special; eauto | intros ESVEQ2 ].
  exists (rop_subst (ext si) rop args); split; eauto.
  rewrite ESVEQ2; eassumption.
Qed.

Lemma hrs_ival_set_in' hrs hrs_old r iv
  :WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN forall ctx sv (si: fpasv) sis
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (HIND: In sv (ok_rsval hrs) ->
         exists sv',
           sval_equiv ctx sv (sv_subst (sis_smem sis) sis sv')
           /\ In sv' (fpa_ok si))
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = ris_smem hrs_old)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (HIN: In sv (ok_rsval hrs')),
  exists sv',
    sval_equiv ctx sv (sv_subst (sis_smem sis) sis sv')
    /\ In sv' (fpa_ok (si_set r (iv_subst (ext si) iv) si)).
Proof.
  destruct iv; wlp_simplify.
  1: rename H into HIND. 3: rename H2 into HIND.
  4: rename H1 into HIND. 5: rename H0 into HIND.
  1,3,4,5: destruct HIND as (sv' & SEVAL & HIN_SI); intuition eauto.
  exploit (hrs_lir_get_exists_rop ctx args hrs hrs_old rop sis si); eauto;
  intros (sv' & RSV); subst.
  exploit rsv_sis_rop_subst; eauto; intros ESVEQ1.
  exploit root_happly_correct; eauto; intros ESVEQ2.
  exists (rop_subst (ext si) rop args); split; eauto.
  rewrite ESVEQ2; eassumption.
Qed.

Lemma hrs_ival_set_si_ok hrs r iv
  :WHEN hrs_ival_set hrs ris_empty r iv ~> hrs' THEN forall ctx (si: fpasv)
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = fSinit)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) = eval_sval ctx (ext si r))
  (SIOK: si_ok si ctx)
  (OK_RREG: forall sv, In sv (ok_rsval hrs') -> eval_sval ctx sv <> None),
  si_ok (si_set r (iv_subst (ext si) iv) si) ctx.
Proof.
  destruct iv; wlp_simplify;
  intros sv; simpl; intros [SVEQ|HIN]; subst; eauto.
  3: rewrite SIM in H0; inv H0.
  - unfold ir_subst, ext; repeat autodestruct; simpl; try congruence.
    intros; destruct (is_input_dec s).
    + inv i; simpl; congruence.
    + apply SIOK; eapply si_wf; eauto.
  - exploit (hrs_lir_get_exists_rop ctx args hrs ris_empty rop sis_empty si); eauto with special;
    intros (sv' & RSV); subst.
    exploit rsv_sis_empty_rop_subst; eauto; intros ESVEQ1.
    exploit root_happly_correct; eauto with special;
    [ intros; autorewrite with special; eauto | intros ESVEQ2 ].
    rewrite <- ESVEQ1, <- ESVEQ2; eauto.
  - exploit (hrs_lir_get_exists_rop ctx args hrs ris_empty rop sis_empty si); eauto with special;
    intros (sv' & RSV); subst.
    exploit rsv_sis_empty_rop_subst; eauto; intros ESVEQ; rewrite <- ESVEQ.
    eapply may_trap_correct; eauto with special; [| simpl; congruence ].
    exploit hrs_lir_get_correct; eauto with special;
    [ simpl; auto | intros; autorewrite with special; eauto | intros ELSVEQ ].
    rewrite <- ELSVEQ. eapply hrs_lir_get_eval_nofail; eauto with special.
    all: intros; autorewrite with special; eauto.
Qed.

Lemma hrs_ival_set_sv_subst ctx hrs hrs_old sis (si: fpasv) r r0 iv:
  WHEN hrs_ival_set hrs hrs_old r0 iv ~> hrs' THEN forall
  (SOK: sis_ok ctx sis)
  (ROK: ris_ok ctx hrs)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (SIM: si_mode hrs = true)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None),
  eval_osv ctx (hrs' r) = eval_sval ctx (sv_subst (sis_smem sis) sis
    (ext (si_set r0 (iv_subst (ext si) iv) si) r)).
Proof.
  destruct iv; unfold hrs_ival_set; wlp_simplify; inversion RR_OLD.
  2: rewrite SIM in H0; inv H0.
  - exploit hrs_ir_get_subst; eauto; intros ESVEQ.
    erewrite <- red_PTree_set_ir_sv_subst; eauto.
    unfold ris_sreg_set, ris_sreg_get; reflexivity.
  - exploit (hrs_lir_get_exists_rop ctx args hrs hrs_old rop sis si); eauto; intros (sv & ROP).
    exploit hrs_lir_get_subst; eauto; intros ELSVEQ.
    remember ROP as ROP'; clear HeqROP'; revert ROP'; unfold root_sapply; autodestruct.
    intros LMAP HROP; exploit hrs_lir_get_correct; eauto; intros LREQ.
    exploit root_happly_correct; eauto; intros SEVAL_RHA.
    exploit simplify_correct; eauto; [ rewrite <- SEVAL_RHA; inv ROK; apply OK_RREG; auto |].
    intros ESVEQ; erewrite <- red_PTree_set_rop_sv_subst; eauto.
    unfold ris_sreg_set, ris_sreg_get; reflexivity.
  - exploit (hrs_lir_get_exists_rop ctx args hrs hrs_old rop sis si); eauto; intros (sv & ROP).
    exploit hrs_lir_get_subst; eauto; intros LRSUBST.
    remember ROP as ROP'; clear HeqROP'; revert ROP'; unfold root_sapply; autodestruct.
    intros LMAP HROP; exploit hrs_lir_get_correct; eauto; intros LREQ.
    exploit simplify_correct; eauto.
    + intros RSVE; inversion SOK; eapply may_trap_correct; eauto.
      rewrite <- LREQ; eapply hrs_lir_get_eval_nofail; eauto.
    + intros ESVEQ; erewrite <- red_PTree_set_rop_sv_subst; eauto.
      unfold ris_sreg_set, ris_sreg_get; reflexivity.
Qed.

Lemma hrs_ival_set_tr_sis_ok ctx hrs hrs_old sis (si: fpasv) r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN forall
  (SOK: sis_ok ctx sis)
  (ROK: ris_ok ctx hrs)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (SIM: si_mode hrs = true)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None),
  forall sv, In sv (fpa_ok (si_set r (iv_subst (ext si) iv) si)) ->
  eval_sval ctx (sv_subst (sis_smem sis) sis sv) = None -> False.
Proof.
  destruct iv; unfold hrs_ival_set; wlp_simplify;
  inversion RR_OLD; inversion SOK; inversion ROK.
  2: rewrite SIM in H0; inv H0.
  - revert H0; revert H1; unfold ir_subst.
    autodestruct; intros FINPUT H; inv H; simpl.
    + autodestruct; simpl; try congruence; apply OK_SREG.
    + destruct (si (regof ir)) eqn:HSI;
      unfold ext; rewrite HSI.
      1: destruct (s); try (apply si_wf in HSI; [| intros CONTRA; inv CONTRA ]; eauto; fail).
      all: simpl; autodestruct; simpl; try congruence; apply OK_SREG.
  - revert H2; destruct (rop args sis si) eqn:RSV.
    + remember RSV as RSV'; clear HeqRSV'; revert RSV'; unfold root_sapply; autodestruct.
      intros LMAP HROP; exploit hrs_lir_get_correct; eauto; intros LREQ.
      revert H4; unfold rop_subst.
      exploit root_happly_correct; eauto; intros SEVAL_RHA.
      exploit hrs_lir_get_subst; eauto; intros LRSUBST.
      assert (OK_RHA: eval_sval ctx exta0 <> None) by eauto.
      rewrite SEVAL_RHA in OK_RHA. revert HROP.
      autodestruct; intros ROP HINV ?; inv HINV; simpl in *.
      all: rewrite <- LRSUBST, LREQ; congruence.
    + revert RSV; unfold root_sapply.
      autodestruct; [ autodestruct |];
      wlp_exploit hrs_lir_get_lmap_nofail.
  - revert H1; destruct (rop args sis si) eqn:RSV.
    + remember RSV as RSV'; clear HeqRSV'; revert RSV'; unfold root_sapply; autodestruct.
      intros LMAP HROP; exploit hrs_lir_get_correct; eauto; intros LREQ.
      rewrite <- H2. unfold rop_subst.
      exploit hrs_lir_get_subst; eauto; intros LRSUBST.
      revert HROP. autodestruct; intros HR HROP; inv HROP; simpl;
      eapply may_trap_correct in H; eauto.
      1,3: simpl in H; rewrite <- LRSUBST, LREQ; auto.
      all: rewrite <- LREQ; eapply hrs_lir_get_eval_nofail; eauto.
    + revert RSV; unfold root_sapply.
      autodestruct; [ autodestruct |];
      wlp_exploit hrs_lir_get_lmap_nofail.
Qed.

(* TODO remove?
Lemma hrs_ival_set_nofail hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  hrs' r = None -> False.
Proof.
  destruct iv; wlp_simplify.
  - wlp_exploit hrs_sv_set_nofail.
  - wlp_exploit hrs_rsv_set_nofail.
Qed.

Lemma hrs_ival_set_alive_eq hrs hrs_old r iv:
  WHEN hrs_ival_set hrs hrs_old r iv ~> hrs' THEN
  forall r0, hrs' r0 = None -> (si_set r (iv_subst (ext si_empty) iv) si_empty) r0 = None.
Proof.
  destruct iv; unfold si_empty, si_apply; wlp_simplify;
  destruct (Pos.eq_dec r r0); subst.
  2,4: rewrite PTree.gso; auto.
  all: rewrite PTree.gss.
  - wlp_exploit hrs_sv_set_nofail.
  - wlp_exploit hrs_rsv_set_nofail.
Qed.
 *)
Global Opaque hrs_ival_set.
Global Opaque hrs_sv_set hrs_rsv_set hrexec_store.
Hint Resolve hrs_rsv_set_input_correct: wlp.

(** ** Execution of builtins *)

Fixpoint hbuiltin_arg (hrs: ristate) (arg : builtin_arg reg): ?? builtin_arg sval := 
  match arg with
  | BA r => 
         DO v <~ hrs_sreg_get hrs r;;
         RET (BA v)
  | BA_int n => RET (BA_int n)
  | BA_long n => RET (BA_long n)
  | BA_float f0 => RET (BA_float f0)
  | BA_single s => RET (BA_single s)
  | BA_loadstack chunk ptr => RET (BA_loadstack chunk ptr)
  | BA_addrstack ptr => RET (BA_addrstack ptr)
  | BA_loadglobal chunk id ptr => RET (BA_loadglobal chunk id ptr)
  | BA_addrglobal id ptr => RET (BA_addrglobal id ptr)
  | BA_splitlong ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hrs ba1;;
    DO v2 <~ hbuiltin_arg hrs ba2;;
    RET (BA_splitlong v1 v2)
  | BA_addptr ba1 ba2 => 
    DO v1 <~ hbuiltin_arg hrs ba1;;
    DO v2 <~ hbuiltin_arg hrs ba2;;
    RET (BA_addptr v1 v2)
  end.

Lemma hbuiltin_arg_nofail hrs arg:
  WHEN hbuiltin_arg hrs arg ~> hargs THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  map_builtin_arg_opt sis arg = None -> False.
Proof.
  induction arg; wlp_simplify; try (inv H; fail);
  try (generalize H1; clear H1; repeat autodestruct; intros; eauto; fail).
  generalize H0; clear H0; autodestruct; intros.
  exploit hrs_sreg_get_nofail; eauto.
Qed.

Lemma hbuiltin_arg_correct hrs arg:
  WHEN hbuiltin_arg hrs arg ~> hargs THEN forall ctx (sreg: reg -> option sval)
  (RR: forall r, osval_equiv ctx (hrs r) (sreg r))
  sarg (SARG: map_builtin_arg_opt sreg arg = Some sarg),
  eval_builtin_sval ctx hargs = eval_builtin_sval ctx sarg.
Proof.
  induction arg; wlp_simplify; try (inv SARG; eauto; fail).
  + erewrite H; eauto.
    simplify_option.
  + generalize SARG; clear SARG.
    do 2 autodestruct; intros.
    erewrite H; eauto.
    erewrite H0; eauto.
    simplify_option.
  + generalize SARG; clear SARG.
    do 2 autodestruct; intros.
    erewrite H; eauto.
    erewrite H0; eauto.
    simplify_option.
Qed.
Global Opaque hbuiltin_arg.
Local Hint Resolve hbuiltin_arg_correct: wlp.

Fixpoint hbuiltin_args hrs (args: list (builtin_arg reg)): ?? list (builtin_arg sval) :=
  match args with
  | nil => RET nil
  | a::l =>
    DO ha <~ hbuiltin_arg hrs a;;
    DO hl <~ hbuiltin_args hrs l;;
    RET (ha::hl)
    end.

Lemma hbuiltin_args_nofail hrs args:
  WHEN hbuiltin_args hrs args ~> hargs THEN forall ctx sis
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  bamap_opt (map_builtin_arg_opt sis) args = None -> False.
Proof.
  unfold bargs_refines; induction args; wlp_simplify; try (inv H; fail).
  generalize H1; clear H1. repeat autodestruct; intros; inv H1; eauto.
  exploit hbuiltin_arg_nofail; eauto.
Qed.

Lemma hbuiltin_args_correct hrs args:
  WHEN hbuiltin_args hrs args ~> hargs THEN forall ctx (sreg: reg -> option sval)
  (EOSVEQ: forall r, osval_equiv ctx (hrs r) (sreg r))
  sargs (SARGS: bamap_opt (map_builtin_arg_opt sreg) args = Some sargs),
  bargs_refines ctx hargs sargs.
Proof.
  unfold bargs_refines; induction args; wlp_simplify.
  - inv SARGS; simpl; reflexivity.
  - generalize SARGS; clear SARGS. do 2 autodestruct; intros; inv SARGS; simpl.
    erewrite H; eauto. erewrite H0; eauto.
Qed.
Global Opaque hbuiltin_args.
Local Hint Resolve hbuiltin_args_correct: wlp.

(** ** Execution of final instructions *)

Definition hsum_left_optmap {A B C} (f: A -> ?? B) (x: A + C): ?? (B + C) :=
  match x with
  | inl r => DO hr <~ f r;; RET (inl hr)
  | inr s => RET (inr s)
  end.

Lemma hsum_left_optmap_nofail hrs (ros: reg + ident):
  WHEN hsum_left_optmap (hrs_sreg_get hrs) ros ~> hsi THEN forall ctx (sis: sistate)
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis),
  sum_left_optmap sis ros = None -> False.
Proof.
  destruct ros; wlp_simplify; try congruence.
  destruct (sis r) eqn:EQ; inv H0.
  exploit hrs_sreg_get_nofail; eauto.
Qed.

Lemma hsum_left_optmap_correct hrs ros:
  WHEN hsum_left_optmap (hrs_sreg_get hrs) ros ~> hsi THEN
  forall ctx (sreg: reg -> option sval) (svi: sval + ident)
  (EOSVEQ: forall r, osval_equiv ctx (hrs r) (sreg r))
  (SUM: sum_left_optmap sreg ros = Some svi),
  rsvident_refines ctx hsi svi.
Proof.
  destruct ros; wlp_simplify;
  simplify_option; econstructor; eauto.
  erewrite H, EQ; eauto.
Qed.
Global Opaque hsum_left_optmap.
Local Hint Resolve hsum_left_optmap_correct: wlp.

Definition hrexec_final_sfv (i: final) hrs: ?? sfval := 
  match i with
  | Bgoto pc => RET (Sgoto pc)
  | Bcall sig ros args res pc => 
      DO svos <~ hsum_left_optmap (hrs_sreg_get hrs) ros;;
      DO sargs <~ hlist_sreg_get hrs args;;
      RET (Scall sig svos sargs res pc)
  | Btailcall sig ros args =>
      DO svos <~ hsum_left_optmap (hrs_sreg_get hrs) ros;;
      DO sargs <~ hlist_sreg_get hrs args;;
      RET (Stailcall sig svos sargs)
  | Bbuiltin ef args res pc =>
      DO sargs <~ hbuiltin_args hrs args;;
      RET (Sbuiltin ef sargs res pc)
  | Breturn or => 
      match or with
      | Some r => DO hr <~ hrs_sreg_get hrs r;; RET (Sreturn (Some hr))
      | None => RET (Sreturn None)
      end
  | Bjumptable reg tbl =>
      DO sv <~ hrs_sreg_get hrs reg;;
      RET (Sjumptable sv tbl)
  end.

Lemma hrexec_final_sfv_nofail ctx fi hrs sis:
  WHEN hrexec_final_sfv fi hrs ~> sfv THEN forall
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (SEXEC: sexec_final_sfv fi sis = None),
  False.
Proof.
  destruct fi; simpl; wlp_simplify; inversion RR.
  1,3: simplify_option; repeat econstructor.
  all:
    generalize SEXEC; clear SEXEC; repeat autodestruct;
    try (wlp_exploit hrs_sreg_get_nofail; fail);
    try (wlp_exploit hlist_sreg_get_nofail; fail);
    try (wlp_exploit hsum_left_optmap_nofail; simpl;
         rewrite EQ; auto; fail);
    try (wlp_exploit hbuiltin_args_nofail; fail).
Qed.

Lemma hrexec_final_sfv_correct ctx fi hrs sis:
  WHEN hrexec_final_sfv fi hrs ~> sfv THEN forall sfv'
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrs sis)
  (SFV: sexec_final_sfv fi sis = Some sfv'),
  rfv_refines ctx sfv sfv'.
Proof.
  destruct fi; simpl; wlp_simplify; inv SFV; inversion RR.
  1,3: simplify_option; repeat econstructor.
  1,7: simplify_option; intros SREG; repeat econstructor;
       erewrite H; eauto; fold (eval_osv ctx (Some s));
       rewrite <- SREG; eauto.
  all: simplify_option; intros SREG; repeat econstructor;
       try (eapply H with (sreg:=sis); eauto; autodestruct);
       try (erewrite H0 with (sreg:=sis); eauto).
Qed.

(** ** Symbolic execution of the whole block *)

Fixpoint hrexec_rec ib hrs (k: ristate -> ?? rstate): ?? rstate := 
  match ib with
  | BF fin _ =>
      DO sfv <~ hrexec_final_sfv fin hrs;;
      RET (Rfinal hrs sfv)
  (* basic instructions *)
  | Bnop _ => k hrs
  | Bop op args dst _ =>
      DO next <~ hrs_rsv_set_input dst args (Rop op) hrs;;
      k next
  | Bload trap chunk addr args dst _ =>
      DO next <~ hrs_rsv_set_input dst args (Rload trap chunk addr) hrs;;
      k next
  | Bstore chunk addr args src _ =>
      DO next <~ hrexec_store chunk addr args src hrs;;
      k next
 (* composed instructions *)
  | Bseq ib1 ib2 =>
      hrexec_rec ib1 hrs (fun hrs2 => hrexec_rec ib2 hrs2 k)
  | Bcond cond args ifso ifnot _ =>
      DO res <~ cbranch_expanse hrs cond args;;
      let (cond, vargs) := res in
      DO ifso <~ hrexec_rec ifso hrs k;;
      DO ifnot <~ hrexec_rec ifnot hrs k;;
      RET (Rcond cond vargs ifso ifnot)
  end
  .

Definition hrexec ib hrinit :=
  hrexec_rec ib hrinit (fun _ => RET Rabort).

Local Hint Resolve exec_final_refpreserv: core.
Local Hint Constructors rst_refines: core.

Lemma hrexec_rec_correct1 ctx ib: 
  forall rk k
  (CONTh: forall sis lsis sfv,
    get_soutcome ctx (k sis) = Some (sout lsis sfv) ->
    sis_ok ctx lsis ->
    sis_ok ctx sis)
  (CONT: forall hrs sis lsis sfv st,
    ris_refines ctx hrs sis ->
    k sis = st ->
    get_soutcome ctx (k sis) = Some (sout lsis sfv) ->
    sis_ok ctx lsis ->
    ris_input_init hrs = true ->
    WHEN rk hrs ~> rst THEN
    rst_refines true ctx rst (k sis))
  hrs sis lsis sfv st
  (RR: ris_refines ctx hrs sis)
  (EXEC: sexec_rec ib sis k = st)
  (SOUT: get_soutcome ctx st = Some (sout lsis sfv))
  (SOK: sis_ok ctx lsis)
  (RINIT: ris_input_init hrs = true),
  WHEN hrexec_rec ib hrs rk ~> rst THEN
  rst_refines true ctx rst st.
Proof.
  induction ib; wlp_simplify; simpl in *;
  try (autodestruct; [| inv SOUT; fail ]); inversion RR.
  - (* BF *)
    inv SOUT. apply OK_EQUIV in SOK.
    intros; exploit hrexec_final_sfv_correct; eauto.
  - (* Bop *)
    intros; eapply CONT with (hrs:=exta); eauto.
    + generalize EQ; clear EQ; unfold sexec_op.
      autodestruct; intros. inv EQ0. eapply H; eauto.
      unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
    + wlp_exploit hrs_rsv_set_preserv_rinit.
  - (* Bload *)
    intros; eapply CONT with (hrs:=exta); eauto.
    + generalize EQ; clear EQ; unfold sexec_load.
    autodestruct; intros. inv EQ0. eapply H; eauto.
      unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
    + wlp_exploit hrs_rsv_set_preserv_rinit.
  - (* Bstore *)
    intros; eapply CONT; eauto.
    wlp_exploit hrexec_store_preserv_rinit.
  - (* Bseq *)
    eapply IHib1. 3-8: eauto.
    + simpl. eapply sexec_rec_okpreserv; eauto.
    + intros; eapply IHib2; eauto.
  - (* Bcond *)
    intros. assert (ROK': ris_ok ctx hrs).
    { erewrite <- OK_EQUIV.
      eapply sexec_rec_okpreserv with (ib:=(Bcond cond args ib1 ib2 iinfo)); simpl; eauto.
      rewrite EQ; eauto. }
    exploit (Refcond true ctx (fst exta) cond (snd exta) l exta0 exta1
            (sexec_rec ib1 sis k) (sexec_rec ib2 sis k));
    exploit H; eauto; intros SEVAL; auto.
    all:
      simpl in SOUT; generalize SOUT; clear SOUT;
      simplify_option.
    + intros; eapply IHib1; eauto.
    + intros; eapply IHib2; eauto.
Qed.

Lemma hrexec_correct1 ctx ib sis sfv sinit hrinit
  (SOUT: get_soutcome ctx (sexec ib sinit) = Some (sout sis sfv))
  (SOK: sis_ok ctx sis)
  (RR: ris_refines ctx hrinit sinit)
  (RINIT: ris_input_init hrinit = true):
  WHEN hrexec ib hrinit ~> rst THEN
  rst_refines true ctx rst (sexec ib sinit).
Proof.
  unfold sexec; intros; wlp_simplify.
  eapply hrexec_rec_correct1; eauto; simpl;
  congruence.
Qed.

Lemma hrexec_rec_okpreserv ctx ib: 
  forall k
  (CONT: forall hrs lhrs rfv,
    WHEN k hrs ~> rst THEN
    get_routcome ctx rst = Some (rout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_ok ctx hrs)
  hrs lhrs rfv,
  WHEN hrexec_rec ib hrs k ~> rst THEN forall
  (ROUT: get_routcome ctx rst = Some (rout lhrs rfv))
  (ROK: ris_ok ctx lhrs),
  ris_ok ctx hrs.
Proof.
  induction ib; simpl; try (wlp_simplify; try_simplify_someHyps; fail).
  - (* Bop *)
    wlp_simplify. exploit hrs_ok_op_okpreserv; eauto.
  - (* Bload *)
    destruct trap; wlp_simplify; try_simplify_someHyps;
    exploit hrs_ok_load_okpreserv; eauto.
  - (* Bstore *)
    wlp_simplify; exploit hrs_ok_store_okpreserv; eauto.
  - (* Bcond *)
    wlp_simplify; generalize ROUT; clear ROUT; simplify_option.
Qed.
Local Hint Resolve hrexec_rec_okpreserv: wlp.

Lemma hrexec_rec_correct2 ctx ib: 
  forall rk k
  (CONTh: forall hrs lhrs rfv,
    WHEN rk hrs ~> rst THEN
    get_routcome ctx rst = Some (rout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_ok ctx hrs)
  (CONT: forall hrs sis lhrs rfv,
    ris_refines ctx hrs sis ->
    WHEN rk hrs ~> rst THEN
    get_routcome ctx rst = Some (rout lhrs rfv) ->
    ris_ok ctx lhrs ->
    ris_input_init hrs = false ->
    rst_refines false ctx rst (k sis))
  hrs sis lhrs rfv
  (RR: ris_refines ctx hrs sis),
  WHEN hrexec_rec ib hrs rk ~> rst THEN forall
  (ROUT: get_routcome ctx rst = Some (rout lhrs rfv))
  (ROK: ris_ok ctx lhrs)
  (RINIT: ris_input_init hrs = false),
  rst_refines false ctx rst (sexec_rec ib sis k).
Proof.
  induction ib; simpl; intros; wlp_simplify; eauto.
  - (* BF *)
    inv ROUT. autodestruct; intros.
    exploit hrexec_final_sfv_correct; eauto.
    exploit hrexec_final_sfv_nofail; eauto; contradiction.
  - (* Bnop *) eapply CONT; eauto.
  - (* Bop *)
    unfold sexec_op.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
      * wlp_exploit hrs_rsv_set_preserv_rinit.
    + wlp_exploit hrs_rsv_set_input_lmap_nofail.
      exploit hrs_ok_op_okpreserv; eauto.
      rewrite <- lmap_sv_input_subst; auto.
  - (* Bload *)
    unfold sexec_load.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        unfold root_sapply. rewrite <- lmap_sv_input_subst, EQ. reflexivity.
      * wlp_exploit hrs_rsv_set_preserv_rinit.
    + wlp_exploit hrs_rsv_set_input_lmap_nofail.
      exploit hrs_ok_load_okpreserv; eauto.
      rewrite <- lmap_sv_input_subst; auto.
  - (* Bstore *)
    unfold sexec_store in *.
    repeat autodestruct.
    + intros; eapply CONT; eauto.
      * eapply H; eauto.
        rewrite EQ, EQ0. reflexivity.
      * wlp_exploit hrexec_store_preserv_rinit.
    + wlp_exploit hrexec_store_nofail.
      exploit hrs_ok_store_okpreserv; eauto.
    + wlp_exploit hrexec_store_lmap_nofail.
      exploit hrs_ok_store_okpreserv; eauto.
  - (* Bseq *)
    eapply IHib1. 3-7: eauto.
    + simpl; eapply hrexec_rec_okpreserv; eauto.
    + intros; eapply IHib2; eauto.
  - (* Bcond *)
    autodestruct; [ intros | wlp_exploit cbranch_expanse_lmap_nofail;
        generalize H1; clear H1; simplify_option ].
    assert (ROK': ris_ok ctx hrs).
    { simpl in ROUT; generalize ROUT; simplify_option. }
    exploit (Refcond false ctx (fst exta) cond (snd exta) l exta0 exta1
            (sexec_rec ib1 sis k) (sexec_rec ib2 sis k));
    exploit H; eauto; intros SEVAL; auto.
    all:
      simpl in ROUT; generalize ROUT; clear ROUT;
      simplify_option.
    + intros; eapply IHib1; eauto.
    + intros; eapply IHib2; eauto.
    Unshelve. all: auto.
Qed.

Lemma hrexec_correct2 ctx ib hrs rfv sinit hrinit:
  WHEN hrexec ib hrinit ~> rst THEN forall
  (ROUT: get_routcome ctx rst = Some (rout hrs rfv))
  (ROK: ris_ok ctx hrs)
  (RR: ris_refines ctx hrinit sinit)
  (RINIT: ris_input_init hrinit = false),
  rst_refines false ctx rst (sexec ib sinit).
Proof.
  unfold hrexec; intros; wlp_simplify.
  eapply hrexec_rec_correct2; eauto; simpl;
  wlp_simplify; congruence.
Qed.

Global Opaque hrexec.

Fixpoint exec_seq_imp (hrs hrs_old: ristate) (l: list (reg*ival)): ?? ristate :=
  match l with
  | nil => RET hrs
  | (r,iv)::l =>
      DO hrs' <~ hrs_ival_set hrs hrs_old r iv;;
      exec_seq_imp hrs' hrs_old l
  end.

Lemma exec_seq_imp_preserv_rinit l: forall hrs hrs_old,
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN
  hrs.(ris_input_init) = hrs'.(ris_input_init).
Proof.
  induction l; wlp_simplify.
  inv H. exploit hrs_ival_set_preserv_rinit; eauto.
Qed.

Lemma exec_seq_imp_preserv_smem l: forall hrs hrs_old,
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN
  hrs.(ris_smem) = hrs'.(ris_smem).
Proof.
  induction l; wlp_simplify.
  rewrite <- H. exploit hrs_ival_set_preserv_smem; eauto.
Qed.

Lemma exec_seq_imp_preserv_rok l: forall ctx hrs hrs_old
  (ROK: ris_ok ctx hrs),
  WHEN exec_seq_imp hrs hrs_old l ~> hrs' THEN forall
  (INCL: incl (ok_rsval hrs') (ok_rsval hrs)),
  ris_ok ctx hrs'.
Proof.
  induction l; wlp_simplify.
  inv ROK; econstructor; eauto.
  wlp_exploit exec_seq_imp_preserv_smem;
  wlp_exploit hrs_ival_set_preserv_smem; intros.
  rewrite <- H, <- H0; auto.
Qed.

Lemma exec_seq_imp_preserv_sim_smem lseq: forall (hrs hrs_old: ristate),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN forall
  (SIM: si_mode hrs = true)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old)),
  si_mode hrs' = true /\ (ris_smem hrs) = (ris_smem hrs').
Proof.
  induction lseq; wlp_simplify;
  destruct H as [SIM' MEM_EQ']; auto.
  1,3: exploit (hrs_ival_set_preserv_sim hrs hrs_old a0); eauto.
  all:
    exploit (hrs_ival_set_preserv_smem hrs hrs_old a0); eauto; intros MEM_EQ_OUT;
    rewrite <- MEM_EQ_OUT || rewrite <- MEM_EQ'; assumption.
Qed.

(* TODO move? *)
Lemma si_ok_hd lseq: forall ctx r sv (si: fpasv)
  (SIOK: si_ok (exec_seq lseq (si_set r sv si)) ctx),
  si_ok (si_set r sv si) ctx.
Proof.
  induction lseq; simpl; auto; intros until si.
  autodestruct; intros; subst.
  apply IHlseq in SIOK.
  intros sv' HIN; eapply SIOK.
  unfold si_set, si_apply; simpl; auto.
Qed.

Lemma exec_seq_imp_incl lseq: forall (hrs hrs_old: ristate),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN
  incl (ok_rsval hrs) (ok_rsval hrs').
Proof.
  induction lseq; wlp_simplify.
  - apply incl_refl.
  - apply hrs_ival_set_incl in Hexta as INCL; auto.
    eapply incl_tran with (l:=(ok_rsval hrs)); eauto.
Qed.

Lemma exec_seq_imp_incl_rev lseq: forall (hrs hrs_old: ristate),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN forall
  (SIM: si_mode hrs = true),
  incl (ok_rsval hrs') (ok_rsval hrs).
Proof.
  induction lseq; wlp_simplify.
  - apply incl_refl.
  - apply hrs_ival_set_incl_rev in Hexta as INCL; auto.
    eapply incl_tran with (l:=(ok_rsval exta0)); eauto.
    exploit hrs_ival_set_preserv_sim; eauto.
Qed.

Lemma exec_seq_imp_in lseq: forall (hrs: ristate),
  WHEN exec_seq_imp hrs ris_empty lseq ~> hrs' THEN forall ctx sv si
  (HIND: In sv (ok_rsval hrs) ->
         exists sv',
           sval_equiv ctx sv sv'
           /\ In sv' (fpa_ok si))
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = fSinit)
  (SIOK: si_ok (exec_seq lseq si) ctx)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r))
  (HIN: In sv (ok_rsval hrs')),
  exists sv',
    sval_equiv ctx sv sv'
    /\ In sv' (fpa_ok (exec_seq lseq si)).
Proof.
  induction lseq; wlp_simplify.
  eapply hrs_ival_set_preserv_sim in Hexta as SIMEQ; eauto.
  eapply hrs_ival_set_preserv_smem in Hexta as MEM_EQ'; eauto.
  eapply si_ok_hd in SIOK as SIOK_SET.
  eapply hrs_ival_set_target_reg_subst in Hexta as REG_SUBST_SET; eauto.
  eapply H; eauto; [| rewrite <- MEM_EQ'; assumption ].
  eapply hrs_ival_set_in; eauto.
Qed.

Lemma exec_seq_imp_in' lseq: forall (hrs hrs_old: ristate),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN forall ctx sv (si: fpasv) sis
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (HIND: In sv (ok_rsval hrs) ->
         exists sv',
         sval_equiv ctx sv (sv_subst (sis_smem sis) sis sv')
         /\ In sv' (fpa_ok si))
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = ris_smem hrs_old)
  (SIOK: In sv (fpa_ok (exec_seq lseq si)) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (HIN: In sv (ok_rsval hrs')),
  exists sv',
    sval_equiv ctx sv (sv_subst (sis_smem sis) sis sv')
    /\ In sv' (fpa_ok (exec_seq lseq si)).
Proof.
  induction lseq; wlp_simplify.
  eapply hrs_ival_set_preserv_sim in Hexta as SIMEQ; eauto.
  eapply hrs_ival_set_preserv_smem in Hexta as MEM_EQ'; eauto.
  (* TODO introduce si_ok_subst
  eapply si_ok_hd in SIOK as SIOK_SET.
  eapply H; eauto.
  eapply hrs_ival_set_in'; eauto.
     admit.*)
Admitted.

Lemma exec_seq_imp_si_ok lseq: forall (hrs: ristate),
  WHEN exec_seq_imp hrs ris_empty lseq ~> hrs' THEN forall ctx (si: fpasv)
  (SIM: si_mode hrs = false)
  (MEM_EQ: ris_smem hrs = fSinit)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (ext si r))
  (SIOK: si_ok si ctx)
  (OK_RREG: forall sv, In sv (ok_rsval hrs') -> eval_sval ctx sv <> None),
  si_ok (exec_seq lseq si) ctx.
Proof.
  induction lseq; wlp_simplify.
  eapply hrs_ival_set_preserv_sim in Hexta as SIMEQ; eauto.
  eapply hrs_ival_set_preserv_smem in Hexta as MEM_EQ'; eauto.
  eapply exec_seq_imp_incl in Hexta0 as INCL; eauto.
  eapply hrs_ival_set_target_reg_subst in Hexta as REG_SUBST_SET; eauto.
  eapply H; eauto;
  [ rewrite <- MEM_EQ'; assumption | intros; eapply REG_SUBST_SET; eauto |].
  all: eapply hrs_ival_set_si_ok; eauto.
Qed.

Lemma exec_seq_imp_tr_sis_ok lseq: forall ctx (hrs hrs_old: ristate) (sis: sistate) (si: fpasv)
  (SOK: sis_ok ctx sis)
  (ROK: ris_ok ctx hrs)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (SIM: si_mode hrs = true)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN
  tr_sis_ok ctx sis (exec_seq lseq si).
Proof.
  induction lseq; wlp_simplify.
  - unfold tr_sis_ok. eauto.
  - exploit (hrs_ival_set_preserv_rok ctx hrs hrs_old a0); eauto; intros ROK_OUT.
    exploit (hrs_ival_set_preserv_sim hrs hrs_old a0); eauto; intros SIM_OUT.
    exploit (hrs_ival_set_preserv_smem hrs hrs_old a0); eauto; intros MEM_EQ_OUT.
    eapply (IHlseq ctx exta hrs_old sis (si_set a0 (iv_subst (ext si) b) si)); eauto.
    + rewrite <- MEM_EQ_OUT; assumption.
    + intros; exploit hrs_ival_set_sv_subst; eauto.
    + eapply hrs_ival_set_tr_sis_ok; eauto.
Qed.

Lemma exec_seq_imp_sv_subst lseq: forall ctx (hrs hrs_old: ristate) sis (si: fpasv) r
  (SOK: sis_ok ctx sis)
  (ROK: ris_ok ctx hrs)
  (ROK_OLD: ris_ok ctx hrs_old)
  (RR_OLD: ris_refines ctx hrs_old sis)
  (MEM_EQ: (ris_smem hrs) = (ris_smem hrs_old))
  (REG_SUBST: forall r, eval_osv ctx (hrs r) =
    eval_sval ctx (sv_subst (sis_smem sis) sis (ext si r)))
  (OK_SUBST: forall sv, In sv (fpa_ok si) ->
    eval_sval ctx (sv_subst (sis_smem sis) sis sv) <> None)
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true),
  WHEN exec_seq_imp hrs hrs_old lseq ~> hrs' THEN
  eval_osv ctx (hrs' r) = eval_sval ctx (sv_subst (sis_smem sis) sis (ext (exec_seq lseq si) r)).
Proof.
  induction lseq; simpl; wlp_simplify.
  inversion RR_OLD.
  exploit (hrs_ival_set_preserv_rok ctx hrs hrs_old a0); eauto; intros ROK_OUT.
  exploit (hrs_ival_set_preserv_rinit hrs hrs_old a0); eauto; intros RINIT_OUT.
  exploit (hrs_ival_set_preserv_sim hrs hrs_old a0); eauto; intros SIM_OUT.
  exploit (hrs_ival_set_preserv_smem hrs hrs_old a0); eauto; intros MEM_EQ_OUT.
  eapply (IHlseq ctx exta hrs_old); eauto.
  - rewrite <- MEM_EQ_OUT; assumption.
  - clear r; intros r.
    eapply hrs_ival_set_sv_subst; eauto.
  - eapply hrs_ival_set_tr_sis_ok; eauto.
Qed.

Lemma exec_seq_imp_sv_subst_empty lseq: forall (hrs: ristate),
  WHEN exec_seq_imp hrs ris_empty lseq ~> hrs' THEN forall ctx (si: fpasv) r
  (SIM: si_mode hrs = false)
  (MEM_EQ: (ris_smem hrs) = fSinit)
  (REG_SUBST: forall r, eval_osv ctx (hrs r) = eval_sval ctx (ext si r))
  (*(OK_SUBST: forall sv, In sv (fpa_ok si) -> eval_sval ctx sv <> None)*)
  (OK_RREG: forall sv, In sv (ok_rsval hrs') -> eval_sval ctx sv <> None)
  (SIOK: si_ok si ctx)
  (RINIT: ris_input_init hrs = true),
  eval_osv ctx (hrs' r) =
  eval_sval ctx (sv_subst (sis_smem sis_empty) sis_empty (ext (exec_seq lseq si) r)).
Proof.
  induction lseq; simpl; wlp_simplify.
  - autorewrite with special; auto.
  - exploit (hrs_ival_set_preserv_rinit hrs ris_empty a0); eauto; intros RINIT_OUT.
    exploit (hrs_ival_set_preserv_smem hrs ris_empty a0); eauto; intros MEM_EQ_OUT.
    exploit (hrs_ival_set_preserv_sim hrs ris_empty a0); eauto; intros SIM_OUT.
    eapply exec_seq_imp_incl in Hexta0 as INCL; eauto.
    eapply H; eauto.
    1: rewrite <- MEM_EQ_OUT; assumption.
    clear r; intros r; eapply hrs_ival_set_target_reg_subst; eauto.
    all: eapply hrs_ival_set_si_ok; eauto.
Qed.

(** ** Building a tree from the compact invariants representation, only on live variables *)
  
Fixpoint build_alive_imp (loutputs: list reg) (hrs: ristate): ?? (PTree.t sval) :=
  match loutputs with
  | nil => RET (PTree.empty sval)
  | r :: tl =>
      DO sreg <~ build_alive_imp tl hrs;;
      DO hsv <~ hrs_sreg_get hrs r;;
      RET (PTree.set r hsv sreg)
  end.

(* TODO remove?
Lemma build_alive_imp_empty: forall b hrs
  (HRS: hrs = {| ris_smem:=fSinit; ris_input_init:=b; ok_rsval:=[]; ris_sreg:=PTree.empty _ |}),
  WHEN build_alive_imp [] hrs ~> sreg THEN
  sreg = PTree.empty _.
Proof.
  simpl; wlp_simplify.
Qed.

Lemma build_alive_imp_alive_eq_empty l: forall hrs
  (HRS: hrs = {| ris_smem:=fSinit; ris_input_init:=true; ok_rsval:=[]; ris_sreg:=PTree.empty _ |}),
  WHEN build_alive_imp l hrs ~> sreg THEN forall r,
  (ris_sreg_ok_set hrs sreg) r = None <->
  (build_alive (ext si_empty) l)!r = None.
Proof.
  induction l; simpl; wlp_simplify;
  unfold si_apply, ris_sreg_ok_set, ris_sreg_get in *; simpl in *;
  destruct (Pos.eq_dec a r); subst.
  1,3: rewrite PTree.gss in *; congruence.
  all: rewrite PTree.gso, H in *; auto.
Qed.
 *)

Lemma build_alive_imp_nofail loutputs sreg_subst: forall hrs r sv,
  WHEN build_alive_imp loutputs hrs ~> sreg THEN forall
  (BA: (sreg ! r = Some sv
       /\ (build_alive sreg_subst loutputs) ! r = None)
    \/ (sreg ! r = None
       /\ (build_alive sreg_subst loutputs) ! r = Some sv)),
  False.
Proof.
  induction loutputs; wlp_simplify.
  1,2: rewrite PTree.gEmpty in *; congruence.
  all:
    destruct (Pos.eq_dec a r); subst;
    try (try_simplify_someHyps; rewrite PTree.gss in *; congruence);
    try (try_simplify_someHyps; rewrite PTree.gso in *; eauto).
Qed.

Lemma build_alive_imp_sv_subst loutputs: forall hrs,
  WHEN build_alive_imp loutputs hrs ~> hrs' THEN forall ctx sis r sv1 sv2 lseq
  (GETR: hrs'!r = sv1)
  (REG_SUBST: eval_osv ctx (hrs r) = eval_sval ctx (sv_subst (sis_smem sis) sis (ext (exec_seq lseq si_empty) r)))
  (BA: (build_alive (ext (exec_seq lseq si_empty)) loutputs)!r = Some sv2),
  eval_osv ctx (hrs'!r) = eval_sval ctx (sv_subst (sis_smem sis) sis sv2).
Proof.
  induction loutputs; wlp_simplify.
  - rewrite PTree.gEmpty in BA; congruence.
  - 
    destruct (Pos.eq_dec a r); subst.
    + rewrite PTree.gss in *; inv BA.
      rewrite <- REG_SUBST, <- H0; auto.
    + rewrite PTree.gso in *; auto.
      eapply IHloutputs; eauto.
Qed.

Lemma build_alive_imp_alive_eq lseq loutputs: forall (hrs: ristate) r,
  WHEN build_alive_imp loutputs hrs ~> hsreg THEN
  hsreg!r = None <-> (build_alive (ext (exec_seq lseq si_empty)) loutputs)!r = None.
Proof.
  induction loutputs; wlp_simplify;
  destruct (Pos.eq_dec a r); subst; intros.
  1,3: rewrite PTree.gss in *; congruence.
  all: rewrite PTree.gso in *; auto.
Qed.

(* TODO remove?
Lemma build_alive_imp_reg_eq l: forall hrs,
  WHEN build_alive_imp l hrs ~> sreg THEN
  forall ctx sis, ris_ok ctx hrs -> ris_refines ctx hrs sis ->
  ris_input_init hrs = true -> forall r, 
  eval_osv ctx sreg!r = eval_osv ctx ((build_alive (ext sis) l)!r).
Proof.
  induction l; simpl; wlp_simplify;
  unfold si_apply in *; inversion H2.
  destruct (Pos.eq_dec a r); subst.
  - rewrite !PTree.gss; unfold eval_osv.
    erewrite H0; eauto. unfold ris_sreg_get, ext.
    destruct (hrs.(ris_sreg)!r) eqn:HRSR, (sis r) eqn:SISR.
    1,3:
      specialize REG_EQ with r;
      unfold ris_sreg_get in REG_EQ;
      rewrite HRSR, SISR in REG_EQ;
      simpl in *; auto.
    + rewrite <- ALIVE_EQ in SISR; eauto;
      unfold ris_sreg_get in *; try_simplify_someHyps.
    + rewrite H3; auto.
  - rewrite !PTree.gso; auto.
Qed.

Lemma build_alive_imp_notin l: forall hrs r,
  WHEN build_alive_imp l hrs ~> sreg THEN
  ris_input_init hrs = true ->
  sreg ! r = None ->
  ~In r l.
Proof.
  induction l; simpl; wlp_simplify.
  - subst; rewrite PTree.gss in H2; inv H2.
  - destruct (Pos.eq_dec a r); subst.
    + rewrite PTree.gss in H2; inv H2.
    + rewrite PTree.gso in H2; auto.
      apply H3 in H2; auto.
Qed.
 *)

Global Opaque build_alive_imp.

(** ** Verifying that the input state has [ris_input_init] set to [true] *)

Definition chk_input_init hrs: ?? unit :=
  if ris_input_init hrs then RET tt else FAILWITH "chk_input_init: input_init is false".

Definition chk_si_mode hrs: ?? unit :=
  if si_mode hrs then RET tt else FAILWITH "chk_si_mode: si_mode is false".

Lemma chk_si_mode_correct hrs:
  WHEN chk_si_mode hrs ~> _ THEN
  si_mode hrs = true.
Proof. wlp_simplify. Qed.
Global Opaque chk_si_mode.
Hint Resolve chk_si_mode_correct: wlp.

(** ** Combining trees of invariant (union) for jumptables *)

Definition most_defined_sv_imp (sv1 sv2: sval): ?? sval :=
  DO b <~ phys_eq sv1 sv2;;
  if b then RET sv1
  else FAILWITH "most_defined_sv_imp: no most defined symbolic value".

Lemma most_defined_sv_imp_determ: forall sv1 sv2,
  WHEN most_defined_sv_imp sv1 sv2 ~> sv3 THEN
  WHEN most_defined_sv_imp sv1 sv2 ~> sv3' THEN
  sv3 = sv3'.
Proof.
  unfold most_defined_sv_imp; wlp_simplify.
Qed.
Hint Resolve most_defined_sv_imp_determ: core.

Lemma most_defined_sv_imp_eq_and: forall a1 a2 : sval,
  WHEN PTree.f_imp_mostdef most_defined_sv_imp (Some a1) (Some a2) ~> oa
  THEN Some a1 = oa /\ Some a2 = oa.
Proof.
  wlp_simplify.
Qed.
Hint Resolve most_defined_sv_imp_eq_and: core.

Definition tr_hrs_single (hrs: ristate) (csi: csasv): ?? ristate :=
  DO hrs' <~ exec_seq_imp hrs hrs csi.(aseq);;
  DO sreg <~ build_alive_imp (Regset.elements csi.(outputs)) hrs';;
  RET (ris_sreg_set hrs' sreg).

Definition tr_sreg_union (sreg1 sreg2: PTree.t sval): ?? PTree.t sval :=
  PTree.combine_imp_mostdef most_defined_sv_imp sreg1 sreg2.

(** ** Updating an hashed refined state by applying the invariant
       NOTE that unlike in theory, here we use the same function for
       every final value.
*)

Fixpoint tr_hrs_rec (hrs: ristate) (lcsi: list csasv) {struct lcsi}: ?? ristate :=
  match lcsi with
  | nil => DO hrs' <~ tr_hrs_single hrs csi_empty;; RET (ris_input_false hrs')
  | csi :: nil => DO hrs' <~ tr_hrs_single hrs csi;; RET (ris_input_false hrs')
  | csi :: lcsi' =>
      DO hrs_r <~ tr_hrs_rec hrs lcsi';;
      DO hrs_l <~ tr_hrs_single hrs csi;;
      DO sreg <~ tr_sreg_union (hrs_l.(ris_sreg)) (hrs_r.(ris_sreg));;
      let ok_rsval_u := hrs_l.(ok_rsval) ++ hrs_r.(ok_rsval) in
      RET (ris_sreg_ok_set hrs_r sreg ok_rsval_u)
  end.

Definition tr_hrs (hrs: ristate) (lcsi: list csasv): ?? ristate :=
  DO _ <~ chk_input_init hrs;;
  DO _ <~ chk_si_mode hrs;;
  DO hrs' <~ tr_hrs_rec hrs lcsi;;
  RET hrs'.

Lemma si_dont_trap_input csi: forall ctx r sv,
  aseq csi = [] ->
  csi r = Some sv ->
  eval_sval ctx sv <> None.
Proof.
  intros; exploit csi_alive_get; eauto.
  rewrite H; simpl.
  unfold ext; rewrite si_gempty. intros; subst; simpl; congruence.
Qed.
Hint Resolve si_dont_trap_input: core.

(*
Lemma initial_states_sok_rok csix:
  WHEN exec_seq_imp ris_empty ris_empty (aseq csix) ~> hrs THEN
  forall ctx sis ris sreg_sis sreg_ris P rinit
  (SIS: sis = {| sis_pre := conv_csix_ok csix;
                 sis_sreg := sreg_sis;
                 sis_smem := fSinit;
                 sis_pre_preserved := P |})
  (RIS: ris = {| ris_smem := fSinit;
                 ris_input_init := rinit;
                 si_mode := false;
                 ok_rsval := ok_rsval hrs;
                 ris_sreg := sreg_ris |}),
  sis_ok ctx sis -> ris_ok ctx ris.
Proof.
  unfold ris_sreg_ok_set, ris_empty; wlp_simplify; inv H.
  constructor; simpl in *; auto.
  intros sv HIN; wlp_exploit exec_seq_imp_in.
  - instantiate (1:=si_empty); unfold ext, si_empty; simpl; auto.
  - apply OK_PRE.
  - intros (sv' & ESVEQ & HIN_SI). rewrite ESVEQ. eapply OK_PRE; unfold siof; simpl; eauto.
Qed.
 *)

(* TODO 
Lemma tr_hrs_target_correct: forall ctx (csi: csasv),
  WHEN tr_hrs_single ris_empty csi ~> hrs' THEN
  ris_refines ctx (ris_si_mode_false (ris_input_false hrs')) (sis_target csi).
Proof.
  unfold tr_hrs_single, ris_si_mode_false, ris_input_false, ris_empty, sis_target;
  intros; simpl; wlp_simplify.
  eapply exec_seq_imp_preserv_smem in Hexta as SMEM; eauto.
  simpl in SMEM; rewrite <- SMEM.
  constructor; simpl in *; auto.
  - split; intros OK; [ eapply initial_states_sok_rok; eauto | inv OK ].
    assert (SIOK: si_ok csi ctx).
    { eapply exec_seq_imp_si_ok; eauto.
      intros sv; unfold si_empty; simpl; contradiction. }
    constructor; auto. apply si_ok_sreg; auto.
  - intros; unfold siof, si_apply, ris_sreg_get; simpl.
    replace (SOME sv <- exta0 ! r IN Some sv) with (exta0 ! r) by autodestruct.
    eapply build_alive_imp_alive_eq; eauto.
  - intros ROK r; inv ROK; simpl in *; unfold siof, si_apply, ris_sreg_get; simpl.
    replace (SOME sv <- exta0 ! r IN Some sv) with (exta0 ! r) by autodestruct.
    unfold eval_osv; repeat autodestruct.
    2,3: wlp_exploit build_alive_imp_nofail.
    exploit (exec_seq_imp_sv_subst_empty (aseq csi) ris_empty); eauto;
    try instantiate (1:=si_empty); try (auto; intros sv; unfold si_empty; simpl; contradiction).
    intros HSUBST_EMPTY BA_OUT GETR.
    exploit build_alive_imp_sv_subst; eauto.
    unfold eval_osv. rewrite GETR; autorewrite with special using auto.
   Qed.*)

Lemma sis_ris_source_ok_equiv_H ctx (csix: invariants):
  WHEN exec_seq_imp ris_empty ris_empty (aseq (history csix)) ~> hrsH THEN forall
  (RINIT: ris_input_init hrsH = true)
  (MEM_EQ: ris_smem hrsH = fSinit),
  sis_ok ctx (sis_source {| history := history csix; glue := csi_empty |})
  <-> ris_ok ctx hrsH.
Proof.
  unfold ris_empty; wlp_simplify; inv H.
  - constructor; [ rewrite MEM_EQ |]; auto. intros sv HIN.
    wlp_exploit exec_seq_imp_in; eauto with special.
    + apply OK_PRE.
    + unfold ext, si_empty; simpl; auto.
    + intros (sv' & ESVEQ & HIN_SI). rewrite ESVEQ. eapply OK_PRE; unfold siof; simpl; eauto.
  - assert (SIOK: si_ok (history csix) ctx).
    { eapply exec_seq_imp_si_ok; eauto.
      intros sv; unfold si_empty; simpl; contradiction. }
    repeat constructor; auto; simpl; try congruence.
    intros r sv HINV; inv HINV. unfold ext; autodestruct; simpl; try congruence.
    apply si_ok_sreg in SIOK; eauto.
Qed.

(*
Lemma ris_sis_source_refines_HG_test ctx (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN
  WHEN tr_hrs_single hrsH (glue csix) ~> hrsHG THEN
  ris_refines ctx hrsH (sis_source csix)
  /\ ris_input_init hrsH = true.
Proof.
  unfold ris_empty; wlp_simplify;
  eapply exec_seq_imp_preserv_rinit in Hexta as RINIT; simpl in RINIT; auto.
  eapply exec_seq_imp_preserv_smem in Hexta as MEM_EQ.
  constructor; auto.
  - split; intros OK; inv OK; simpl in *.
    + destruct OK_PRE as (OK_H & OK_G).
      constructor; unfold ris_sreg_set; simpl; [ rewrite <- MEM_EQ; simpl; congruence |].
      intros sv HIN.
 *)
Lemma ris_sis_source_refines_H ctx (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN
  ris_refines ctx hrsH (sis_source {| history := history csix; glue := csi_empty |})
  /\ ris_input_init hrsH = true.
Proof.
  unfold ris_empty; wlp_simplify;
  eapply exec_seq_imp_preserv_rinit in Hexta as RINIT; simpl in RINIT; auto.
  eapply exec_seq_imp_preserv_smem in Hexta as MEM_EQ.
  constructor; simpl in *; auto.
  - eapply sis_ris_source_ok_equiv_H in Hexta. rewrite Hexta; auto.
    unfold ris_sreg_set; split; intros ROK; inv ROK; constructor; simpl in *; auto.
  - rewrite <- MEM_EQ; simpl; congruence.
  - intros; unfold siof, si_apply, ris_sreg_get; simpl.
    rewrite <- RINIT. split; repeat autodestruct.
  - intros ROK r; inv ROK; simpl in *; unfold siof, si_apply, ris_sreg_get, ext; simpl.
    rewrite <- RINIT. repeat autodestruct.
    2,3: wlp_exploit build_alive_imp_nofail.
    exploit (exec_seq_imp_sv_subst_empty (aseq (history csix)) ris_empty); eauto;
    try instantiate (1:=si_empty); try (auto; intros sv; unfold si_empty; simpl; contradiction).
    intros HSUBST_EMPTY BA_OUT GETR.
    exploit build_alive_imp_sv_subst; eauto.
    unfold eval_osv. rewrite GETR; autorewrite with special using auto. 
Qed.

Lemma ris_sis_source_in_H ctx (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN forall sv,
  In sv (ok_rsval hrsH) ->
  conv_csix_ok csix ctx ->
  exists sv',
    sval_equiv ctx sv sv'
    /\ In sv' (fpa_ok (history csix)).
Proof.
  unfold ris_empty; wlp_simplify.
  eapply exec_seq_imp_in; eauto with special.
  apply H0.
Qed.

(*
Lemma ris_sis_source_reg_H ctx (csix: invariants):
  WHEN tr_hrs_single ris_empty (history csix) ~> hrsH THEN forall r,
  ris_ok ctx hrsH ->
  ris_input_init hrsH = true ->
  eval_osv ctx (hrsH r) = eval_sval ctx (ext (exec_seq (aseq (history csix)) si_empty) r).
Proof.
  unfold ris_empty; wlp_simplify.
  inv H; simpl in *.
  exploit exec_seq_imp_sv_subst_empty; eauto.
  - instantiate (1:=si_empty); simpl; auto.
  - unfold si_empty; intros sv; simpl; contradiction.
  - autorewrite with special; intros REG_SUBST.
    unfold ris_sreg_set, ris_sreg_get in *; simpl in *; eauto.
    rewrite H0; autodestruct; intros;
    destruct ((build_alive (ext (exec_seq (aseq (history csix)) si_empty))
      (Regset.elements (outputs (history csix)))) ! r) eqn:BA.
    2,3: wlp_exploit build_alive_imp_nofail.
    + exploit build_alive_imp_sv_subst; eauto.
      * instantiate (1:=sis_empty); autorewrite with special using eauto.
      * rewrite <- EQ. eauto.
        wlp_exploit build_alive_imp_nofail; intuition.
  unfold ris_sreg_set, ris_sreg_get; simpl.
  rewrite H0; autodestruct.
  2: { intros GETR.
      apply build_alive_In.
  rewrite H0. repeat autodestruct.
  - 
    2,3: wlp_exploit build_alive_imp_nofail.
    exploit (exec_seq_imp_sv_subst_empty (aseq (history csix)) ris_empty); eauto;
    try instantiate (1:=si_empty); try (auto; intros sv; unfold si_empty; simpl; contradiction).
    intros HSUBST_EMPTY BA_OUT GETR.
    exploit build_alive_imp_sv_subst; eauto.
    unfold eval_osv. rewrite GETR; autorewrite with special using auto. 

Admitted.
 *)

Lemma sis_ok_sis_source_only_H ctx csix:
  sis_ok ctx (sis_source csix) ->
  sis_ok ctx (sis_source {| history := history csix; glue := csi_empty |}).
Proof.
  unfold sis_source; intros SOK; inv SOK; constructor; simpl in *; auto.
  destruct OK_PRE as (SIOK_H & SIOK_G); constructor; simpl; auto.
Qed.

(* TODO move this *)
Lemma sv_subst_ext_equiv sv: forall sm sis,
  sv_subst sm (fun r => Some (ext sis r)) sv = sv_subst sm sis sv.
Proof.
  induction sv using sval_mut
  with (P0 := fun lsv => forall sm sis, lsv_subst sm (fun r => Some (ext sis r)) lsv =
          lsv_subst sm sis lsv)
       (P1 := fun sm => forall sm0 sis, sm_subst sm0 (fun r => Some (ext sis r)) sm =
          sm_subst sm0 sis sm); simpl; auto.
  all: intros; rewrite IHsv; try rewrite IHsv0; try rewrite IHsv1; auto.
Qed.

Lemma ris_sis_source_refines_G ctx (csix: invariants) hrsH:
  WHEN tr_hrs_single hrsH (glue csix) ~> hrsHG THEN forall
  (*(ROK: ris_ok ctx hrsH)*)
  (RR: ris_refines ctx hrsH (sis_source {| history := history csix; glue := csi_empty |}))
  (RINIT: ris_input_init hrsH = true)
  (MEM_EQ: ris_smem hrsH = fSinit)
  (SIM: si_mode hrsH = false),
  (*(HIND: forall sv, In sv (ok_rsval hrsH) ->*)
    (*exists sv' : sval,*)
    (*sval_equiv ctx sv sv' /\ In sv' (fpa_ok (history csix))),*)
  ris_refines ctx (ris_sreg_set hrsHG (ris_sreg hrsH)) (sis_source csix)
  /\ ris_input_init hrsHG = true.
Proof.
  wlp_simplify;
  eapply exec_seq_imp_preserv_rinit in Hexta as RINIT'; simpl in RINIT'; auto.
  2: rewrite <- RINIT'; assumption.
  eapply exec_seq_imp_preserv_smem in Hexta as MEM_EQ'.
  inversion RR.
  constructor; simpl in *; auto.
  - split; intros OK; inversion OK.
    + apply sis_ok_sis_source_only_H in OK as SOK_H. apply OK_EQUIV in SOK_H as ROK.
      constructor; simpl in *; [ rewrite <- MEM_EQ', MEM_EQ |]; auto. intros sv HIN.
      destruct OK_PRE as (SIOK_H & SIOK_G).
      destruct (in_dec sveq_dec sv (ok_rsval hrsH)); [ inv ROK; eauto |].
      wlp_exploit exec_seq_imp_in'.
      * simpl; rewrite <- sv_subst_ext_equiv; apply SIOK_G.
      * simpl. intros (sv' & ESVEQ & HIN'); rewrite ESVEQ; eauto.
Admitted.

(** Grouping together properties about the consistency of invariants application. *)
Record tr_hrs_coherent ctx (hrs: ristate) (sis: sistate) (si: fpasv) : Prop := {
  ALIVE: forall r : positive, hrs r = None -> si r = None;
  REG: forall r sv1 sv2, hrs r = Some sv1 -> si r = Some sv2 ->
       eval_sval ctx sv1 = eval_sval ctx (sv_subst (sis_smem sis) sis sv2);
  TRSOK: tr_sis_ok ctx sis si;
  RR: ris_refines ctx hrs (tr_sis sis si) }.

Theorem tr_hrs_single_correct ctx hrs sis csi
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (SOK: sis_ok ctx sis)
  (RR: ris_refines ctx hrs sis)
  :WHEN tr_hrs_single hrs csi ~> hrs' THEN
  tr_hrs_coherent ctx (ris_input_false hrs') sis csi.
Proof.
  wlp_simplify; inversion SOK; inversion RR; subst.
  apply OK_EQUIV in SOK as ROK. unfold ris_input_false, ris_sreg_set.
  assert (TRSOK: tr_sis_ok ctx sis csi) by (eapply exec_seq_imp_tr_sis_ok; eauto).
  econstructor; simpl; auto.
  - unfold ris_sreg_get, si_apply; simpl.
    intros r; autodestruct; intros GETR _.
    exploit build_alive_imp_alive_eq; intuition eauto.
  - unfold ris_sreg_get, si_apply; simpl; intros r sv1 sv2; autodestruct; intros.
    inv H; fold (eval_osv ctx (Some sv1)). rewrite <- EQ.
    exploit exec_seq_imp_sv_subst; eauto.
    intros HSUBST_EMPTY.
    eapply build_alive_imp_sv_subst; eauto.
  - exploit exec_seq_imp_preserv_sim_smem; eauto; intros (SIM_OUT & MEM_EQ_OUT).
    constructor.
    + set (hrs' := {| ris_smem := exta;
                      ris_input_init := false;
                      si_mode := si_mode exta;
                      ok_rsval := ok_rsval exta;
                      ris_sreg := exta0 |}).
      apply exec_seq_imp_incl_rev in Hexta as INCL; auto.
      apply INCL in SIM; inv ROK.
      assert(OK_TR_HRS: ris_ok ctx hrs' <-> ris_ok ctx hrs) by
      (split; intro OK; inv OK; simpl in *; econstructor; eauto; simpl;
      rewrite <- MEM_EQ_OUT; auto).
      rewrite OK_TR_HRS, <- OK_EQUIV.
      apply ok_tr_sis; eauto.
    + simpl; rewrite <- MEM_EQ_OUT; auto.
    + intros; unfold ris_sreg_get, tr_sis, siof.
      exploit (build_alive_imp_alive_eq (aseq csi) (Regset.elements (outputs csi))); eauto; simpl.
      replace (SOME sv <- exta0 ! r IN Some sv) with (exta0 ! r) by autodestruct.
      intros ALIVE_EQ'; rewrite ALIVE_EQ'.
      split; autodestruct; intros BA1 BA2.
      exploit build_alive_nofail; eauto;
      contradiction.
    + intros; unfold ris_sreg_get, tr_sis, siof; simpl.
      replace (SOME sv <- exta0 ! r IN Some sv) with (exta0 ! r) by autodestruct.
      unfold eval_osv. repeat autodestruct; unfold si_apply; simpl.
      2,3: wlp_exploit build_alive_imp_nofail.
      exploit (exec_seq_imp_sv_subst (aseq csi) ctx hrs hrs); eauto.
      intros HSUBST_EMPTY BA_OUT GETR.
      exploit build_alive_imp_sv_subst; eauto.
      unfold eval_osv. rewrite GETR; auto.
Qed.
Global Opaque tr_hrs_single.

(* TODO move? *)
Lemma ris_ok_set_sreg ctx hrs sreg:
  ris_ok ctx hrs <-> ris_ok ctx (ris_sreg_set hrs sreg).
Proof.
  split; intro OK; inv OK; econstructor; auto.
Qed.

Lemma ris_ok_tr_update_app ctx rsvalsL rsvalsR hrs sreg:
  ris_ok ctx (ris_sreg_ok_set hrs sreg rsvalsL) ->
  ris_ok ctx (ris_sreg_ok_set hrs sreg rsvalsR) ->
  ris_ok ctx (ris_sreg_ok_set hrs sreg (rsvalsL ++ rsvalsR)).
Proof.
  unfold ris_sreg_ok_set; intros ROKL ROKR.
  inv ROKL; inv ROKR; constructor; auto; simpl; intros sv HIN.
  apply in_app_or in HIN; destruct HIN; auto.
Qed.

Lemma combine_tr_sis_ok_preserv ctx sis siL siR si
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  (TRSIS_R : tr_sis_ok ctx sis siR)
  (TRSIS_L : tr_sis_ok ctx sis siL)
  :tr_sis_ok ctx sis si.
Proof.
  unfold tr_sis_ok, union2_si in *.
  destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [FPAOK FPAREG].
  induction (fpa_reg siL) using PTree.tree_ind; induction (fpa_reg siR) using PTree.tree_ind; simpl.
  all:
    intros sv SOK HIN; rewrite FPAOK in HIN;
    apply in_app_or in HIN; destruct HIN; auto.
Qed.

Lemma combine_sis_ris_none ctx (siL siR si: fpasv) hrsL hrsR sis r
  (RINIT_R: ris_input_init hrsR = false)
  (ROKR: ris_ok ctx hrsR)
  (ROKL: ris_ok ctx (ris_input_false hrsL))
  (ALIVE_EQ_R: ris_ok ctx hrsR ->
    forall r, hrsR r = None <-> tr_sis sis siR r = None)
  (ALIVE_EQ_L: ris_ok ctx (ris_input_false hrsL) ->
    forall r, (ris_input_false hrsL) r = None <-> tr_sis sis siL r = None)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  si r = None ->
  sreg ! r = None.
Proof.
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  wlp_simplify; exploit PTree.gcombine_mostdef_none_rev; eauto; intros (HNL & HNR).
  assert (TRHNR: tr_sis sis siR r = None) by (simpl; unfold si_apply; rewrite HNR; auto).
  assert (TRHNL: tr_sis sis siL r = None) by (simpl; unfold si_apply; rewrite HNL; auto).
  apply H0 in TRHNR; apply H1 in TRHNL.
  replace (ris_input_false hrsL r) with ((ris_sreg hrsL)!r) in TRHNL by
  ( unfold ris_sreg_get, ris_input_false; simpl; autodestruct).
  replace (hrsR r) with ((ris_sreg hrsR)!r) in TRHNR
  by (unfold ris_sreg_get; rewrite RINIT_R; autodestruct).
  exploit PTree.gcombine_imp_mostdef_none; eauto.
Qed.

Lemma combine_ris_sis_none ctx sis (siL siR si: fpasv) (hrsR hrsL: ristate) r
  (RINIT_R: ris_input_init hrsR = false)
  (ALIVE_R : forall r : positive, hrsR r = None -> siR r = None)
  (ALIVE_L : forall r : positive, ris_input_false hrsL r = None -> siL r = None)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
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
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  exploit PTree.gcombine_mostdef; eauto; rewrite HNL, HNR; simpl; auto.
Qed.

Lemma combine_imp_ok_exists_r (hrsR: ristate) (siR: fpasv) r s
  (RINIT_R: ris_input_init hrsR = false)
  (SIR: siR ! r = Some s)
  (ALIVE_R: forall r, hrsR r = None -> siR r = None)
  :exists sv, hrsR r = Some sv.
Proof.
  unfold ris_sreg_get. autodestruct. eauto.
  intros. exploit ALIVE_R; unfold ris_sreg_get; rewrite RINIT_R.
  - rewrite EQ; auto.
  - unfold si_apply; congruence. 
Qed.

Lemma combine_imp_ok_exists_l hrsL (siL: fpasv) r s
  (SIR: siL r = Some s)
  (ALIVE_L: forall r, ris_input_false hrsL r = None -> siL r = None)
  :exists sv, ris_input_false hrsL r = Some sv.
Proof.
  unfold ris_sreg_get, ris_input_false in *; simpl in *.
  destruct ((ris_sreg hrsL)!r) eqn:REM.
  - exists s0; auto.
  - specialize ALIVE_L with r. rewrite REM in ALIVE_L.
    exploit ALIVE_L; auto. congruence.
Qed.

Lemma combine_imp_eval_eq ctx (siL siR si: fpasv) (hrsL hrsR: ristate) sis r s1 s2
  (SIR: si ! r = Some s1)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx (ris_input_false hrsL) sis siL)
  (UNION2SI : union2_si ctx sis siL siR = Some si)
  :WHEN PTree.combine_imp_mostdef most_defined_sv_imp (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN forall
  (SRR: sreg ! r = Some s2),
  eval_sval ctx s2 = eval_sval ctx (sv_subst (sis_smem sis) sis s1).
Proof.
  inv TRCR; inv TRCL.
  unfold union2_si in UNION2SI. destruct (union2_si_gen ctx sis siL siR); simpl in *; subst.
  destruct y as [_ COMBINE].
  wlp_simplify. exploit PTree.gcombine_mostdef_ok; eauto.
  unfold PTree.f_mostdef, most_defined_sv. repeat autodestruct; intros; inv H.
  1,3:
    exploit (combine_imp_ok_exists_r hrsR siR); eauto; intros (svR & HSR);
    assert (HSRT: (ris_sreg hrsR)!r=Some svR) by
    ( generalize HSR; clear HSR; unfold ris_sreg_get; simpl; rewrite RINIT_R; autodestruct);
    eapply REG0; eauto; exploit PTree.gcombine_imp_mostdef_or_ok; eauto;
    intros; subst; auto.
  exploit (combine_imp_ok_exists_l hrsL siL); eauto; intros (svL & HSL);
  assert (HSLT: (ris_sreg hrsL)!r=Some svL) by
  (generalize HSL; clear HSL; unfold ris_sreg_get, ris_input_false; simpl; autodestruct);
  eapply REG1; eauto; exploit PTree.gcombine_imp_mostdef_or_ok; eauto;
  intros; subst; auto.
Qed.

Theorem tr_sreg_union_correct ctx hrsL hrsR sis (siL siR si: fpasv)
  (SOK: sis_ok ctx sis)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx (ris_input_false hrsL) sis siL)
  (UNION2SI: union2_si ctx sis siL siR = Some si)
  :WHEN tr_sreg_union (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN
  tr_hrs_coherent ctx (ris_sreg_ok_set hrsR sreg (ok_rsval hrsL ++ ok_rsval hrsR)) sis si.
Proof.
  inversion TRCR; inversion TRCL.
  eapply combine_tr_sis_ok_preserv in UNION2SI as TRSIS; eauto.
  unfold tr_sreg_union; wlp_simplify; inversion RR0; subst; inversion RR1; subst.
  apply (ok_tr_sis ctx sis siR) in SOK as SOKR; auto.
  apply (ok_tr_sis ctx sis siL) in SOK as SOKL; auto.
  apply OK_EQUIV in SOKR as ROKR.
  apply OK_EQUIV0 in SOKL as ROKL.
  constructor; auto.
  - intros; eapply combine_ris_sis_none; eauto.
    generalize H; clear H; unfold ris_sreg_ok_set, ris_sreg_get; simpl.
    rewrite RINIT_R; autodestruct.
  - intros; eapply combine_imp_eval_eq; eauto.
    generalize H; clear H; unfold ris_sreg_ok_set, ris_sreg_get; simpl.
    rewrite RINIT_R; autodestruct.
  - constructor.
    + split; [| rewrite ok_tr_sis; auto ]. intros TRSOK.
      rewrite OK_EQUIV in SOKR; rewrite OK_EQUIV0 in SOKL; inv SOKR; inv SOKL.
      apply ris_ok_tr_update_app; econstructor; simpl; eauto.
    + simpl; intros ROKLR; apply MEM_EQ.
      rewrite <- OK_EQUIV, ok_tr_sis; auto.
    + intros _.
      split; unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT_R; autodestruct; intros SIR _.
      * exploit combine_ris_sis_none; eauto.
        intros; rewrite H; reflexivity.
      * autodestruct; exploit combine_sis_ris_none; eauto; congruence.  
    + intros ROKLR.
      unfold ris_sreg_set, ris_sreg_get; simpl;
      rewrite RINIT_R; intros; repeat autodestruct.
      * unfold eval_osv.
        intros. eapply combine_imp_eval_eq; eauto.
      * intros; exploit combine_sis_ris_none; eauto; congruence.
      * intros; exploit combine_ris_sis_none; eauto; congruence.
Qed.

Theorem tr_sreg_union_nofail ctx hrsL hrsR sis (siL siR si: fpasv)
  :WHEN tr_sreg_union (ris_sreg hrsL) (ris_sreg hrsR) ~> sreg THEN forall
  (SOK: sis_ok ctx sis)
  (RINIT_R: ris_input_init hrsR = false)
  (TRCR: tr_hrs_coherent ctx hrsR sis siR)
  (TRCL: tr_hrs_coherent ctx (ris_input_false hrsL) sis siL)
  (UNION2SI: union2_si ctx sis siL siR = None),
  False.
Proof.
  unfold tr_sreg_union, union2_si; wlp_simplify.
  destruct (union2_si_gen _ _ _ _); simpl in *; subst.
  exploit PTree.fcombine_mostdef; eauto; intros.
  unfold most_defined_sv, symbolic_eq.
  inv TRCL; inv TRCR. unfold si_apply in *.
  destruct (ris_input_false hrsL i) eqn:EQSIL; [| apply ALIVE0 in EQSIL; congruence ].
  destruct (hrsR i) eqn:EQSIR; [| apply ALIVE1 in EQSIR; congruence ].
  exploit PTree.gcombine_imp_mostdef_and_ok; eauto.
  - revert EQSIL; revert EQSIR; unfold ris_input_false, ris_sreg_get.
    simpl; repeat autodestruct; intros. inv EQSIL; inv EQSIR. intuition eauto.
  - intros SIEQ; subst. erewrite <- REG0; eauto. erewrite <- REG1; eauto.
    autodestruct. destruct (Values.Val.eq v v) eqn: EQV; simpl; congruence.
Qed.
Global Opaque tr_sreg_union.

Lemma tr_hrs_coherent_preserved ctx: forall hrs sis si,
  tr_hrs_coherent (bcctx1 ctx) hrs sis si
  <-> tr_hrs_coherent (bcctx2 ctx) hrs sis si.
Proof.
  split; constructor; inv H; auto;
  unfold tr_sis_ok in *; intros;
  try (rewrite <- !sis_ok_preserved in * || rewrite -> !sis_ok_preserved in *);
  try (rewrite <- !eval_sval_preserved in * || rewrite -> !eval_sval_preserved in *);
  eauto.
  all: rewrite <- ris_refines_preserved || rewrite -> ris_refines_preserved; auto.
Qed.

(* TODO move elsewhere *)
Lemma union_si_single: forall ctx sis csi si,
  union_si ctx sis [csi] = Some si ->
  fpa_eq (siof csi) si.
Proof.
  unfold siof; intros.
  simpl in H; unfold union2_si in H.
  destruct (union2_si_gen ctx sis csi si_empty); simpl in *; subst.
  rewrite PTree.gcombine_mostdef_only_l in y.
  rewrite app_nil_r in y. destruct y; simpl in *.
  constructor; simpl.
  - split; intros; rewrite <- H || rewrite H; auto.
  - inv H0; reflexivity.
Qed.

Lemma refines_tr_sis_fpa_eq ctx hrs sis si csi:
  fpa_eq (siof csi) si ->
  ris_refines ctx hrs (tr_sis sis csi) -> ris_refines ctx hrs (tr_sis sis si).
Proof.
  intros FPAEQ RR; inv FPAEQ; inv RR; constructor; auto.
  + rewrite <- OK_EQUIV. unfold tr_sis.
      split; intros TRSOK; inv TRSOK; constructor; simpl in *; auto.
      2,4: unfold si_apply in *; rewrite <- H0 in *; eauto.
      all:
        split; intuition auto; specialize H4 with sv;
        rewrite H in H4 || rewrite <- H in H4; auto.
  + intros ROK r; rewrite ALIVE_EQ; auto.
    split; intros TRS; inv TRS; simpl;
    unfold si_apply; rewrite H0; auto.
  + intros ROK r; rewrite REG_EQ; auto; simpl.
    unfold si_apply; rewrite H0; auto.
Qed.

Theorem tr_hrs_rec_correct' csi: forall ctx si hrs sis
  (UNION: fpa_eq (siof csi) si)
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (SOK: sis_ok (bcctx1 ctx) sis)
  (RR: ris_refines (bcctx1 ctx) hrs sis),
  WHEN tr_hrs_single hrs csi ~> hrs' THEN
  tr_hrs_coherent (bcctx2 ctx) (ris_input_false hrs') sis si.
Proof.
  intros; inversion UNION; simpl; wlp_simplify.
  exploit tr_hrs_single_correct; eauto; intuition.
  rewrite <- tr_hrs_coherent_preserved; auto.
  inv H1; constructor.
  - unfold si_apply in *; rewrite <- H0; auto.
  - unfold si_apply in *; rewrite <- H0; auto.
  - unfold tr_sis_ok in *. intros sv. rewrite <- H; auto.
  - eapply refines_tr_sis_fpa_eq; eauto.
Qed.

Lemma tr_hrs_coherent_csi_si_empty ctx hrs sis:
  tr_hrs_coherent ctx hrs sis csi_empty ->
  tr_hrs_coherent ctx hrs sis si_empty.
Proof.
  intros TRC; inv TRC; constructor; auto.
  inv RR0; constructor; auto.
  rewrite <- OK_EQUIV; split; intros TRSOK; inv TRSOK; constructor; auto.
Qed.
Hint Resolve tr_hrs_coherent_csi_si_empty: core.


Theorem tr_hrs_rec_correct lcsi: forall ctx si hrs sis
  (UNION: union_si (bcctx2 ctx) sis lcsi = Some si)
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (SOK: sis_ok (bcctx1 ctx) sis)
  (RR: ris_refines (bcctx1 ctx) hrs sis),
  WHEN tr_hrs_rec hrs lcsi ~> hrs' THEN
  tr_hrs_coherent (bcctx2 ctx) hrs' sis si
  /\ ris_input_init hrs' = false.
Proof.
  induction lcsi; intros; inv UNION; simpl.
  - wlp_xsimplify ltac:(eauto with wlp); intros.
    exploit tr_hrs_single_correct; eauto; intuition.
    rewrite <- tr_hrs_coherent_preserved; auto.
  - destruct lcsi.
    + wlp_simplify; exploit tr_hrs_rec_correct'; eauto.
      exploit (union_si_single (bcctx2 ctx) sis a si); eauto.
    + generalize H0; clear H0; autodestruct; intros UNION COMBINE.
      wlp_simplify. exploit tr_hrs_single_correct; eauto; intros TRCL.
      rewrite sis_ok_preserved in SOK.
      exploit (tr_sreg_union_correct (bcctx2 ctx) exta0 exta sis a f si); eauto.
      rewrite <- tr_hrs_coherent_preserved; auto.
Qed.

Lemma tr_hrs_rec_nofail lcsi: forall ctx sis hrs,
  WHEN tr_hrs_rec hrs lcsi ~> _ THEN forall
  (RINIT: ris_input_init hrs = true)
  (SIM: si_mode hrs = true)
  (SOK: sis_ok (bcctx1 ctx) sis)
  (RR: ris_refines (bcctx1 ctx) hrs sis),
  union_si (bcctx2 ctx) sis lcsi <> None.
Proof.
  induction lcsi; intros.
  - wlp_simplify; inv H.
  - simpl. destruct lcsi.
    + wlp_simplify. unfold union2_si in H.
      destruct (union2_si_gen _ _ _ _); simpl in *; subst.
      exploit PTree.fcombine_mostdef; eauto; intros.
      rewrite PTree.gEmpty in H0; discriminate.
    + Local Opaque tr_hrs_rec. wlp_simplify. Local Transparent tr_hrs_rec.
      exploit H; eauto; clear H.
      destruct (SOME si2 <- union_si _ sis lcsi IN union2_si _ sis c si2) eqn:UNION; auto.
      exploit tr_hrs_rec_correct; eauto; [ simpl; eauto |]. intros (TRC_U & RINIT_U).
      eapply tr_hrs_single_correct in Hexta0; eauto.
      wlp_exploit (tr_sreg_union_nofail (bcctx2 ctx));
      rewrite <- sis_ok_preserved || rewrite <- tr_hrs_coherent_preserved; auto.
Qed.
Hint Resolve tr_hrs_rec_correct: wlp.

(** ** Applying invariant for a hashed refined state *)

Definition tr_sfv hrs (gm: gluemap) sfv: ?? ristate :=
  match sfv with
  | Sgoto pc => tr_hrs hrs [(glue (gm pc))]
  | Scall sig svid args res pc =>
      if test_clobberable (gm pc) res then
        tr_hrs hrs [(csi_remove res (gm pc))]
      else FAILWITH "ri_sfv: Scall res not clobberable"
  | Sbuiltin ef args bres pc =>
      match reg_builtin_res bres with
      | Some r =>
          if test_clobberable (gm pc) r then
            tr_hrs hrs [(csi_remove r (gm pc))]
          else FAILWITH "ri_sfv: Sbuiltin res not clobberable"
      | None =>
          if test_csifreem (gm pc) then tr_hrs hrs [(glue (gm pc))]
          else FAILWITH "ri_sfv: Sbuiltin memory dependent"
      end
  | Stailcall sig svid args => tr_hrs hrs []
  | Sreturn osv => tr_hrs hrs []
  | Sjumptable sv lpc => tr_hrs hrs (List.map (fun pc => glue (gm pc)) lpc)
  end.

Fixpoint tr_hstate (gm: gluemap) hst: ?? rstate :=
  match hst with
  | Rfinal hrs sfv =>
      DO hrs' <~ tr_sfv (ris_si_mode_true hrs) gm sfv;;
      RET (Rfinal hrs' sfv)
  | Rcond cond args ifso ifnot =>
      DO ifso' <~ tr_hstate gm ifso;;
      DO ifnot' <~ tr_hstate gm ifnot;;
      RET (Rcond cond args ifso' ifnot')
  | Rabort => RET Rabort
  end.

Lemma tr_hstate_final_aux ctx sis hrs si sfv1 sfv2
  (SOK : sis_ok (bcctx1 ctx) sis)
  (RFV : rfv_refines (bcctx1 ctx) sfv1 sfv2)
  (TRC: tr_hrs_coherent (bcctx2 ctx) hrs sis si)
  (RINIT : ris_input_init hrs = false)
  :exists st : sstate,
    Sfinal (tr_sis sis si) sfv2 = st /\
    trss_ok (bcctx1 ctx) st /\
    rst_refines false (bcctx2 ctx) (Rfinal hrs sfv1) st /\
    (exists sis' : sistate, symb_exec_ok (bcctx2 ctx) st sis' sfv2).
Proof.
  unfold symb_exec_ok. inv TRC.
  eexists; repeat (split; eauto).
  - do 3 econstructor; simpl; auto.
    apply ok_tr_sis; auto. unfold tr_sis_ok in *.
    intros; rewrite eval_sval_preserved.
    apply TRSOK0; auto. apply sis_ok_preserved; auto.
  - constructor; auto; intros.
    apply rfv_refines_preserved; auto.
  - do 2 econstructor; simpl; auto.
    apply ok_tr_sis; auto.
    apply sis_ok_preserved; auto.
Qed.
Hint Resolve tr_hstate_final_aux: core.

Hint Resolve fpa_eq_refl fpa_eq_csi_si_empty: core.

Lemma tr_sfv_correct ctx gm st1E ris rfv sis1 sfv1
  (SOUT : get_soutcome (bcctx1 ctx) st1E = Some {| _sis := sis1; _sfv := sfv1 |})
  (SOK : sis_ok (bcctx1 ctx) sis1)
  (REF1E : rst_refines true (bcctx1 ctx) (Rfinal (ris_si_mode_true ris) rfv) st1E)
  :WHEN tr_sfv (ris_si_mode_true ris) gm rfv ~> hst1_EI THEN
  exists st1EI : sstate,
    tr_sstate (bcctx2 ctx) (fun pc => glue (gm pc)) st1E = st1EI
    /\ trss_ok (bcctx1 ctx) st1EI
    /\ rst_refines false (bcctx2 ctx) (Rfinal hst1_EI rfv) st1EI
    /\ exists sis1' : sistate, symb_exec_ok (bcctx2 ctx) st1EI sis1' sfv1.
Proof.
  inv REF1E; inversion RIS; rewrite <- OK_EQUIV in RFV.
  simpl in *; inv SOUT.
  exploit RFV; auto; clear RFV; intros RFV.
  unfold tr_sfv; destruct rfv; wlp_simplify;
  inversion RFV; subst; simpl; repeat autodestruct.
  1-5,8:
    intros; eapply tr_hrs_rec_correct' in Hexta0; eauto; try_simplify_someHyps.
  - intros; eapply tr_hrs_rec_correct in Hexta0; intuition eauto.
  - wlp_exploit tr_hrs_rec_nofail.
Qed.
Global Opaque tr_sfv.
Hint Resolve tr_sfv_correct: wlp.

Theorem tr_hstate_correct hst1_E: forall ctx gm st1E sis1 sfv1
  (SOUT: get_soutcome (bcctx1 ctx) st1E = Some {| _sis := sis1; _sfv := sfv1 |})
  (SOK : sis_ok (bcctx1 ctx) sis1)
  (REF1E: rst_refines true (bcctx1 ctx) hst1_E st1E),
  WHEN tr_hstate gm hst1_E ~> hst1_EI THEN
  exists st1EI,
    tr_sstate (bcctx2 ctx) (fun pc => glue (gm pc)) st1E = st1EI
    /\ trss_ok (bcctx1 ctx) st1EI
    /\ rst_refines false (bcctx2 ctx) hst1_EI st1EI
    /\ exists sis1', symb_exec_ok (bcctx2 ctx) st1EI sis1' sfv1.
Proof.
  unfold tr_hstate; induction hst1_E; wlp_simplify.
  - eapply tr_sfv_correct in Hexta; eauto.
    inv REF1E. constructor; auto.
    + apply ris_refines_preserv_sim; auto.
    + rewrite ris_ok_preserv_sim; auto.
  - inversion REF1E; subst; inv SOUT.
    generalize H0; clear H0; repeat autodestruct; intros; subst;
    [ exploit IHhst1_E1; eauto | exploit IHhst1_E2; eauto ];
    intros (st1EI & TRSS & TRSS_OK & REF1EI & (sis1' & SYMB)); simpl in *.
    all:
      eexists; repeat split; simpl; eauto;
      unfold trss_ok, symb_exec_ok in *; simpl.
    3,6: exists sis1'; simplify_ctx.
    1,3,4,5: rewrite EQ0, TRSS; intuition eauto.
    all:
      econstructor; simplify_ctx; auto;
      try rewrite RCOND, EQ0; auto; try congruence.
  - inv REF1E; try_simplify_someHyps; congruence.
Qed.
Global Opaque tr_hstate.

  (* TODO
Lemma ris_source_init (rsvals: list sval):
  WHEN ris_source si ~> rsrc THEN
  ris_input_init rsrc = true.
Proof.
  wlp_simplify. exploit exec_seq_imp_preserv_rinit; eauto.
Qed.
Global Opaque ris_source.

Lemma ris_source_correct ctx (si: csasv):
  WHEN ris_source si ~> rsrc THEN
  ris_refines ctx rsrc (sis_source si) /\ ris_input_init rsrc = true.
Proof.
  wlp_simplify.
  eapply ris_source_sis_source; eauto.
  eapply ris_source_init; eauto.
Qed.
   *)
End CanonBuilding.

(** * Implementing the simulation test with concrete hash-consed symbolic execution *)

Definition phys_check {A} (x y:A) (msg: pstring): ?? unit :=
  DO b <~ phys_eq x y;;
  assert_b b msg;;
  RET tt.

Definition struct_check {A} (x y: A) (msg: pstring): ?? unit :=
  DO b <~ struct_eq x y;;
  assert_b b msg;;
  RET tt.

Lemma struct_check_correct {A} (a b: A) msg:
  WHEN struct_check a b msg ~> _ THEN
  a = b.
Proof. wlp_simplify. Qed.
Global Opaque struct_check.
Local Hint Resolve struct_check_correct: wlp.

Definition option_eq_check {A} (o1 o2: option A): ?? unit :=
  match o1, o2 with
  | Some x1, Some x2 => phys_check x1 x2 "option_eq_check: data physically differ"
  | None, None => RET tt
  | _, _ => FAILWITH "option_eq_check: structure differs"
  end.

Lemma option_eq_check_correct A (o1 o2: option A): WHEN option_eq_check o1 o2 ~> _ THEN o1=o2.
Proof.
  wlp_simplify.
Qed.
Global Opaque option_eq_check.
Local Hint Resolve option_eq_check_correct:wlp.

Definition option_incl_check {A} (o1 o2: option A): ?? unit :=
  match o1, o2 with
  | Some x1, Some x2 => phys_check x1 x2 "option_incl_check: data physically differ"
  | None, _ => RET tt
  | _, _ => FAILWITH "option_incl_check: structure differs"
  end.

Lemma option_incl_check_correct A (o1 o2: option A): WHEN option_incl_check o1 o2 ~> _ THEN
  o1=o2 \/ o1 = None.
Proof.
  wlp_simplify.
Qed.
Global Opaque option_incl_check.
Local Hint Resolve option_incl_check_correct:wlp.

Import PTree.                           

Definition PTree_incl_check {A} (m1 m2: PTree.t A): ?? unit :=
  PTree.tree_rec2
    RET tt
    (fun t => RET tt)
    (fun t => FAILWITH "PTree_incl_check")
    (fun l1 o1 r1 l2 o2 r2 olrec orrec =>
      DO lrec <~ olrec;;
      DO rrec <~ orrec;;
      DO oc <~ option_incl_check o1 o2;;
      RET tt)
    m1 m2.

Lemma PTree_incl_check_correct A: forall (m1 m2: PTree.t A),
 WHEN PTree_incl_check m1 m2 ~> _ THEN forall x,
 m1!x = m2!x \/ m1!x = None.
Proof.
  unfold PTree_incl_check.
  induction m1 using PTree.tree_ind; induction m2 using PTree.tree_ind; intros;
  try (wlp_simplify; fail).
  - rewrite unroll_tree_rec2_NE by auto; wlp_simplify.
  - rewrite unroll_tree_rec2_NN by auto; wlp_simplify.
    all:
      rewrite !gNode; destruct x;
      [ eapply IHm0; eauto | eapply IHm1; eauto | intuition ].
Qed.
Local Hint Resolve PTree_incl_check_correct: wlp.

Definition hrs_simu_check (hrs1 hrs2: ristate) : ?? unit :=
  DEBUG("? hrs_simu_check");;
  phys_check (ris_smem hrs1) (ris_smem hrs2) "hrs_simu_check: ris_smem sets aren't equiv";;
  phys_check (ris_input_init hrs1) (ris_input_init hrs2) "hrs_simu_check: ris_input_init bools aren't equiv";;
  phys_check (ris_input_init hrs2) false "hrs_simu_check: ris_input_init bools aren't false";;
  PTree_incl_check (ris_sreg hrs1) (ris_sreg hrs2);;
  Sets.assert_list_incl mk_hash_params (ok_rsval hrs2) (ok_rsval hrs1);;
  DEBUG("=> hrs_simu_check: OK").

Lemma setoid_in {A: Type} (a: A): forall l,
  SetoidList.InA (fun x y => x = y) a l ->
  In a l.
Proof.
  induction l; intros; inv H.
  - constructor. reflexivity.
  - right. auto.
Qed.

Lemma regset_elements_in r rs:
  Regset.In r rs ->
  In r (Regset.elements rs).
Proof.
  intros. exploit Regset.elements_1; eauto. intro SIN.
  apply setoid_in. assumption.
Qed.
Local Hint Resolve regset_elements_in: core.

Lemma hrs_simu_check_correct hrs1 hrs2:
  WHEN hrs_simu_check hrs1 hrs2 ~> _ THEN
  ris_simu hrs1 hrs2.
Proof.
  wlp_simplify; constructor; auto.
  intros r ALIVE; unfold ris_sreg_get in *.
  repeat autodestruct;
  specialize H with r; destruct H;
  try congruence.
Qed.
Local Hint Resolve hrs_simu_check_correct: wlp.
Global Opaque hrs_simu_check.

Definition svos_simu_check (svos1 svos2: sval + ident) :=
  match svos1, svos2 with
  | inl sv1, inl sv2 => phys_check sv1 sv2 "svos_simu_check: sval mismatch"
  | inr id1, inr id2 => phys_check id1 id2 "svos_simu_check: symbol mismatch"
  | _, _ => FAILWITH "svos_simu_check: type mismatch"
  end.

Lemma svos_simu_check_correct svos1 svos2:
  WHEN svos_simu_check svos1 svos2 ~> _ THEN
  svos1 = svos2.
Proof.
  destruct svos1; destruct svos2; wlp_simplify.
Qed.
Global Opaque svos_simu_check.
Local Hint Resolve svos_simu_check_correct: wlp.

Fixpoint builtin_arg_simu_check (bs bs': builtin_arg sval) :=
  match bs with
  | BA sv =>
    match bs' with
    | BA sv' => phys_check sv sv' "builtin_arg_simu_check: sval mismatch"
    | _ => FAILWITH "builtin_arg_simu_check: BA mismatch"
    end
  | BA_splitlong lo hi =>
    match bs' with
    | BA_splitlong lo' hi' =>
        builtin_arg_simu_check lo lo';;
        builtin_arg_simu_check hi hi'
    | _ => FAILWITH "builtin_arg_simu_check: BA_splitlong mismatch"
    end
  | BA_addptr b1 b2 =>
    match bs' with
    | BA_addptr b1' b2' =>
        builtin_arg_simu_check b1 b1';;
        builtin_arg_simu_check b2 b2'
    | _ => FAILWITH "builtin_arg_simu_check: BA_addptr mismatch"
    end
  | bs => struct_check bs bs' "builtin_arg_simu_check: basic mismatch"
  end.

Lemma builtin_arg_simu_check_correct: forall bs1 bs2,
  WHEN builtin_arg_simu_check bs1 bs2 ~> _ THEN
  bs1 = bs2.
Proof.
  induction bs1.
  all: try (wlp_simplify; subst; reflexivity).
  all: destruct bs2; wlp_simplify; congruence.
Qed.
Global Opaque builtin_arg_simu_check.
Local Hint Resolve builtin_arg_simu_check_correct: wlp.

Fixpoint list_builtin_arg_simu_check lbs1 lbs2 :=
  match lbs1, lbs2 with
  | nil, nil => RET tt
  | bs1::lbs1, bs2::lbs2 =>
    builtin_arg_simu_check bs1 bs2;;
    list_builtin_arg_simu_check lbs1 lbs2
  | _, _ => FAILWITH "list_builtin_arg_simu_check: length mismatch"
  end.

Lemma list_builtin_arg_simu_check_correct: forall lbs1 lbs2,
  WHEN list_builtin_arg_simu_check lbs1 lbs2 ~> _ THEN
  lbs1 = lbs2.
Proof.
  induction lbs1; destruct lbs2; wlp_simplify. congruence.
Qed.
Global Opaque list_builtin_arg_simu_check.
Local Hint Resolve list_builtin_arg_simu_check_correct: wlp.

Definition sfval_simu_check (sfv1 sfv2: sfval): ?? unit :=
  match sfv1, sfv2 with
  | Sgoto e1, Sgoto e2 =>
      phys_check e1 e2 "sfval_simu_check: Sgoto successors do not match"
  | Scall sig1 svos1 lsv1 res1 e1, Scall sig2 svos2 lsv2 res2 e2 =>
      phys_check e1 e2 "sfval_simu_check: Scall successors do not match";;
      phys_check sig1 sig2 "sfval_simu_check: Scall different signatures";;
      phys_check res1 res2 "sfval_simu_check: Scall res do not match";;
      svos_simu_check svos1 svos2;;
      phys_check lsv1 lsv2 "sfval_simu_check: Scall args do not match"
  | Stailcall sig1 svos1 lsv1, Stailcall sig2 svos2 lsv2 =>
      phys_check sig1 sig2 "sfval_simu_check: Stailcall different signatures";;
      svos_simu_check svos1 svos2;;
      phys_check lsv1 lsv2 "sfval_simu_check: Stailcall args do not match"
  | Sbuiltin ef1 lbs1 br1 e1, Sbuiltin ef2 lbs2 br2 e2 =>
      phys_check e1 e2 "sfval_simu_check: Sbuiltin successors do not match";;
      phys_check ef1 ef2 "sfval_simu_check: Sbuiltin ef do not match";;
      phys_check br1 br2 "sfval_simu_check: Sbuiltin br do not match";;
      list_builtin_arg_simu_check lbs1 lbs2
  | Sjumptable sv1 le1, Sjumptable sv2 le2 =>
      phys_check le1 le2 "sfval_simu_check: Sjumptable successors do not match";;
      phys_check sv1 sv2 "sfval_simu_check: Sjumptable sval do not match"
  | Sreturn osv1, Sreturn osv2 =>
      option_eq_check osv1 osv2
  | _, _ => FAILWITH "sfval_simu_check: structure mismatch"
  end.

Lemma sfval_simu_check_correct sfv1 sfv2:
  WHEN sfval_simu_check sfv1 sfv2 ~> _ THEN
  rfv_simu sfv1 sfv2.
Proof.
  destruct sfv1; destruct sfv2; simpl; wlp_simplify; try congruence.
Qed.
Local Hint Resolve sfval_simu_check_correct: wlp.
Global Opaque sfval_simu_check.

Fixpoint rst_simu_check (rst1 rst2: rstate) {struct rst1} :=
  match rst1, rst2 with
  | Rfinal hrs1 sfv1, Rfinal hrs2 sfv2 =>
      hrs_simu_check hrs1 hrs2;;
      sfval_simu_check sfv1 sfv2
  | Rcond cond1 lsv1 rsL1 rsR1, Rcond cond2 lsv2 rsL2 rsR2 =>
      struct_check cond1 cond2 "rst_simu_check: conditions do not match";;
      phys_check lsv1 lsv2 "rst_simu_check: args do not match";;
      rst_simu_check rsL1 rsL2;;
      rst_simu_check rsR1 rsR2
  | _, _ => FAILWITH "rst_simu_check: simu_check failed"
  end.

Lemma rst_simu_check_correct rst1: forall rst2,
  WHEN rst_simu_check rst1 rst2 ~> _ THEN
  rst_simu rst1 rst2.
Proof.
  induction rst1; destruct rst2;
  wlp_simplify; constructor; auto.
Qed.
Local Hint Resolve rst_simu_check_correct: wlp.
Global Opaque rst_simu_check.

Definition simu_check_single (f1 f2: function) (ibf1 ibf2: iblock_info) (gm: gluemap) pc: ?? unit :=
  (** creating the hash-consing tables *)
  DO hC_sval <~ hCons hSVAL;;
  DO hC_list_hsval <~ hCons hLSVAL;;
  DO hC_hsmem <~ hCons hSMEM;;
  let hrexec := hrexec hC_sval.(hC) hC_list_hsval.(hC) hC_hsmem.(hC) in
  (** performing the hash-consed executions *)
  DO hst_H <~ tr_hrs_single hC_sval.(hC) hC_list_hsval.(hC) ris_empty (history (gm pc));;
  DO hst_HI <~ tr_hrs_single hC_sval.(hC) hC_list_hsval.(hC) hst_H (glue (gm pc));;
  let src2 := ris_input_false hst_HI in
  (* The initial state for the source block is the empty state with the failure list
     of the target block initial state. *)
  let src1 := ris_sreg_set hst_HI hst_H.(ris_sreg) in
  DO hst1_E <~ hrexec ibf1.(entry) src1;;
  DO hst2_IE <~ hrexec ibf2.(entry) src2;;
  DO hst1_EI <~ tr_hstate hC_sval.(hC) hC_list_hsval.(hC) gm hst1_E;;
  (** comparing the executions *)
  rst_simu_check hst1_EI hst2_IE.

Lemma simu_check_single_correct (f1 f2: function) (ibf1 ibf2: iblock_info) (gm: gluemap) pc:
  WHEN simu_check_single f1 f2 ibf1 ibf2 gm pc ~> _ THEN
  instantiate_context match_sexec_si_ref gm ibf1.(entry) ibf2.(entry) pc. 
Proof.
  unfold instantiate_context, match_sexec_si_ref, match_sexec_live_ref, 
  symb_exec_ok; wlp_simplify.
  rename H4 into SOUT1E; rename H5 into SOK1E.
  set (stE := (sexec (entry ibf1) (sis_source (gm pc)))).
  exploit ris_sis_source_refines_H; eauto; wlp_simplify; intros (REF_SRC_H & INITSRC_H).
  exploit ris_sis_source_refines_G; eauto; wlp_simplify.
  (*
  admit. admit.
  intros (REF_SRC_G & INITSRC_G).
  assert (REF1E: rst_refines true (bcctx1 ctx) exta4 stE) by
  (eapply hrexec_correct1; eauto; wlp_simplify).
  exploit tr_hstate_correct; eauto; wlp_simplify.
  intros (st1EI & TRSS & TRSS_OK & REF1EI & (sis1EI & SOUT1EI & SOK1EI)).
  exists st1EI; do 2 (split; auto).
  exists sis1EI; exists sfv1E; split; auto.
  eapply rst_simu_correct; unfold symb_exec_ok; simplify_ctx; intuition eauto.
  eapply hrexec_correct2; eauto; wlp_simplify.
  eapply tr_hrs_target_correct; eauto; wlp_simplify.
     Qed.*)
Admitted.
Global Opaque simu_check_single.
Local Hint Resolve simu_check_single_correct: wlp.

Program Definition aux_simu_check (f1 f2: function)
  (ibf1 ibf2: iblock_info) (gm: gluemap) (pc: node): ?? bool :=
   DO r <~ 
     (TRY 
       simu_check_single f1 f2 ibf1 ibf2 gm pc;; 
       RET true
      CATCH_FAIL s, _ =>
       println ("simu_check_failure:" +; s);;
       RET false
       ENSURE (fun b => b=true -> instantiate_context match_sexec_si gm ibf1.(entry) ibf2.(entry) pc));;
   RET (`r).
Next Obligation.
  split; wlp_simplify.
  - unfold instantiate_context in *; intros ctx. apply match_sexec_si_ref_imp; eauto.
  - discriminate.
Qed.

Lemma aux_simu_check_correct (f1 f2: function) (ibf1 ibf2: iblock_info) (gm: gluemap) (pc: node):
  WHEN aux_simu_check f1 f2 ibf1 ibf2 gm pc ~> b THEN
  b=true -> instantiate_context match_sexec_si gm ibf1.(entry) ibf2.(entry) pc.
Proof.
  unfold aux_simu_check; wlp_simplify.
  destruct exta; simpl; auto.
Qed.

(** * Coerce aux_simu_check into a pure function (this is a little unsafe like all oracles in CompCert). *)

Import UnsafeImpure.

Definition simu_check (f1 f2: function) (ibf1 ibf2: iblock_info) (gm: gluemap) (pc: node): res unit :=
  match unsafe_coerce (aux_simu_check f1 f2 ibf1 ibf2 gm pc) with
  | Some true => OK tt
  | _ => Error (msg "simu_check has failed")
  end.

Lemma simu_check_correct f1 f2 ibf1 ibf2 gm pc:
  simu_check f1 f2 ibf1 ibf2 gm pc = OK tt ->
  instantiate_context match_sexec_si gm ibf1.(entry) ibf2.(entry) pc.
Proof.
  unfold simu_check.
  destruct (unsafe_coerce (aux_simu_check f1 f2 ibf1 ibf2 gm pc)) as [[|]|] eqn:Hres; simpl; try discriminate.
  intros; eapply aux_simu_check_correct; eauto.
  eapply unsafe_coerce_not_really_correct; eauto.
Qed.
