(** A theory of symbolic simulation (i.e. simulation of symbolic executions) on BTL blocks.
*)

Require Import Coqlib Maps Floats.
Require Import AST Integers Values Events Memory Globalenvs Smallstep.
Require Import Op Registers.
Require Import RTL BTL OptionMonad.
Require Export BTL_GluingInvariants.
Import HConsing.

Record iblock_function_context := Bfctx {
  cf: function;
  cc: iblock_common_context
}.

Local Open Scope option_monad_scope.

Definition eval_scondition ctx (cond: condition) (lsv: list_sval): option bool :=
  SOME args <- eval_list_sval ctx lsv IN
  eval_condition cond args (cm0 ctx).

(** * Auxiliary definitions on Builtins *)
(* TODO: clean this. Some generic stuffs could be put in [AST.v] *)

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

Lemma eval_builtin_sarg_determ:
  forall a v, eval_builtin_sarg a v -> forall v', eval_builtin_sarg a v' -> v' = v.
Proof.
  induction 1; intros v' EV; inv EV; try congruence.
  f_equal; eauto.
  apply IHeval_builtin_sarg1 in H3. apply IHeval_builtin_sarg2 in H5. subst; auto. 
Qed.

Lemma eval_builtin_sargs_determ:
  forall al vl, eval_builtin_sargs al vl -> forall vl', eval_builtin_sargs al vl' -> vl' = vl.
Proof.
  induction 1; intros v' EV; inv EV; f_equal; eauto using eval_builtin_sarg_determ.
Qed.

End EVAL_BUILTIN_SARG.

Fixpoint list_sval_inj (l: list sval): list_sval :=
  match l with
  | nil => fSnil
  | v::l => fScons v (list_sval_inj l)
  end.

Lemma lsvalive_lsvinj_app_split l1 l2:
  lsvalive (list_sval_inj (l1 ++ l2)) ->
  lsvalive (list_sval_inj l1) /\ lsvalive (list_sval_inj l2).
Proof.
  induction l1.
  - intros; simpl in *; repeat econstructor. assumption.
  - intros. simpl in *. destruct H as (SVA & LSVA).
    apply IHl1 in LSVA. destruct LSVA as (LSVA1 & LSVA2).
    repeat (split; auto).
Qed.

(* NB: generic function that could be put into [AST] file *)
Fixpoint builtin_arg_map {A B} (f: A -> B) (arg: builtin_arg A) : builtin_arg B :=
  match arg with
  | BA x => BA (f x)
  | BA_int n => BA_int n
  | BA_long n => BA_long n
  | BA_float f => BA_float f
  | BA_single s => BA_single s
  | BA_loadstack chunk ptr => BA_loadstack chunk ptr
  | BA_addrstack ptr => BA_addrstack ptr
  | BA_loadglobal chunk id ptr => BA_loadglobal chunk id ptr
  | BA_addrglobal id ptr => BA_addrglobal id ptr
  | BA_splitlong ba1 ba2 => BA_splitlong (builtin_arg_map f ba1) (builtin_arg_map f ba2)
  | BA_addptr ba1 ba2 => BA_addptr (builtin_arg_map f ba1) (builtin_arg_map f ba2)
  end.

Lemma eval_builtin_sarg_correct ctx rs m sreg: forall arg varg,
  (forall r, svalive (sreg r) -> eval_sval ctx (sreg r) = Some rs # r) ->
  eval_builtin_arg (cge ctx) (fun r => rs # r) (csp ctx) m arg varg ->
  lsvalive (list_sval_inj (params_of_builtin_arg (builtin_arg_map sreg arg))) ->
  eval_builtin_sarg ctx m (builtin_arg_map sreg arg) varg.
Proof.
  induction arg.
  all: try (intros varg SEVAL BARG LSVA; inv BARG; constructor; congruence).
  - intros varg SEVAL BARG LSVA; inv BARG; constructor; simpl in *.
    destruct LSVA as (SVA & _); eauto.
  - intros varg SEVAL BARG LSVA; inv BARG; simpl in *.
    apply lsvalive_lsvinj_app_split in LSVA as (LSVA1 & LSVA2).
    constructor.
    + eapply IHarg1; eauto.
    + eapply IHarg2; eauto.
  - intros varg SEVAL BARG LSVA; inv BARG; simpl in *.
    apply lsvalive_lsvinj_app_split in LSVA as (LSVA1 & LSVA2).
    constructor.
    + eapply IHarg1; eauto.
    + eapply IHarg2; eauto.
Qed.

Lemma eval_builtin_sargs_correct ctx rs m sreg args vargs:
  (forall r, svalive (sreg r) -> eval_sval ctx (sreg r) = Some rs # r) ->
  eval_builtin_args (cge ctx) (fun r => rs # r) (csp ctx) m args vargs ->
  lsvalive (list_sval_inj (params_of_builtin_args (map (builtin_arg_map sreg) args))) ->
  eval_builtin_sargs ctx m (map (builtin_arg_map sreg) args) vargs.
Proof.
  induction 2.
  - constructor.
  - simpl.
Admitted.
(*
    constructor; [| assumption].
    eapply eval_builtin_sarg_correct; eauto.
Qed.*)

Lemma eval_builtin_sarg_exact ctx rs m sreg: forall arg varg,
  (forall r, eval_sval ctx (sreg r) = Some rs # r) ->
  eval_builtin_sarg ctx m (builtin_arg_map sreg arg) varg ->
  eval_builtin_arg (cge ctx) (fun r => rs # r) (csp ctx) m arg varg.
Proof.
  induction arg.
  all: intros varg SEVAL BARG; try (inv BARG; constructor; congruence).
  - inv BARG. rewrite SEVAL in H0. inv H0. constructor.
  - inv BARG. simpl. constructor.
    eapply IHarg1; eauto. eapply IHarg2; eauto.
  - inv BARG. simpl. constructor.
    eapply IHarg1; eauto. eapply IHarg2; eauto.
Qed.

Lemma eval_builtin_sargs_exact ctx rs m sreg: forall args vargs,
  (forall r, eval_sval ctx (sreg r) = Some rs # r) ->
  eval_builtin_sargs ctx m (map (builtin_arg_map sreg) args) vargs ->
  eval_builtin_args (cge ctx) (fun r => rs # r) (csp ctx) m args vargs.
Proof.
  induction args.
  - simpl. intros. inv H0. constructor.
  - intros vargs SEVAL BARG. simpl in BARG. inv BARG.
    constructor; [| eapply IHargs; eauto].
    eapply eval_builtin_sarg_exact; eauto.
Qed.

(* TODO cleanup things about builtins *)
Fixpoint eval_builtin_sval ctx bsv :=
  match bsv with
  | BA sv => SOME v <- eval_sval ctx sv IN Some (BA v)
  | BA_splitlong sv1 sv2 =>
      SOME v1 <- eval_builtin_sval ctx sv1 IN
      SOME v2 <- eval_builtin_sval ctx sv2 IN
      Some (BA_splitlong v1 v2)
  | BA_addptr sv1 sv2 =>
      SOME v1 <- eval_builtin_sval ctx sv1 IN
      SOME v2 <- eval_builtin_sval ctx sv2 IN
      Some (BA_addptr v1 v2)
  | BA_int i => Some (BA_int i)
  | BA_long l => Some (BA_long l)
  | BA_float f => Some (BA_float f)
  | BA_single s => Some (BA_single s)
  | BA_loadstack chk ptr => Some (BA_loadstack chk ptr)
  | BA_addrstack ptr => Some (BA_addrstack ptr)
  | BA_loadglobal chk id ptr => Some (BA_loadglobal chk id ptr)
  | BA_addrglobal id ptr => Some (BA_addrglobal id ptr)
  end.

Fixpoint eval_list_builtin_sval ctx lbsv :=
  match lbsv with
  | nil => Some nil
  | bsv::lbsv => SOME v <- eval_builtin_sval ctx bsv IN
                 SOME lv <- eval_list_builtin_sval ctx lbsv IN
                 Some (v::lv)
  end.

Lemma eval_list_builtin_sval_nil ctx lbs2:
  eval_list_builtin_sval ctx lbs2 = Some nil ->
  lbs2 = nil.
Proof.
  destruct lbs2; simpl; repeat autodestruct; congruence.
Qed.

Lemma eval_builtin_sval_arg ctx bs:
   forall ba m v, 
   eval_builtin_sval ctx bs = Some ba ->
   eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m ba v ->
   eval_builtin_sarg ctx m bs v.
Proof.
   induction bs; simpl; 
   try (intros ba m v H; inversion H; subst; clear H;
        intros H; inversion H; subst;
        econstructor; auto; fail).
   - intros ba m v; destruct (eval_sval _ _) eqn: SV;
     intros H; inversion H; subst; clear H.
     intros H; inversion H; subst.
     econstructor; auto.
   - intros ba m v. 
     destruct (eval_builtin_sval _ bs1) eqn: SV1; try congruence.
     destruct (eval_builtin_sval _ bs2) eqn: SV2; try congruence.
     intros H; inversion H; subst; clear H.
     intros H; inversion H; subst.
     econstructor; eauto.
   - intros ba m v. 
     destruct (eval_builtin_sval _ bs1) eqn: SV1; try congruence.
     destruct (eval_builtin_sval _ bs2) eqn: SV2; try congruence.
     intros H; inversion H; subst; clear H.
     intros H; inversion H; subst.
     econstructor; eauto.
Qed.

Lemma eval_builtin_sarg_sval ctx m v: forall bs,
  eval_builtin_sarg ctx m bs v ->
  exists ba,
    eval_builtin_sval ctx bs = Some ba
    /\ eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m ba v.
Proof.
  induction 1.
  all: try (eexists; constructor; [simpl; reflexivity | constructor]).
  2-3: try assumption.
  - eexists. constructor.
    + simpl. rewrite H. reflexivity.
    + constructor.
  - destruct IHeval_builtin_sarg1 as (ba1 & A1 & B1).
    destruct IHeval_builtin_sarg2 as (ba2 & A2 & B2).
    eexists. constructor.
    + simpl. rewrite A1. rewrite A2. reflexivity.
    + constructor; assumption. 
  - destruct IHeval_builtin_sarg1 as (ba1 & A1 & B1).
    destruct IHeval_builtin_sarg2 as (ba2 & A2 & B2).
    eexists. constructor.
    + simpl. rewrite A1. rewrite A2. reflexivity.
    + constructor; assumption.
Qed.

Lemma eval_builtin_sval_args ctx lbs:
   forall lba m v, 
   eval_list_builtin_sval ctx lbs = Some lba ->
   list_forall2 (eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m) lba v ->
   eval_builtin_sargs ctx m lbs v.
Proof.
  unfold eval_builtin_sargs; induction lbs; simpl; intros lba m v.
  - intros H; inversion H; subst; clear H.
    intros H; inversion H. econstructor.
  - destruct (eval_builtin_sval _ _) eqn:SV; try congruence.
    destruct (eval_list_builtin_sval _ _) eqn: SVL; try congruence.
    intros H; inversion H; subst; clear H.
    intros H; inversion H; subst; clear H. 
    econstructor; eauto.
    eapply eval_builtin_sval_arg; eauto.
Qed.

Lemma eval_builtin_sargs_sval ctx m lv: forall lbs,
  eval_builtin_sargs ctx m lbs lv ->
  exists lba,
    eval_list_builtin_sval ctx lbs = Some lba
    /\ list_forall2 (eval_builtin_arg (cge ctx) (fun id => id) (csp ctx) m) lba lv.
Proof.
  induction 1.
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
  end
.

Import ListNotations.
Local Open Scope list_scope.

Inductive sem_sfval ctx stk: sfval -> regset -> mem -> trace -> state -> Prop :=
  | exec_Sgoto pc rs m:
      sem_sfval ctx stk (Sgoto pc) rs m E0 (State stk (cf ctx) (csp (cc ctx)) pc rs m)
  | exec_Sreturn pstk osv rs m m' v:
      (csp (cc ctx)) = (Vptr pstk Ptrofs.zero) ->
      Mem.free m pstk 0 (cf ctx).(fn_stacksize) = Some m' ->
      match osv with Some sv => eval_sval (cc ctx) sv | None => Some Vundef end = Some v ->
      sem_sfval ctx stk (Sreturn osv) rs m
         E0 (Returnstate stk v m')
  | exec_Scall rs m sig svos lsv args res pc fd:
      sfind_function (cc ctx) svos = Some fd ->
      funsig fd = sig ->
      eval_list_sval (cc ctx) lsv = Some args ->
      sem_sfval ctx stk (Scall sig svos lsv res pc) rs m
        E0 (Callstate (Stackframe res (cf ctx) (csp (cc ctx)) pc rs::stk) fd args m)
  | exec_Stailcall pstk rs m sig svos args fd m' lsv:
      sfind_function (cc ctx) svos = Some fd ->
      funsig fd = sig ->
      (csp (cc ctx)) = Vptr pstk Ptrofs.zero ->
      Mem.free m pstk 0 (cf ctx).(fn_stacksize) = Some m' ->
      eval_list_sval (cc ctx) lsv = Some args ->
      sem_sfval ctx stk (Stailcall sig svos lsv) rs m
        E0 (Callstate stk fd args m')
  | exec_Sbuiltin m' rs m vres res pc t sargs ef vargs:
      eval_builtin_sargs (cc ctx) m sargs vargs ->
      external_call ef (cge (cc ctx)) vargs m t vres m' ->
      sem_sfval ctx stk (Sbuiltin ef sargs res pc) rs m
        t (State stk (cf ctx) (csp (cc ctx)) pc (regmap_setres res vres rs) m')
  | exec_Sjumptable sv tbl pc' n rs m:
      eval_sval (cc ctx) sv = Some (Vint n) ->
      list_nth_z tbl (Int.unsigned n) = Some pc' ->
      sem_sfval ctx stk (Sjumptable sv tbl) rs m
        E0 (State stk (cf ctx) (csp (cc ctx)) pc' rs m)
.

(* Syntax and Semantics of symbolic internal states *)
(* [si_pre] is a precondition on initial context *)
Record sistate := 
  { si_pre: iblock_common_context -> Prop; 
    si_sreg:> reg -> sval; 
    si_smem: smem }.

Definition sis_frame sis r := svalive (sis.(si_sreg) r).

(* Predicate on which (rs, m) is a possible final state after evaluating [st] on ((crs0 ctx), (cm0 ctx)) *)
Definition sem_sistate ctx (sis: sistate) (rs: regset) (m: mem): Prop :=
  sis.(si_pre) ctx
  /\ eval_smem ctx sis.(si_smem) = Some m
  /\ forall (r:reg), sis_frame sis r -> eval_sval ctx (sis.(si_sreg) r) = Some (rs#r).

Local Hint Resolve svalive_from_eval lsvalive_from_eval smalive_from_eval: core.

Lemma sem_sistate_smalive ctx sis rs m:
  sem_sistate ctx sis rs m -> smalive sis.(si_smem).
Proof.
  intros (_&MEM&_); eauto.
Qed.
Local Hint Resolve sem_sistate_smalive: core.

Lemma eval_list_sval_inj_ext ctx l (sreg: reg -> sval) rs: 
  (forall r : reg, eval_sval ctx (sreg r) = Some (rs # r)) ->
  eval_list_sval ctx (list_sval_inj (map sreg l)) = Some (rs ## l).
Proof.
  intros H; induction l as [|r l]; simpl; repeat autodestruct; auto.
Qed.

Lemma eval_list_sval_inj ctx l (sreg: reg -> sval) rs: 
  (forall r : reg, svalive (sreg r) -> eval_sval ctx (sreg r) = Some (rs # r)) ->
  lsvalive (list_sval_inj (map sreg l)) ->
  eval_list_sval ctx (list_sval_inj (map sreg l)) = Some (rs ## l).
Proof.
  intros H; induction l as [|r l]; simpl; repeat autodestruct; intuition try_simplify_someHyps.
  + intros; erewrite H in *; eauto. try_simplify_someHyps.
  + intros; erewrite H in *; eauto. try_simplify_someHyps.
Qed.

Lemma list_sval_inj_TRIV_alive args sis
  (TRIV: forall r, sis_frame sis r)
  :lsvalive (list_sval_inj (map sis args)).
Proof.
  unfold sis_frame in *; induction args; simpl; intuition auto.
Qed.
Local Hint Resolve list_sval_inj_TRIV_alive: core.

(** * Symbolic execution of final step *)
Definition sexec_final_sfv (i: final) (sreg: reg -> sval): sfval := 
  match i with
  | Bgoto pc => Sgoto pc
  | Bcall sig ros args res pc => 
    let svos := sum_left_map sreg ros in
    let sargs := list_sval_inj (List.map sreg args) in
    Scall sig svos sargs res pc
  | Btailcall sig ros args =>
    let svos := sum_left_map sreg ros in
    let sargs := list_sval_inj (List.map sreg args) in
    Stailcall sig svos sargs
  | Bbuiltin ef args res pc =>
    let sargs := List.map (builtin_arg_map sreg) args in
    Sbuiltin ef sargs res pc
  | Breturn or => 
    let sor := SOME r <- or IN Some (sreg r) in
    Sreturn sor
  | Bjumptable reg tbl =>
    let sv := sreg reg in
    Sjumptable sv tbl
  end.

Local Hint Constructors sem_sfval: core.

Definition svosalive (x: sval + ident): Prop :=
  match x with
  | inl sv => svalive sv
  | inr _ => True
  end.

Definition sfvalive sfv: Prop :=
  match sfv with
  | Sgoto _ => True
  | Scall _ svos lsv _ _ =>
    svosalive svos /\ lsvalive lsv
  | Stailcall _ svos lsv =>
    svosalive svos /\ lsvalive lsv
  | Sjumptable sv _ => svalive sv
  | Sbuiltin _ sargs _ _ => 
    let lsv := list_sval_inj (params_of_builtin_args sargs) in
    lsvalive lsv
  | Sreturn None => True 
  | Sreturn (Some sv) => svalive sv
  end
.

Lemma sfvalive_dec sfv: { sfvalive sfv } + { ~sfvalive sfv }.
Proof.
  induction sfv; simpl; intuition auto.
  - simpl. destruct (svalive_dec a); intuition auto.
    destruct (lsvalive_dec lsv); intuition auto.
  - simpl. destruct (lsvalive_dec lsv); intuition auto.
  - simpl. destruct (svalive_dec a); intuition auto.
    destruct (lsvalive_dec l); intuition auto.
  - simpl. destruct (lsvalive_dec l); intuition auto.
  - simpl. destruct (lsvalive_dec (list_sval_inj (params_of_builtin_args sargs))); intuition auto.
  - destruct (svalive_dec sv); intuition auto.
  - autodestruct; intuition auto.
    destruct (svalive_dec s); intuition auto.
Qed.

Lemma sexec_final_sfv_correct (ctx: iblock_function_context) stk i sis t rs m s:
  sem_sistate (cc ctx) sis rs m ->
  final_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) rs m i t s ->
  sfvalive (sexec_final_sfv i sis) ->
  sem_sfval ctx stk (sexec_final_sfv i sis) rs m t s.
Proof.
  intros (PRE&MEM&REG).
  destruct 1; subst; try_simplify_someHyps; simpl; intros; try autodestruct; intuition eauto.
  + (* Bcall *) eapply exec_Scall; auto.
    - destruct ros; simpl in * |- *; auto.
      rewrite REG; intuition auto.
    - erewrite eval_list_sval_inj; simpl; intuition eauto.
  + (* Btailcall *) intros. eapply exec_Stailcall; eauto.
    - destruct ros; simpl in * |- *; eauto.
      rewrite REG; eauto.
    - erewrite eval_list_sval_inj; simpl; auto.
  + (* Bbuiltin *) intros. eapply exec_Sbuiltin; eauto.
    eapply eval_builtin_sargs_correct; eauto.
  + (* Bjumptable *) intros. eapply exec_Sjumptable; eauto.
    rewrite REG; congruence || auto.
Qed.

Local Hint Constructors final_step: core.
Local Hint Resolve eval_builtin_sargs_exact: core.

Lemma sexec_final_sfv_TRIV_alive i sis
  (TRIVFRAME: forall r, sis_frame sis r)
  :sfvalive (sexec_final_sfv i sis).
Proof.
  destruct i; simpl; repeat (autodestruct; simpl); intuition (simpl; auto).
  (* TODO: Bbuiltin *)
Admitted.
Local Hint Resolve sexec_final_sfv_TRIV_alive: core.

Lemma sexec_final_sfv_exact (ctx: iblock_function_context) stk i sis t rs m s:
  sem_sistate (cc ctx) sis rs m ->
  sem_sfval ctx stk (sexec_final_sfv i sis) rs m t s ->
  sfvalive (sexec_final_sfv i sis) ->
  final_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) rs m i t s.
Proof.
  intros (PRE&MEM&REG).
  destruct i; simpl; intros LAST; inv LAST; simpl in *; intuition eauto.
  + (* Breturn *)
    destruct res as [res|].
    - erewrite REG in *; try_simplify_someHyps.
      intros; fold (regmap_optget (Some res) Vundef rs); eauto.
    - try_simplify_someHyps.
      fold (regmap_optget None Vundef rs); eauto.
  + (* Bcall *)
    erewrite eval_list_sval_inj in *; try_simplify_someHyps.
    intros; eapply exec_Bcall; eauto.
    destruct fn; simpl in * |- *; auto.
    rewrite REG in * |- ; auto.
  + (* Btailcall *)
    erewrite eval_list_sval_inj in *; try_simplify_someHyps.
    intros; eapply exec_Btailcall; eauto.
    destruct fn; simpl in * |- *; auto.
    rewrite REG in * |- ; auto.
  + admit. (* TODO *)
  + (* Bjumptable *)
    eapply exec_Bjumptable; eauto.
    erewrite REG in *; try_simplify_someHyps.
Admitted.

(** * symbolic execution of basic instructions *)

Definition sis_init : sistate := {| si_pre:= fun _ => True; si_sreg:= fun r => fSinput r; si_smem:= fSinit |}.

Lemma sis_init_correct ctx:
  sem_sistate ctx sis_init (crs0 ctx) (cm0 ctx).
Proof.
  unfold sis_init, sem_sistate; simpl; intuition eauto.
Qed.

Definition set_sreg (r:reg) (sv:sval) (sis:sistate): option sistate :=
  ASSERT svalive_dec sv IN
  Some
  {| si_pre:=(fun ctx => (sis_frame sis r -> eval_sval ctx (sis.(si_sreg) r) <> None) /\ (sis.(si_pre) ctx));
     si_sreg:=fun y => if Pos.eq_dec r y then sv else sis.(si_sreg) y;
     si_smem:= sis.(si_smem) |}.

Lemma set_sreg_correct ctx dst sv sis (rs rs': regset) sis' m:
  sem_sistate ctx sis rs m -> 
  eval_sval ctx sv = Some rs' # dst ->
  (forall r, sis_frame sis r -> r <> dst -> rs'#r = rs#r) ->
  set_sreg dst sv sis = Some sis' ->
  sem_sistate ctx sis' rs' m.
Proof.
  unfold sem_sistate, set_sreg; intros (PRE&MEM&REG) NEW OLD; 
  autodestruct; simpl in *; try_simplify_someHyps.
  intuition.
  - erewrite REG in *; eauto. congruence.
  - unfold sis_frame in *; simpl in *; destruct (Pos.eq_dec dst r); simpl; subst; eauto.
    rewrite REG in *; auto.
    rewrite OLD; eauto.
Qed.

Lemma set_sreg_svalive dst sv sis sis':
  set_sreg dst sv sis = Some sis' ->
  svalive sv.
Proof.
  unfold set_sreg. autodestruct.
Qed.

Lemma set_sreg_TRIV_alive ctx dst sv sis rs m
  (TRIVFRAME: forall r, sis_frame sis r)
  (SIS: sem_sistate ctx sis rs m)
  (ALIVE: svalive sv)
  :exists sis', set_sreg dst sv sis = Some sis' /\ forall r, sis_frame sis' r.
Proof.
  unfold sis_frame in *; simpl in *; unfold set_sreg.
  intros; autodestruct. eexists; split; eauto.
  simpl; intros; autodestruct; eauto.
Qed.

Definition sexec_op op args dst sis: option sistate :=
   let args := list_sval_inj (List.map sis.(si_sreg) args) in
   set_sreg dst (fSop op args) sis.

Lemma sexec_op_TRIV_alive ctx op args dst sis rs m
  (TRIVFRAME: forall r, sis_frame sis r)
  (SIS: sem_sistate ctx sis rs m)
  :exists sis', sexec_op op args dst sis = Some sis' /\ forall r, sis_frame sis' r.
Proof.
  eapply set_sreg_TRIV_alive; simpl; eauto.
Qed.

Local Hint Resolve valid_pointer_preserv: core.
Lemma sexec_op_correct ctx op args dst sis sis' rs m v
 (EVAL: eval_operation (cge ctx) (csp ctx) op rs ## args m = Some v)
 (SIS: sem_sistate ctx sis rs m)
 (SIS':sexec_op op args dst sis = Some sis')
 :(sem_sistate ctx sis' (rs#dst <- v) m).
Proof.
  exploit set_sreg_svalive; eauto; simpl; intuition.
  eapply set_sreg_correct; eauto.
  - simpl. destruct SIS as (PRE&MEM&REG).
    rewrite Regmap.gss; simpl; auto.
    erewrite eval_list_sval_inj; simpl; auto.
    try_simplify_someHyps.
    intros; erewrite op_valid_pointer_eq; eauto.
  - intros; rewrite Regmap.gso; auto.
Qed.

Definition sexec_load trap chunk addr args dst sis: option sistate :=
   let args := list_sval_inj (List.map sis.(si_sreg) args) in
   set_sreg dst (fSload sis.(si_smem) trap chunk addr args) sis.

Lemma sexec_load_TRIV_alive ctx trap chunk addr args dst sis rs m
  (TRIVFRAME: forall r, sis_frame sis r)
  (SIS: sem_sistate ctx sis rs m)
  :exists sis', sexec_load trap chunk addr args dst sis = Some sis' /\ forall r, sis_frame sis' r.
Proof.
  eapply set_sreg_TRIV_alive; simpl; intuition eauto.
Qed.

Lemma sexec_load_correct ctx chunk addr args dst sis sis' rs m v trap
 (HLOAD: has_loaded (cge ctx) (csp ctx) rs m chunk addr args v trap)
 (SIS: sem_sistate ctx sis rs m)
 (SIS': sexec_load trap chunk addr args dst sis = Some sis')
 :(sem_sistate ctx sis' (rs#dst <- v) m).
Proof.
  exploit set_sreg_svalive; eauto; simpl; intuition.
  inv HLOAD; eapply set_sreg_correct; eauto.
  2,4: intros; rewrite Regmap.gso; auto.
  - simpl. destruct SIS as (PRE&MEM&REG).
    destruct trap; rewrite Regmap.gss; simpl; auto;
    erewrite eval_list_sval_inj; simpl; auto;
    try_simplify_someHyps.
    intros. rewrite LOAD; auto.
  - simpl. destruct SIS as (PRE&MEM&REG).
    rewrite Regmap.gss; simpl; auto.
    erewrite eval_list_sval_inj; simpl; auto.
    rewrite MEM; simpl. autodestruct. rewrite LOAD; auto.
Qed.

Definition set_smem (sm:smem) (sis:sistate): sistate :=
  {| si_pre:=(fun ctx => eval_smem ctx sis.(si_smem) <> None /\ (sis.(si_pre) ctx));
     si_sreg:= sis.(si_sreg);
     si_smem:= sm |}.

Lemma set_smem_correct ctx sm sis rs m m':
  sem_sistate ctx sis rs m ->
  (eval_smem ctx sm = Some m') ->
  sem_sistate ctx (set_smem sm sis) rs m'.
Proof.
  intros (PRE&MEM&REG) NEW.
  unfold sem_sistate; simpl.
  intuition.
  rewrite MEM in *; congruence.
Qed.

Definition sexec_store chunk addr args src sis: option sistate :=
   let args := list_sval_inj (List.map sis.(si_sreg) args) in
   let src := sis.(si_sreg) src in
   let sm := fSstore sis.(si_smem) chunk addr args src in
   ASSERT smalive_dec sm IN
   Some (set_smem sm sis).

Lemma sexec_store_TRIV_alive sis chunk addr args src ctx rs m
  (TRIVFRAME: forall r, sis_frame sis r)
  (SIS: sem_sistate ctx sis rs m)
  :exists sis', sexec_store chunk addr args src sis = Some sis' 
   /\ forall r, sis_frame sis' r.
Proof.
  unfold sis_frame, sexec_store in *.
  autodestruct; intros _; simpl in *; intuition.
  - exploit sem_sistate_smalive; intuition eauto.
  - elimtype False. intuition eauto.
Qed.

Lemma sexec_store_correct ctx chunk addr args src sis sis' rs m m' a
 (EVAL: eval_addressing (cge ctx) (csp ctx) addr rs ## args = Some a)
 (STORE: Mem.storev chunk m a (rs # src) = Some m')
 (SIS: sem_sistate ctx sis rs m):
 sexec_store chunk addr args src sis = Some sis' -> sem_sistate ctx sis' rs m'.
Proof.
  unfold sexec_store; autodestruct; try_simplify_someHyps. clear EQ.
  intuition.
  eapply set_smem_correct; eauto.
  simpl. destruct SIS as (PRE&MEM&REG).
  erewrite eval_list_sval_inj; simpl; intuition auto.
  try_simplify_someHyps.
  rewrite REG; auto.
Qed.

Lemma eval_scondition_eq ctx cond args sis rs m
  (SIS : sem_sistate ctx sis rs m)
  (ALIVE: lsvalive (list_sval_inj (map sis args)))
  :eval_scondition ctx cond (list_sval_inj (map (si_sreg sis) args)) = eval_condition cond rs ## args m.
Proof.
  destruct SIS as (PRE&MEM&REG); unfold eval_scondition; simpl.
  erewrite eval_list_sval_inj; simpl; auto.
  eapply cond_valid_pointer_eq; eauto.
Qed.

(** * symbolic execution of blocks *)

(* symbolic state *)
Inductive sstate :=
  | Sfinal (sis: sistate) (sfv: sfval)
  | Scond (cond: condition) (args: list_sval) (ifso ifnot: sstate)
  | Sabort
 .

(* outcome of a symbolic execution path *)
Record soutcome := sout {
   _sis: sistate;
   _sfv: sfval;
}.

Fixpoint get_soutcome ctx (st:sstate): option soutcome :=
  match st with
  | Sfinal sis sfv => Some (sout sis sfv)
  | Scond cond args ifso ifnot =>
     SOME b <- eval_scondition ctx cond args IN
     get_soutcome ctx (if b then ifso else ifnot)
  | Sabort => None
  end.

Definition sfv_frame f sfv: reg -> Prop :=
  match sfv with
  | Sgoto pc => f.(frame_tree) pc
  | Sreturn _ | Stailcall _ _ _ => fun r => False
  | Scall _ _ _ res pc => fun r => r <> res /\ f.(frame_tree) pc r
  | Sjumptable _ tbl => fun r => exists pc, List.In pc tbl /\ f.(frame_tree) pc r  (* union des frames *)
  | Sbuiltin _ _ res pc => fun r => True (* TODO *)
  end.

(* transition (t,s) produced by a sstate in initial context ctx *)
Inductive sem_sstate ctx stk t s: sstate -> Prop :=
  | sem_Sfinal sis sfv rs m
     (SIS: sem_sistate (cc ctx) sis rs m)
     (LIVEOK: forall r, sfv_frame (cf ctx) sfv r -> sis_frame sis r)
     (SFV: sem_sfval ctx stk sfv rs m t s)
     : sem_sstate ctx stk t s (Sfinal sis sfv)
  | sem_Scond b cond args ifso ifnot
     (SEVAL: eval_scondition (cc ctx) cond args = Some b)
     (SELECT: sem_sstate ctx stk t s (if b then ifso else ifnot))
     : sem_sstate ctx stk t s (Scond cond args ifso ifnot)
  (* NB: Sabort: fails to produce a transition *) 
  .

Lemma sem_sstate_run ctx stk st t s:
  sem_sstate ctx stk t s st -> 
  exists sis sfv rs m, 
      get_soutcome (cc ctx) st = Some (sout sis sfv)
   /\ sem_sistate (cc ctx) sis rs m
   /\ (forall r, sfv_frame (cf ctx) sfv r -> sis_frame sis r)
   /\ sem_sfval ctx stk sfv rs m t s
   .
Proof.
  induction 1; simpl; try_simplify_someHyps; do 4 eexists; intuition eauto.
Qed.

Local Hint Resolve sem_Sfinal: core.

Lemma run_sem_sstate (ctx: iblock_function_context) st sis sfv:
  get_soutcome (cc ctx) st = Some (sout sis sfv) ->
  forall rs m stk s t, 
  sem_sistate (cc ctx) sis rs m ->
  (forall r, sfv_frame (cf ctx) sfv r -> sis_frame sis r) ->
  sem_sfval ctx stk sfv rs m t s ->
  sem_sstate ctx stk t s st
  .
Proof.
  induction st; simpl; try_simplify_someHyps.
  autodestruct; intros; econstructor; eauto.
  autodestruct; eauto.
Qed.

(** * Model of Symbolic Execution with Continuation Passing Style 

Parameter [k] is the continuation, i.e. the [sstate] construction that will be applied in each execution branch.
Its input parameter is the symbolic internal state of the branch.

*)
Notation "'STBIND' X <- A 'IN' B" := (match A with Some X => B | None => Sabort end)
         (at level 200, X name, A at level 100, B at level 200)
         : option_monad_scope.

Notation "'STASSERT' A 'IN' B" := (if A then B else Sabort)
         (at level 200, A at level 100, B at level 200)
         : option_monad_scope.

Fixpoint sexec_rec ib (sis:sistate) (k: sistate -> sstate): sstate := 
  match ib with
  | BF fin _ =>
    let sfv := sexec_final_sfv fin sis in
    STASSERT sfvalive_dec sfv IN
    Sfinal sis sfv
  (* basic instructions *)
  | Bnop _ => k sis
  | Bop op args res _ => 
     STBIND sis' <- sexec_op op args res sis IN
     k sis'
  | Bload trap chunk addr args dst _ => 
     STBIND sis' <- sexec_load trap chunk addr args dst sis IN
     k sis'
  | Bstore chunk addr args src _ => 
     STBIND sis' <- sexec_store chunk addr args src sis IN
     k sis'
 (* composed instructions *)
  | Bseq ib1 ib2 =>
      sexec_rec ib1 sis (fun sis2 => sexec_rec ib2 sis2 k) 
  | Bcond cond args ifso ifnot _ =>
      let args := list_sval_inj (List.map sis.(si_sreg) args) in
      let ifso := sexec_rec ifso sis k in
      let ifnot := sexec_rec ifnot sis k in
      STASSERT lsvalive_dec args IN
      Scond cond args ifso ifnot
  end
  .

Definition sexec ib sinit := sexec_rec ib sinit (fun _ => Sabort).

Local Hint Constructors sem_sstate: core.
Local Hint Resolve sexec_op_correct sexec_final_sfv_correct
                   sexec_load_correct sexec_store_correct sis_init_correct: core.

Lemma intro_False_sem_sstate ctx stk t s st: False -> sem_sstate ctx stk t s st.
  destruct 1.
Qed.
Local Hint Resolve intro_False_sem_sstate: core.

Lemma sexec_rec_correct (ctx: iblock_function_context) stk t s ib rs m rs1 m1 ofin
  (ISTEP: iblock_istep (cge (cc ctx)) (csp (cc ctx)) rs m ib rs1 m1 ofin): forall sis k
  (SIS: sem_sistate (cc ctx) sis rs m)
  (TRIVFRAME: forall r, sis_frame sis r)
  (CONT: match ofin with
         | None => forall sis', sem_sistate (cc ctx) sis' rs1 m1 -> (forall r, sis_frame sis' r) -> sem_sstate ctx stk t s (k sis')
         | Some fin => final_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) rs1 m1 fin t s
         end),
  sem_sstate ctx stk t s (sexec_rec ib sis k).
Proof.
  induction ISTEP; simpl; try_simplify_someHyps; eauto; intros.
  - (* final *) autodestruct; intuition eauto.
  - (* op *) 
    exploit sexec_op_TRIV_alive; eauto.
    intros (sis' & EQ & TRIV); try_simplify_someHyps.
  - (* load *) 
    exploit sexec_load_TRIV_alive; eauto.
    intros (sis' & EQ & TRIV); try_simplify_someHyps.
  - (* store *) 
     exploit sexec_store_TRIV_alive; eauto.
     intros (sis' & EQ & TRIV); try_simplify_someHyps.
  - (* condition *)
    autodestruct; intros _; eauto.
    eapply sem_Scond; eauto.
      * erewrite eval_scondition_eq; eauto.
      * replace (if b then sexec_rec ifso sis k else sexec_rec ifnot sis k) with (sexec_rec (if b then ifso else ifnot) sis k);
        try autodestruct; eauto.
Qed.

(* NB: each concrete execution can be executed on the symbolic state (produced from [sexec]) 
  (sexec is a correct over-approximation)
*)
Theorem sexec_correct (ctx: iblock_function_context) stk ib t s:
  iblock_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) (crs0 (cc ctx)) (cm0 (cc ctx)) ib t s ->
  sem_sstate ctx stk t s (sexec ib sis_init).
Proof.
  destruct 1 as (rs' & m' & fin & ISTEP & FSTEP). intros.
  eapply sexec_rec_correct; simpl; eauto.
  unfold sis_frame; simpl; auto.
Qed.

(* Remark that we want to reason modulo "extensionality" wrt Regmap.get about regsets.
   And, nothing in their representation as (val * PTree.t val) enforces that
     (forall r, rs1#r = rs2#r) -> rs1 = rs2
*)
Lemma sem_sistate_determ ctx sis rs1 m1 rs2 m2:
  sem_sistate ctx sis rs1 m1 ->
  sem_sistate ctx sis rs2 m2 ->
     (eqlive_reg (sis_frame sis) rs2 rs1)
  /\ m1 = m2.
Proof.
  intros H1 H2.
  destruct H1 as (_&MEM1&REG1).
  destruct H2 as (_&MEM2&REG2); simpl in *.
  intuition try congruence.
  intros r EQ. cut (Some rs2 # r = Some rs1#r).
  { congruence. }
  rewrite <- REG2; auto.
Qed.

Local Hint Constructors eqlive_stackframes list_forall2: core.
Local Hint Resolve eqlive_reg_update eqlive_reg_monotonic equiv_stack_refl list_nth_z_in: core.

Lemma sem_sfval_equiv rs1 rs2 ctx stk sfv m t s:
  sem_sfval ctx stk sfv rs1 m t s ->
  (eqlive_reg (sfv_frame (cf ctx) sfv) rs1 rs2) ->
  exists s', sem_sfval ctx stk sfv rs2 m t s' /\ eqlive_states s s'.
Proof.
  destruct 1; simpl in *; intros; subst; eexists; split; econstructor; eauto.
  + (* Builtin *)
    unfold regmap_setres; autodestruct; 
    intros; try (apply eqlive_reg_update; intros); eapply eqlive_reg_monotonic; intuition eauto.
  + (* Jumptable *)
     eapply eqlive_reg_monotonic; intuition eauto.
Qed.

Definition abort_sistate ctx (sis: sistate): Prop :=
  ~(sis.(si_pre) ctx)
  \/ eval_smem ctx sis.(si_smem) = None
  \/ exists r, sis_frame sis r /\ eval_sval ctx (sis.(si_sreg) r) = None.


Lemma sem_sistate_exclude_abort ctx sis rs m:
  sem_sistate ctx sis rs m ->
  abort_sistate ctx sis ->
  False.
Proof.
  intros (PRE & MEM & REG); simpl in *.
  intros [ABORT1 | [ABORT2 | (r & FRAME & ABORT3)]]; try congruence.
  erewrite REG in *; eauto. congruence.
Qed.

Lemma set_sreg_preserves_abort ctx sv dst sis sis':
  abort_sistate ctx sis ->
  set_sreg dst sv sis = Some sis' ->
  abort_sistate ctx sis'.
Proof.
  unfold abort_sistate, set_sreg; simpl; intros [PRE|[MEM|(r & FRAME & REG)]];
  autodestruct; try_simplify_someHyps; try tauto.
  destruct (Pos.eq_dec dst r) as [TEST|TEST] eqn: HTEST.
  - subst; rewrite REG; tauto.
  - right. right. eexists; unfold sis_frame in *; simpl; rewrite HTEST; intuition.
Qed.

Lemma sexec_op_preserves_abort ctx op args dest sis sis':
  abort_sistate ctx sis ->
  sexec_op op args dest sis = Some sis' ->
  abort_sistate ctx sis'.
Proof.
  intros; eapply set_sreg_preserves_abort; eauto.
Qed.

Lemma sexec_load_preserves_abort ctx chunk addr args dest sis sis' trap:
  abort_sistate ctx sis ->
  sexec_load trap chunk addr args dest sis = Some sis' ->
  abort_sistate ctx sis'.
Proof.
  intros; eapply set_sreg_preserves_abort; eauto.
Qed.

Lemma set_smem_preserves_abort ctx sm sis:
  abort_sistate ctx sis ->
  abort_sistate ctx (set_smem sm sis).
Proof.
  unfold abort_sistate; simpl; try tauto.
Qed.

Lemma sexec_store_preserves_abort ctx chunk addr args src sis sis':
  abort_sistate ctx sis ->
  sexec_store chunk addr args src sis = Some sis' ->
  abort_sistate ctx sis'.
Proof.
  unfold sexec_store. intros SABORT.
  autodestruct; simpl; try_simplify_someHyps.
  eapply set_smem_preserves_abort; eauto.
Qed.

Lemma sem_sstate_Sabort ctx stk t s:
   sem_sstate ctx stk t s Sabort -> False.
Proof.
  intros X; inv X.
Qed.

Local Hint Resolve sexec_op_preserves_abort sexec_load_preserves_abort
  sexec_store_preserves_abort sem_sistate_exclude_abort sem_sstate_Sabort: core.

Lemma sexec_exclude_abort ctx stk ib t s1: forall sis k
  (SEXEC: sem_sstate ctx stk t s1 (sexec_rec ib sis k))
  (CONT: forall sis', sem_sstate ctx stk t s1 (k sis') -> (abort_sistate (cc ctx) sis') -> False)
  (ABORT: abort_sistate (cc ctx) sis),
  False.
Proof.
  induction ib; simpl; intros sis k; 
  try (autodestruct; simpl; eauto; intros _ SEXEC; inv SEXEC); intros; eauto.
  - (* seq *)
    intros; eapply IHib1; eauto.
    simpl. eauto.
  - (* cond *)
    destruct b; eauto.
Qed.

Lemma set_sreg_abort ctx dst sv sis rs m sis':
  sem_sistate ctx sis rs m ->
  eval_sval ctx sv = None ->
  set_sreg dst sv sis = Some sis' ->
  abort_sistate ctx sis'.
Proof.
  intros (PRE&MEM&REG).
  unfold abort_sistate, sis_frame, set_sreg; simpl. 
  autodestruct; try_simplify_someHyps.
  right; right.
  exists dst; destruct (Pos.eq_dec dst dst); simpl; try intuition congruence.
Qed.

Lemma sexec_op_abort ctx sis op args dest sis' rs m
  (EVAL: eval_operation (cge ctx) (csp ctx) op rs ## args m = None)
  (SIS: sem_sistate ctx sis rs m)
  (SIS':sexec_op op args dest sis=Some sis')
  : abort_sistate ctx sis'.
Proof.
  exploit set_sreg_svalive; eauto.
  simpl; intuition.
  eapply set_sreg_abort; try eassumption.
  simpl. destruct SIS as (PRE&MEM&REG).
  erewrite eval_list_sval_inj; simpl; auto.
  erewrite op_valid_pointer_eq; eauto.
Qed.

Lemma sexec_load_TRAP_abort ctx chunk addr args dst sis sis' rs m
 (EVAL: forall a, eval_addressing (cge ctx) (csp ctx) addr rs ## args = Some a -> Mem.loadv chunk m a = None)
 (SIS: sem_sistate ctx sis rs m)
 (SIS': sexec_load TRAP chunk addr args dst sis = Some sis')
 : abort_sistate ctx sis'.
Proof.
  exploit set_sreg_svalive; eauto.
  simpl; intuition. 
  eapply set_sreg_abort; eauto.
  simpl. destruct SIS as (PRE&MEM&REG).
  erewrite eval_list_sval_inj; simpl; auto.
  try_simplify_someHyps.
  autodestruct; try_simplify_someHyps.
Qed.

Lemma set_smem_abort ctx sm sis rs m:
  sem_sistate ctx sis rs m ->
  eval_smem ctx sm = None ->
  abort_sistate ctx (set_smem sm sis).
Proof.
  intros (PRE&MEM&REG) NEW.
  unfold abort_sistate; simpl.
  tauto.
Qed.

Lemma sexec_store_abort ctx chunk addr args src sis sis' rs m
 (EVAL: forall a, eval_addressing (cge ctx) (csp ctx) addr rs ## args = Some a -> Mem.storev chunk m a (rs # src) = None)
 (SIS: sem_sistate ctx sis rs m)
 :sexec_store chunk addr args src sis = Some sis' -> abort_sistate ctx sis'.
Proof.
  unfold sexec_store; autodestruct. 
  simpl in *; intros _; intuition; try_simplify_someHyps.
  eapply set_smem_abort; eauto.
  simpl. destruct SIS as (PRE&MEM&REG).
  erewrite eval_list_sval_inj; simpl; auto.
  try_simplify_someHyps.
  intros; rewrite REG; try_simplify_someHyps.
  intros; autodestruct; eauto.
Qed.

Local Hint Resolve sexec_op_abort sexec_load_TRAP_abort sexec_store_abort sexec_final_sfv_exact: core.

Lemma sexec_rec_exact ctx stk ib t s1: forall sis k
  (SEXEC: sem_sstate ctx stk t s1 (sexec_rec ib sis k))
  rs m
  (SIS: sem_sistate (cc ctx) sis rs m)
  (CONT: forall sis', sem_sstate ctx stk t s1 (k sis') -> (abort_sistate (cc ctx) sis') -> False)
  ,
     match iblock_istep_run (cge (cc ctx)) (csp (cc ctx)) ib rs m with
     | Some (out rs' m' (Some fin)) =>
        exists s2, final_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) rs' m' fin t s2 /\ eqlive_states s1 s2
     | Some (out rs' m' None) => exists sis', (sem_sstate ctx stk t s1 (k sis')) /\ (sem_sistate (cc ctx) sis' rs' m')
     | None => False
     end.
Proof.
  induction ib; simpl; intros sis k;
  try (autodestruct; simpl; [ try_simplify_someHyps | intros _ SEXEC; inv SEXEC ]);
  intros; eauto.
  - (* final *)
    inv SEXEC.
    intros; exploit (sem_sistate_determ (cc ctx) sis rs m); eauto.
    intros (REG&MEM); subst.
    exploit (sem_sfval_equiv rs0 rs); eauto.
    intros (s2 & EQUIV & SFV'); eauto.
  - (* Bop *)
     autodestruct; eauto.
  - (* Bload *)
    destruct trap.
    + repeat autodestruct.
      { eexists; split; eauto.
        eapply sexec_load_correct; eauto.
        econstructor; eauto. }
      all:
        intros; eapply CONT; eauto;
        eapply sexec_load_TRAP_abort; eauto;
        intros; try_simplify_someHyps.
    + repeat autodestruct;
      eexists; split; eauto;
      eapply sexec_load_correct; eauto;
      try (econstructor; eauto; fail).
      all: eapply has_loaded_default; auto; try_simplify_someHyps.
  - repeat autodestruct; eauto.
    all: intros; eapply CONT; eauto;
        eapply sexec_store_abort; eauto;
        intros; try_simplify_someHyps.
  - (* Bseq *)
    exploit IHib1; eauto. clear sis SEXEC SIS.
    { simpl; intros; eapply sexec_exclude_abort; eauto. }
    destruct (iblock_istep_run _ _ _ _ _) eqn: ISTEP; auto.
    destruct o.
    destruct _fin eqn: OFIN; simpl; eauto.
    intros (sis1 & SEXEC1 & SIS1).
    exploit IHib2; eauto.
  - (* Bcond *)
    inv SEXEC.
    erewrite eval_scondition_eq in SEVAL; eauto.
    rewrite SEVAL.
    destruct b.
    + exploit IHib1; eauto.
    + exploit IHib2; eauto.
Qed.

(* NB: each execution of a symbolic state (produced from [sexec]) represents a concrete execution
  (sexec is exact).
*)
Theorem sexec_exact ctx stk ib t s1 sinit rs m:
  sem_sistate (cc ctx) sinit rs m ->
  sem_sstate ctx stk t s1 (sexec ib sinit) ->
  exists s2, iblock_step (cge (cc ctx)) stk (cf ctx) (csp (cc ctx)) rs m ib t s2
             /\ eqlive_states s1 s2.
Proof.
  intros; exploit sexec_rec_exact; eauto.
  repeat autodestruct; simpl; try tauto.
  - intros D1 D2 ISTEP (s2 & FSTEP & EQSTEP); subst.
    eexists; split; eauto.
    repeat eexists; eauto.
    erewrite iblock_istep_run_equiv; eauto.
  - intros D1 D2 ISTEP (sis & SEXEC & _); subst.
    inversion SEXEC.
Qed.

(** * High-Level specification of the symbolic simulation test as predicate [match_sexec] *)

Record simu_proof_context {gm: gluemap} := Sctx {
   sge1: BTL.genv;
   sge2: BTL.genv;
   sge_match: forall s, Genv.find_symbol sge1 s = Genv.find_symbol sge2 s;
   ssp: val;
   srs0: regset;
   sm0: mem
}.
Arguments simu_proof_context: clear implicits.

Definition bcctx1 {gm} (ctx: simu_proof_context gm) := Bcctx ctx.(sge1) ctx.(ssp) ctx.(srs0) ctx.(sm0).
Definition bcctx2 {gm} (ctx: simu_proof_context gm) := Bcctx ctx.(sge2) ctx.(ssp) ctx.(srs0) ctx.(sm0).

Definition mk_sfv_ctx {gm} (ctx: simu_proof_context gm) rs m :=
  Sctx gm ctx.(sge1) ctx.(sge2) ctx.(sge_match) ctx.(ssp) rs m.

(* NOTE: we need to mix semantical simulation and syntactic definition on [sfval] in order to abstract 
         the [match_states] of BTL_BlockSimulation.

  Indeed, the [match_states] involves [match_function] in [match_stackframe].
  And, here, we aim to define a notion of simulation for defining [match_function].

  A syntactic definition of the simulation on [sfval] avoids the circularity issue.

*)

Inductive optsv_simu {gm} (ctx: simu_proof_context gm): (option sval) -> (option sval) -> Prop :=
  | Ssome_simu sv1 sv2
      (SIMU: eval_sval (bcctx1 ctx) sv1 = eval_sval (bcctx2 ctx) sv2)
     :optsv_simu ctx (Some sv1) (Some sv2)
  | Snone_simu: optsv_simu ctx None None
  .

Inductive svident_simu {gm} (ctx: simu_proof_context gm): (sval + ident) -> (sval + ident) -> Prop :=
  | Sleft_simu sv1 sv2
      (SIMU: eval_sval (bcctx1 ctx) sv1 = eval_sval (bcctx2 ctx) sv2)
      :svident_simu ctx (inl sv1) (inl sv2)
  | Sright_simu id1 id2
      (IDSIMU: id1 = id2)
      :svident_simu ctx (inr id1) (inr id2)
  .

Definition bargs_simu {gm} (ctx: simu_proof_context gm) (args1 args2: list (builtin_arg sval)): Prop :=
  eval_list_builtin_sval (bcctx1 ctx) args1 = eval_list_builtin_sval (bcctx2 ctx) args2.

Inductive sfv_simu {gm} (ctx: simu_proof_context gm): sfval -> sfval -> Prop :=
  | Sgoto_simu pc: sfv_simu ctx (Sgoto pc) (Sgoto pc)
  | Scall_simu sig ros1 ros2 args1 args2 r pc
      (SVID: svident_simu ctx ros1 ros2)
      (ARGS: eval_list_sval (bcctx1 ctx) args1 = eval_list_sval (bcctx2 ctx) args2)
      :sfv_simu ctx (Scall sig ros1 args1 r pc) (Scall sig ros2 args2 r pc)
  | Stailcall_simu sig ros1 ros2 args1 args2
      (SVID: svident_simu ctx ros1 ros2)
      (ARGS: eval_list_sval (bcctx1 ctx) args1 = eval_list_sval (bcctx2 ctx) args2)
      :sfv_simu ctx (Stailcall sig ros1 args1) (Stailcall sig ros2 args2)
  | Sbuiltin_simu ef lba1 lba2 br pc
      (BARGS: bargs_simu ctx lba1 lba2)
      :sfv_simu ctx (Sbuiltin ef lba1 br pc) (Sbuiltin ef lba2 br pc)
  | Sjumptable_simu sv1 sv2 lpc
      (VAL: eval_sval (bcctx1 ctx) sv1 = eval_sval (bcctx2 ctx) sv2)
      :sfv_simu ctx (Sjumptable sv1 lpc) (Sjumptable sv2 lpc)
  | simu_Sreturn osv1 osv2
      (OPT:optsv_simu ctx osv1 osv2)
      :sfv_simu ctx (Sreturn osv1) (Sreturn osv2)
.

Definition sistate_simu {gm} (ctx: simu_proof_context gm) (sis1 sis2:sistate): Prop :=
  forall rs1 m, sem_sistate (bcctx1 ctx) sis1 rs1 m ->
  exists rs2, sem_sistate (bcctx2 ctx) sis2 rs2 m 
  /\ eqlive_reg (sis_frame sis1) rs1 rs2.

Record si_ok ctx (sis: sistate): Prop := {
  OK_PRE: (sis.(si_pre) ctx);
  OK_SMEM: eval_smem ctx sis.(si_smem) <> None;
  OK_SREG: forall r, sis_frame sis r -> eval_sval ctx (si_sreg sis r) <> None
}.

Lemma sem_si_ok ctx sis rs m:
  sem_sistate ctx sis rs m ->  si_ok ctx sis.
Proof.
  intros (PRE&SMEM&SREG).
  econstructor;
  intuition (try (erewrite SREG in *; eauto); congruence).
Qed.

(* TODO: rename this with a clearer name, like "sinit_from_gi" ? *)
Definition tr_sis_init gi: sistate :=
  {| si_pre := fun ctx => True;
     si_sreg := gi_apply gi;
     si_smem := fSinit 
|}.

Lemma tr_sis_init_correct ctx (gi: glueinv) rs:
  match_gi ctx gi rs ->
  sem_sistate ctx (tr_sis_init gi) rs (cm0 ctx).
Proof.
  unfold tr_sis_init, sem_sistate, sis_frame, match_gi, gi_apply; simpl; intros MATCH; intuition eauto.
  autodestruct; simpl; intros EQ.
  - erewrite <- MATCH; eauto.
  - simpl in *; tauto.
Qed.

Definition tr_sis (sis: sistate) (gi: glueinv): sistate :=
  {| si_pre := fun ctx => (sis.(si_pre) ctx /\ forall r, eval_sval ctx (sis.(si_sreg) r) <> None);  (* cf tr_sis de kvx_work *) 
     si_sreg := fun r => sv_subst (sis.(si_sreg)) (gi_apply gi r); 
     si_smem := sis.(si_smem) |}.

(* TODO remove
Fixpoint tr_sfv_union {gm} (ctx: simu_proof_context gm) lpc sis :=
  match lpc with
  | nil => Some sis
  | pc :: lpc' =>
      match ctx.(sgi)!pc with
      | Some gi => let sis' :=
          {| si_pre := sis.(si_pre);
             si_sreg := (fun r : reg =>
              match sis.(si_sreg) r with
              | Sdead unknown_hid => gi!!r
              | x => x
              end);
             si_smem := sis.(si_smem) |} in
          tr_sfv_union ctx lpc' sis'
      | None => None
      end
  end.
 *)

Inductive gi_sfv (gm: gluemap): glueinv -> sfval -> Prop :=
  | gi_Sgoto pc:
      gi_sfv gm (gm pc) (Sgoto pc)
  | gi_Scall pc sig svid sv r
      (COMPAT: clobbered_compat (gm pc) r):
      gi_sfv gm (gi_remove r (gm pc)) (Scall sig svid sv r pc) 
  | gi_Sbuiltin pc ef bargs br r
      (RES: forall r, reg_builtin_res br = Some r -> clobbered_compat (gm pc) r):
      gi_sfv gm (gi_remove r (gm pc)) (Sbuiltin ef bargs br pc)
  | gi_Stailcall sig svid lsv:
      gi_sfv gm gi_empty (Stailcall sig svid lsv)
  | gi_Sreturn osv:
      gi_sfv gm gi_empty (Sreturn osv)
(*| gi_Sjumptable sis' lpc sv:*)
      (*(forall pc, In pc lpc ->*)
        (*exists gi, gm!pc = Some gi /\*)
        (*(forall r sv, tr_sfv_union (gi r) (sis.(si_sreg) r) sv ->*)
          (*sis' = set_sreg_fct sis (fun r' => if Pos.eq_dec r r' then sv else sis.(si_sreg) r'))*)
      (*) ->*)
      (*gi_sfv ctx sis (Sjumptable sv lpc) sis'.*)
  .

Inductive match_sstates (gm: gluemap): sstate -> sstate -> Prop :=
  | match_Sfinal_st sis gi sfv sis'
      (GISFV: gi_sfv gm gi sfv)
      (SIS': sis' = tr_sis sis gi)
      (GIOK: forall ctx r, sis'.(si_pre) ctx -> eval_sval ctx (si_sreg sis' r) <> None)
      : match_sstates gm (Sfinal sis sfv) (Sfinal sis' sfv)
  | match_Scond_st st cond args ifso ifso' ifnot ifnot'
      (MSS_SO: match_sstates gm ifso ifso')
      (MSS_NOT: match_sstates st ifnot ifnot')
      : match_sstates gm (Scond cond args ifso ifnot) (Scond cond args ifso' ifnot')
  | match_Sabort_st:
      match_sstates gm Sabort Sabort
    .

(* Symbolic simulation modulo live registers
*)
Definition match_sexec_live {gm} (ctx: simu_proof_context gm) (st1 st2:sstate): Prop :=
  forall sis1 sfv1, 
    get_soutcome (bcctx1 ctx) st1 = Some (sout sis1 sfv1) -> 
    si_ok (bcctx1 ctx) sis1 ->
    exists sis2 sfv2, get_soutcome (bcctx2 ctx) st2 = Some (sout sis2 sfv2)
                   /\ (forall r, sis_frame sis1 r -> sis_frame sis2 r)
                   /\ sistate_simu ctx sis1 sis2
                   /\ (forall rs m, sem_sistate (bcctx1 ctx) sis1 rs m -> sfv_simu ctx sfv1 sfv2)
  .

(* Symbolic simulation modulo gluing invariants *)
Definition match_sexec_gi gm ib1 ib2 pc: Prop := forall (ctx: simu_proof_context gm),
  exists st1, match_sstates gm (sexec ib1 sis_init) st1 /\
  match_sexec_live ctx st1 (sexec ib2 (tr_sis_init (gm pc))).

(** * Preservation properties under a [simu_proof_context] *)

Section SymbValPreserved.

Variable gm: gluemap.

Hypothesis ctx: simu_proof_context gm.
Local Hint Resolve sge_match: core.

Lemma eval_sval_preserved sv:
  eval_sval (bcctx1 ctx) sv = eval_sval (bcctx2 ctx) sv.
Proof.
  induction sv using sval_mut with (P0 := fun lsv => eval_list_sval (bcctx1 ctx) lsv = eval_list_sval (bcctx2 ctx) lsv)
  (P1 := fun sm => eval_smem (bcctx1 ctx) sm = eval_smem (bcctx2 ctx) sm); simpl in *; auto.
  + rewrite IHsv; clear IHsv. destruct (eval_list_sval _ _); auto.
    erewrite eval_operation_preserved; eauto.
  + rewrite IHsv0; clear IHsv0. 
    autodestruct; intros.
    erewrite IHsv; do 2 autodestruct;
    erewrite eval_addressing_preserved; eauto.
  + rewrite IHsv; clear IHsv. destruct (eval_sval _ _); auto.
    rewrite IHsv0; auto.
  + rewrite IHsv0; clear IHsv0. destruct (eval_list_sval _ _); auto.
    erewrite eval_addressing_preserved; eauto.
    destruct (eval_addressing _ _ _ _); auto.
    rewrite IHsv; clear IHsv. destruct (eval_smem _ _); auto.
    rewrite IHsv1; auto.
Qed.

Lemma list_sval_eval_preserved lsv: 
  eval_list_sval (bcctx1 ctx) lsv = eval_list_sval (bcctx2 ctx) lsv.
Proof.
  induction lsv; simpl in *; auto.
  rewrite eval_sval_preserved. destruct (eval_sval _ _); auto.
  rewrite IHlsv; auto.
Qed.

Lemma smem_eval_preserved sm: 
  eval_smem (bcctx1 ctx) sm = eval_smem (bcctx2 ctx) sm.
Proof.
  induction sm; simpl in *; auto.
  rewrite list_sval_eval_preserved. destruct (eval_list_sval _ _); auto.
  erewrite eval_addressing_preserved; eauto.
  destruct (eval_addressing _ _ _ _); auto.
  rewrite IHsm; clear IHsm. destruct (eval_smem _ _); auto.
  rewrite eval_sval_preserved; auto.
Qed.

Lemma eval_builtin_sval_preserved sv:
   eval_builtin_sval (bcctx1 ctx) sv = eval_builtin_sval (bcctx2 ctx) sv.
Proof.
  induction sv; simpl in *; auto.
  all: try (erewrite eval_sval_preserved by eauto); trivial.
  all: erewrite IHsv1 by eauto; erewrite IHsv2 by eauto; reflexivity.
Qed.

Lemma eval_list_builtin_sval_preserved lsv:
   eval_list_builtin_sval (bcctx1 ctx) lsv = eval_list_builtin_sval (bcctx2 ctx) lsv.
Proof.
  induction lsv; simpl in *; auto.
  erewrite eval_builtin_sval_preserved by eauto.
  erewrite IHlsv by eauto.
  reflexivity.
Qed.

Lemma eval_scondition_preserved cond lsv:
  eval_scondition (bcctx1 ctx) cond lsv = eval_scondition (bcctx2 ctx) cond lsv.
Proof.
  unfold eval_scondition.
  rewrite list_sval_eval_preserved. destruct (eval_list_sval _ _); auto.
Qed.


Lemma match_gi_preserved gi rs:
  match_gi (bcctx1 ctx) gi rs -> match_gi (bcctx2 ctx) gi rs.
Proof.
  unfold match_gi; intros MATCH r sv. rewrite <- eval_sval_preserved; eauto.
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

