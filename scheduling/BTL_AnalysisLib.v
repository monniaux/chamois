Require Import ZArith List Maps Coqlib Lattice.
Require Import AST BTL Registers Op.
Require Import Linking Values Integers Memory Events Globalenvs.
Require RTL ValueDomain.
Require Kildall MultiFixpoint.

Section BINARY_TREE.

Inductive binary_tree (A : Type) :=
| binary_tree_leaf : A -> binary_tree A
| binary_tree_split : binary_tree A -> binary_tree A -> binary_tree A.
Global Arguments binary_tree_leaf {A}.
Global Arguments binary_tree_split {A}.

Fixpoint binary_tree_fold {A B : Type} (f : A -> B -> B)
         (tr : binary_tree A) (b0 : B) :=
  match tr with
  | binary_tree_leaf a => f a b0
  | binary_tree_split l r =>
      binary_tree_fold f l (binary_tree_fold f r b0)
  end.

Fixpoint apply_at_leaves {A B : Type} (f : A -> binary_tree B)
         (tree : binary_tree A) :=
  match tree with
  | binary_tree_leaf a => f a
  | binary_tree_split l r =>
    binary_tree_split (apply_at_leaves f l) (apply_at_leaves f r)
  end.

Fixpoint match_tree {A : Type} (P : A -> Prop) (tr : binary_tree A) :=
  match tr with
  | binary_tree_leaf l => P l
  | binary_tree_split l r =>
      match_tree P l \/ match_tree P r
  end.

Fixpoint mapi_rec (x : Z.t) {A B : Type} (f : Z.t -> A -> B) (l:list A) : list B :=
    match l with
      | nil => nil
      | a :: t => (f x a) :: (mapi_rec (Z.succ x) f t)
    end.

Definition mapi := @mapi_rec 0%Z.
Global Arguments mapi {A} {B}.

Lemma list_nth_z_mapi_rec:
  forall {A B : Type} l (f : Z -> A -> B) z z0 (x : A)
         (NTH : (list_nth_z l z) = Some x),
    list_nth_z (mapi_rec z0 f l) z = Some (f (z0 + z)%Z x).
Proof.
  induction l; cbn; intros.
  discriminate.
  destruct (zeq z 0) as [ZERO | OTHER].
  { subst z.
    rewrite Z.add_0_r.
    congruence.
  }
  rewrite IHl with (x := x) by assumption.
  f_equal. f_equal.
  lia.
Qed.

Lemma list_nth_z_mapi:
  forall {A B : Type} l (f : Z -> A -> B) z (x : A)
         (NTH : (list_nth_z l z) = Some x),
    list_nth_z (mapi f l) z = Some (f z x).
Proof.
  unfold mapi.
  intros.
  erewrite list_nth_z_mapi_rec by eassumption.
  rewrite Z.add_0_l.
  reflexivity.
Qed.

Fixpoint flatten_outcomes_rec
           { T : Type} (t : binary_tree (list T)) (already : list T) : list T :=
  match t with
  | binary_tree_leaf l => List.rev_append l already
  | binary_tree_split l r =>
      flatten_outcomes_rec l (flatten_outcomes_rec r already)
  end.

Lemma In_rev_append:
  forall {T} l1 l2 x, In (x : T) (List.rev_append l1 l2) <-> In x l1 \/ In x l2.
Proof.
  induction l1; intros; cbn.
  tauto.
  split; intro IN.
  { apply IHl1 in IN.
    cbn in IN.
    tauto.
  }
  pose proof (IHl1 (a :: l2) x) as Z.
  cbn in Z.
  tauto.
Qed.

Lemma apply_match_tree:
  forall {A B : Type} (P : A -> Prop) (Q : B -> Prop) (f : A -> binary_tree B)
         (MAP : forall x, P x -> match_tree Q (f x))
         tr
         (EX : match_tree P tr),
    match_tree Q (apply_at_leaves f tr).
Proof.
  induction tr; cbn; intros; intuition.
Qed.
    
Lemma In_binary_tree_flatten_outcomes_rec :
  forall { T : Type } 
         (t : binary_tree (list T))
         (already : list T)
         (x : T),
      In x (flatten_outcomes_rec t already) <->
         match_tree (In x) t \/ In x already.
Proof.
  induction t; cbn; intros.
  { apply In_rev_append. }
  rewrite IHt1.
  rewrite IHt2.
  tauto.
Qed.

Definition flatten_outcomes
           { T : Type} (t : binary_tree (list T)) :=
  flatten_outcomes_rec t nil.

Lemma In_binary_tree_flatten_outcomes :
  forall { T : Type }
         (t : binary_tree (list T))
         (x : T),
      In x (flatten_outcomes t) <->
         match_tree (In x) t.
Proof.
  intros.
  unfold flatten_outcomes.
  rewrite In_binary_tree_flatten_outcomes_rec.
  cbn.
  tauto.
Qed.

Definition In_tree {T : Type} (l0 : T) : binary_tree T -> Prop :=
  match_tree (fun l => l = l0).

End BINARY_TREE.

Definition ghost_env := ValueDomain.block_classification.  

Module Type AADomain.
  Declare Module VA : SEMILATTICE_WITH_WIDENING.
 
  Parameter astate : Type.
  Parameter Astate : astate -> VA.t.
  Parameter filter_astate: VA.t -> option astate.
  Axiom filter_astate_bot: filter_astate VA.bot = None.
  Axiom filter_iff_Astate: forall s s', filter_astate s = Some s' <-> s = Astate s'.
  Axiom filter_ge: forall s s', VA.ge s s' -> filter_astate s = None -> filter_astate s' = None.

  (* default value used if the analysis fails*)
  Parameter default_top : VA.t.
  Axiom ge_default_top: forall s', VA.ge default_top s'.

  Parameter entry_state : function -> VA.t.

  (* Information about the program that can be used by the transfer functions *)
  Parameter prog_info : Type.
  Parameter get_prog_info : program -> prog_info.
 
  Parameter transfer_op        : prog_info -> operation -> list reg -> reg ->
                                 astate -> VA.t.
  Parameter transfer_load      : prog_info -> trapping_mode -> memory_chunk -> addressing -> list reg -> reg ->
                                 astate -> VA.t.
  Parameter transfer_store     : prog_info -> memory_chunk -> addressing -> list reg -> reg ->
                                 astate -> VA.t.
  Parameter transfer_condition : prog_info -> condition -> list reg ->
                                 astate -> VA.t * VA.t.
  Parameter transfer_call      : prog_info -> list reg -> reg ->
                                 astate -> VA.t.
  Parameter transfer_builtin   : prog_info -> external_function -> list (builtin_arg reg) -> builtin_res reg ->
                                 astate -> VA.t.
  Parameter transfer_jumpi     : prog_info -> reg -> int ->
                                 astate -> VA.t.

  (* widening points *)
  Parameter widen_node : function -> RTL.node -> bool.

  (** Semantics *)

  Parameter asmatch : prog_info -> genv -> ghost_env -> block(*sp*) -> RTL.regset -> mem -> astate -> Prop.

  Parameter valid_callstate : prog_info -> genv -> ghost_env -> mem -> list val -> Prop.

  Parameter valid_returnstate : prog_info -> genv -> ghost_env -> mem -> val -> Prop.

  Parameter succ_state : prog_info -> genv -> block(*bound*) ->
                         ghost_env -> mem ->
                         ghost_env -> mem -> Prop.
                                            
  
  Axiom asmatch_ge: forall pi ge gh sp rs m s0 s1,
    VA.ge (Astate s1) (Astate s0) ->
    asmatch pi ge gh sp rs m s0 ->
    asmatch pi ge gh sp rs m s1.

  Axiom succ_state_refl : forall pi ge bd gh m,
    succ_state pi ge bd gh m gh m.

  Axiom succ_state_trans : forall pi ge bd gh0 m0 gh1 m1 gh2 m2,
    succ_state pi ge bd gh0 m0 gh1 m1 ->
    succ_state pi ge bd gh1 m1 gh2 m2 ->
    succ_state pi ge bd gh0 m0 gh2 m2.

  Axiom initial_valid_callstate: forall prog f m _bc cu
    (INIT : initial_state prog (Callstate nil f nil m _bc))
    (LINK : linkorder cu prog),
    exists gh, valid_callstate (get_prog_info cu) (Genv.globalenv prog) gh m nil.

  Axiom sound_tailcall: forall pi ge gh sp m lo hi m' rs aa args
    (MATCH : asmatch pi ge gh sp rs m aa)
    (MEM : Mem.free m sp lo hi = Some m'),
    exists gh',
      valid_callstate pi ge gh' m' (rs ## args) /\
      (forall gh1 m1, succ_state pi ge (Mem.nextblock m') gh' m' gh1 m1 ->
                      succ_state pi ge sp gh m gh1 m1).

  Axiom sound_return: forall pi ge gh sp m lo hi m' rs aa or
    (MATCH : asmatch pi ge gh sp rs m aa)
    (MEM : Mem.free m sp lo hi = Some m'),
    exists gh',
      valid_returnstate pi ge gh' m' (regmap_optget or Vundef rs) /\
      succ_state pi ge sp gh m gh' m'.

  Axiom sound_external_call: forall pi ge gh m args ef t res m'
    (VCS : valid_callstate pi ge gh m args)
    (EXTCALL : external_call ef ge args m t res m'),
    exists gh',
      valid_returnstate pi ge gh' m' res /\
      succ_state pi ge (Mem.nextblock m) gh m gh' m'.

  Axiom function_init: forall pi ge gh m args f m' sp
    (VCS : valid_callstate pi ge gh m args)
    (ALLOC: Mem.alloc m 0 (fn_stacksize f) = (m', sp)),
    exists aa gh',
      entry_state f = Astate aa /\
      asmatch pi ge gh' sp (RTL.init_regs args (fn_params f)) m' aa /\
      succ_state pi ge sp gh m gh' m'.


  Axiom transfer_op_correct: forall pi ge gh sp rs m s0 op args res v
    (MATCH : asmatch pi ge gh sp rs m s0)
    (EVAL  : eval_operation ge (Vptr sp Ptrofs.zero) op rs ## args m = Some v),
    exists s1,
      transfer_op pi op args res s0 = Astate s1 /\
      asmatch pi ge gh sp (rs#res <- v) m s1.

  Axiom transfer_load_correct: forall pi ge gh sp rs m s0 _bc trap chunk addr args aaddr res v
    (MATCH : asmatch pi ge gh sp rs m s0)
    (LOAD  : has_loaded ge (Vptr sp Ptrofs.zero) _bc rs m chunk addr args aaddr v trap),
    exists s1,
      transfer_load pi trap chunk addr args res s0 = Astate s1 /\
      asmatch pi ge gh sp (rs#res <- v) m s1.

  Axiom transfer_store_correct: forall pi ge gh sp rs m s0 chunk addr args a src m'
    (MATCH : asmatch pi ge gh sp rs m s0)
    (EVAL  : eval_addressing ge (Vptr sp Ptrofs.zero) addr rs##args = Some a)
    (STORE : Mem.storev chunk m a rs # src = Some m'),
    exists s1,
      transfer_store pi chunk addr args src s0 = Astate s1 /\
      asmatch pi ge gh sp rs m' s1 /\
      succ_state pi ge sp gh m gh m'.

  Axiom transfer_condition_correct: forall pi ge gh sp rs m s0 cond args b
    (MATCH : asmatch pi ge gh sp rs m s0)
    (EVAL : eval_condition cond rs ## args m = Some b),
    exists s1,
      (let (sso, snot) := transfer_condition pi cond args s0 in
       if b then sso else snot) = Astate s1 /\
      asmatch pi ge gh sp rs m s1.

  Axiom transfer_call_correct: forall pi ge gh sp rs m s0 args res
    (MATCH : asmatch pi ge gh sp rs m s0),
    exists gh_ce0,
      valid_callstate pi ge gh_ce0 m (rs ## args) /\
    forall gh_ce1 m' vres,
      valid_returnstate pi ge gh_ce1 m' vres ->
      succ_state pi ge (Mem.nextblock m) gh_ce0 m gh_ce1 m' ->
    exists s1 gh_cr1,
      transfer_call pi args res s0 = Astate s1 /\
      asmatch pi ge gh_cr1 sp (rs # res <- vres) m' s1 /\
      succ_state pi ge sp gh m gh_cr1 m'.

  Axiom transfer_builtin_correct: forall pi ge gh sp rs m s0 args vargs ef t vres m' res
    (MATCH : asmatch pi ge gh sp rs m s0)
    (EVAL  : eval_builtin_args ge (fun r : positive => rs # r) (Vptr sp Ptrofs.zero) m args vargs)
    (CALL  : external_call ef ge vargs m t vres m'),
    exists s1 gh',
      transfer_builtin pi ef args res s0 = Astate s1 /\
      asmatch pi ge gh' sp (regmap_setres res vres rs) m' s1 /\
      succ_state pi ge sp gh m gh' m'.

  Axiom transfer_jumpi_correct: forall pi ge gh sp rs m s0 arg i
    (MATCH : asmatch pi ge gh sp rs m s0)
    (R_EQ : rs # arg = Vint i),
    exists s1,
      transfer_jumpi pi arg i s0 = Astate s1 /\
      asmatch pi ge gh sp rs m s1.

End AADomain.

Module BTL_AbstractAnalysis (NS : Kildall.NODE_SET) (D : AADomain).
  Include D.

  Module DS := MultiFixpoint.Solver(NS)(D.VA).

Definition outcome :=  (VA.t * (option final))%type.
Definition outcomes := binary_tree outcome.

Definition apply_on_outcomes (f : astate -> outcomes):=
  apply_at_leaves
  (fun (oc : outcome) =>
     let (s, final) := oc in
     match filter_astate s with
     | None => binary_tree_leaf oc
     | Some s =>
         match final with
         | Some _ => binary_tree_leaf oc
         | None => f s
         end
     end).

Fixpoint transfer_iblock (pi: prog_info) (ib : iblock) (s : astate) : outcomes :=
  match ib with
  | BF fi _ => binary_tree_leaf (Astate s, Some fi)
  | Bnop  _ => binary_tree_leaf (Astate s, None)
  | Bop op args res _ =>
      binary_tree_leaf (transfer_op pi op args res s, None)
  | Bload trap chunk addr args _ dst _ =>
      binary_tree_leaf (transfer_load pi trap chunk addr args dst s, None)
  | Bstore chunk addr args _ src _ =>
      binary_tree_leaf (transfer_store pi chunk addr args src s, None)
  | Bseq b1 b2 =>
      apply_on_outcomes (transfer_iblock pi b2)
                        (transfer_iblock pi b1 s)
  | Bcond cond args ifso ifnot _ =>
      let (sso, snot) := transfer_condition pi cond args s in
      match filter_astate sso, filter_astate snot with
      | None,      None => binary_tree_leaf (VA.bot, None)
      | Some sso,  None => transfer_iblock pi ifso sso
      | None, Some snot => transfer_iblock pi ifnot snot
      | Some sso, Some snot =>
          binary_tree_split (transfer_iblock pi ifso  sso)
                            (transfer_iblock pi ifnot snot)
      end
  end.

Definition final_outcome := (exit * VA.t)%type.
Definition final_outcomes := binary_tree (list final_outcome).

Definition transfer_final (pi: prog_info) (fi : final) (s : astate): list final_outcome :=
  match fi with
  | Bgoto exit => (exit, Astate s) :: nil
  | Breturn arg => nil
  | Bcall sig reg_ident args res exit =>
      (exit, transfer_call pi args res s) :: nil
  | Btailcall sig reg_ident args => nil
  | Bbuiltin ef args res exit =>
      (exit, transfer_builtin pi ef args res s) :: nil
  | Bjumptable arg exits =>
      mapi (fun i exit => (exit, transfer_jumpi pi arg (Int.repr i) s)) exits
  end.

Definition transfer_block (pi: prog_info) (ib : iblock) (s : astate): final_outcomes :=
  apply_at_leaves
    (fun (oc : outcome) =>
       let (s, ofi) := oc in
       binary_tree_leaf
         (match ofi with
          | Some fi =>
              match filter_astate s with
              | None   => nil
              | Some s => transfer_final pi fi s
              end
          | None => nil
          end))
    (transfer_iblock pi ib s).

Definition flat_transfer_block (pi: prog_info) (ibi : iblock_info) (s : astate) : list final_outcome :=
   flatten_outcomes (transfer_block pi ibi.(entry) s).

Definition transfer (pi: prog_info) (co : code) (n : positive) (va : VA.t) : list final_outcome :=
  match filter_astate va with
  | None => nil
  | Some s =>
      match PTree.get n co with
      | Some ibi => flat_transfer_block pi ibi s
      | None => nil
      end
  end.

(* FIXME? using [D.VA.t] instead of [VA.t] is necessary for the extraction *)
Definition analyze (pi : prog_info) (f : function) : PMap.t D.VA.t :=
  match
    DS.solution_opt (widen_node f)
                    (transfer pi f.(fn_code))
                    ((f.(fn_entrypoint), entry_state f)::nil)
  with
  | Some solution => solution
  | None => PMap.init default_top
  end.

Section SOUNDNESS.

Lemma filter_Astate [s s']:
  filter_astate s = Some s' ->
  s = Astate s'.
Proof.
  apply filter_iff_Astate.
Qed.

Lemma Astate_filter s:
  filter_astate (Astate s) = Some s.
Proof.
  apply filter_iff_Astate. reflexivity.
Qed.

Lemma Astate_inj s s'
  (H : Astate s = Astate s'):
  s = s'.
Proof.
  apply (f_equal filter_astate) in H.
  rewrite !Astate_filter in H; injection H; auto.
Qed.

Section ANALYSIS.

Lemma transfer_strict pi co n:
  transfer pi co n VA.bot = nil.
Proof.
  unfold transfer. rewrite filter_astate_bot. reflexivity.
Qed.

Lemma analyze_successor [pi f n s ibi n' s']
  (ANALYZE : (analyze pi f)!!n = Astate s)
  (AT : f.(fn_code)!n = Some ibi)
  (IN : In (n', s') (flat_transfer_block pi ibi s)):
  VA.ge (analyze pi f)!!n' s'.
Proof.
  unfold analyze in *; intros.
  destruct DS.solution_opt eqn:SOL.
    2:{ rewrite PMap.gi. apply ge_default_top. }
  pose proof (DS.solution_stable _ _ (transfer_strict _ _) _ _ SOL) as STABLE.
  apply STABLE with (n := n).
  unfold transfer.
  rewrite ANALYZE, AT, Astate_filter.
  exact IN.
Qed.

Lemma analyze_entrypoint [pi ge gh sp e m f s0]
  (ENTRY: entry_state f = Astate s0)
  (MATCH: asmatch pi ge gh sp e m s0):
  exists s1,
    (analyze pi f)!!(fn_entrypoint f) = Astate s1 /\
    asmatch pi ge gh sp e m s1.
Proof.
  set (res := (analyze pi f)!!(fn_entrypoint f)).
  assert (A : VA.ge res (entry_state f)). {
    unfold res, analyze.
    destruct DS.solution_opt as [res'|] eqn:FIX.
    - eapply DS.solution_includes_initial. eassumption.
      constructor. reflexivity.
    - rewrite PMap.gi. apply ge_default_top.
  }
  rewrite ENTRY in A.
  destruct (filter_astate res) as [s1|] eqn:ANALYZE'.
    2:{ exfalso.
        exploit filter_ge; eauto.
        rewrite Astate_filter; discriminate 1. }
  rewrite (filter_Astate ANALYZE') in *.
  exists s1; split. reflexivity.
  eapply asmatch_ge in A; eauto.
Qed.

Lemma analyze_succ [pi ge gh sp e m f n s0 ibi n' s1]
  (ANALYZE : (analyze pi f)!!n = Astate s0)
  (AT : f.(fn_code)!n = Some ibi)
  (IN : In (n', Astate s1) (flat_transfer_block pi ibi s0))
  (MATCH : asmatch pi ge gh sp e m s1):
  exists s2,
     (analyze pi f)!!n' = Astate s2 /\
     asmatch pi ge gh sp e m s2.
Proof.
  intros.
  pose proof (analyze_successor ANALYZE AT IN) as SUCC.
  destruct (filter_astate (analyze pi f) # n') as [s2|] eqn:ANALYZE'.
  2:{ exfalso.
      exploit filter_ge; eauto.
      rewrite Astate_filter; discriminate 1. }
  apply filter_Astate in ANALYZE'; rewrite ANALYZE' in *.
  exists s2; split. reflexivity.
  eapply asmatch_ge in SUCC; eauto.
Qed.

End ANALYSIS.

Section ISTEP.
Variable pi: prog_info.
Variable ge: genv.
Variable gh: ghost_env.
Variable sp: block.

Local Notation amatch := (asmatch pi ge gh sp).

Definition match_outcomes e m (ofi : option final) : outcomes -> Prop :=
  match_tree
    (fun l : outcome  =>
       let (s, ofi') := l in
       match filter_astate s with
       | Some s => amatch e m s /\ ofi = ofi'
       | None   => False
       end).

Lemma match_outcomes_iff_exists e m ofi tr:
  match_outcomes e m ofi tr <->
  exists s,
    In_tree (Astate s, ofi) tr /\ amatch e m s.
Proof.
  induction tr; cbn.
  - case a as (v & ofi').
    case (filter_astate v) as [s|] eqn:FLT.
    + apply filter_Astate in FLT; subst v.
      split; [intros (? & <-)
             |intros (? & EQ & ?); injection EQ as EQ ->; apply Astate_inj in EQ as ->];
             eauto.
    + split; [intros []|intros (? & EQ & _)].
      revert FLT; injection EQ as -> _.
      rewrite Astate_filter; discriminate 1.
  - rewrite IHtr1. rewrite IHtr2.
    clear IHtr1. clear IHtr2.
    split; [intros [[s]|[s]]|intros (s & [|] & ?); [left|right]]; exists s; tauto.
Qed.

Lemma match_apply_on_outcomes1 oc1 f2 e1 m1 fi1
    (MATCH1 : match_outcomes e1 m1 (Some fi1) oc1):
    match_outcomes e1 m1 (Some fi1) (apply_on_outcomes f2 oc1).
Proof.
  induction oc1; cbn; intros.
  - destruct a as (s1, ofi1).
    revert MATCH1. unfold match_outcomes; simpl.
    case (filter_astate s1) eqn:FLT. 2:contradiction.
    intros (MATCH & <-); simpl; rewrite FLT; tauto.
  - destruct MATCH1 as [MATCH1_LEFT | MATCH1_RIGHT].
    + left.  apply IHoc1_1; auto.
    + right. apply IHoc1_2; auto.
Qed.

Lemma match_apply_on_outcomes2 oc1 f2 e1 m1 e2 m2 ofi2
    (MATCH1 : match_outcomes e1 m1 None oc1)
    (MATCH2 : forall s1, amatch e1 m1 s1 ->
                match_outcomes e2 m2 ofi2 (f2 s1)):
    match_outcomes e2 m2 ofi2 (apply_on_outcomes f2 oc1).
Proof.
  induction oc1; cbn; intros.
  - destruct a as (s1, ofi1).
    revert MATCH1. unfold match_outcomes; simpl.
    case (filter_astate s1) eqn:FLT. 2:contradiction.
    intros (MATCH & <-); simpl.
    apply MATCH2; exact MATCH.
  - destruct MATCH1 as [MATCH1_LEFT | MATCH1_RIGHT].
    + left.  apply IHoc1_1; auto.
    + right. apply IHoc1_2; auto.
Qed.

Lemma transfer_iblock_correct _bc ib e m e' m' ofi
  (STEP : iblock_istep ge (Vptr sp Ptrofs.zero) _bc e m ib e' m' ofi):
  forall s (MATCH : amatch e m s),
    match_outcomes e' m' ofi (transfer_iblock pi ib s) /\
    succ_state pi ge sp gh m gh m'.
Proof.
  Local Ltac slv := rewrite Astate_filter; intuition auto using succ_state_refl.
  induction STEP; cbn; intros.
  - slv.
  - slv.
  - eapply transfer_op_correct    in EVAL  as (s1 & -> & ?); eauto. slv.
  - eapply transfer_load_correct  in LOAD  as (s1 & -> & ?); eauto. slv.
  - eapply transfer_store_correct in STORE as (s1 & -> & ?); eauto. slv.
  - case (IHSTEP _ MATCH) as (IH & SUCC). split. 2:exact SUCC.
    apply match_apply_on_outcomes1.
    apply IH; auto.
  - case (IHSTEP1 _ MATCH) as (IH1 & SUCC1).
    split.
    + eapply match_apply_on_outcomes2.
      * exact IH1.
      * apply IHSTEP2.
    + apply match_outcomes_iff_exists in IH1 as (s1 & _ & MATCH1).
      case (IHSTEP2 _ MATCH1) as (_ & SUCC2).
      eapply succ_state_trans; eauto.
  - eapply transfer_condition_correct in EVAL as TR; eauto. case TR as (s1 & TR & MATCH1).
    specialize (IHSTEP _ MATCH1) as (IH & SUCC).
    split. 2:exact SUCC.
    destruct transfer_condition as (sso, snot).
    destruct b; rewrite TR, Astate_filter; case filter_astate as [?|] in |-*; cbn; tauto.
Qed.

End ISTEP.

Section STEP.
Variable pi: prog_info.
Variable ge: genv.

Local Notation amatch := (asmatch pi ge).

Inductive sound_stack : ghost_env -> list stackframe -> mem -> block -> Prop :=
  | sound_stack_nil
        gh m bound:
        sound_stack gh nil m bound
  | sound_stack_call
        gh res f sp pc e stk m bound
        (MATCH : forall gh_ce1 m' vres
                   (VRS : valid_returnstate pi ge gh_ce1 m' vres)
                   (SUCC : succ_state pi ge bound gh m gh_ce1 m'),
                 exists aa gh1,
                   (analyze pi f) !! pc = Astate aa /\
                   amatch gh1 sp (e#res <- vres) m' aa /\
                   sound_stack gh1 stk m' sp):
        sound_stack gh (Stackframe res f (Vptr sp Ptrofs.zero) pc e :: stk) m bound.

Inductive sound_state_base (gh : ghost_env) : state -> Prop :=
  | sound_regular_state
        stk f sp pc e m _bc aa
        (STK   : sound_stack gh stk m sp)
        (AN    : (analyze pi f)!!pc = Astate aa)
        (MATCH : amatch gh sp e m aa):
      sound_state_base gh (State stk f (Vptr sp Ptrofs.zero) pc e m _bc)
  | sound_call_state
        stk fd args m _bc
        (STK  : sound_stack gh stk m (Mem.nextblock m))
        (VCS  : valid_callstate pi ge gh m args):
      sound_state_base gh (Callstate stk fd args m _bc)
  | sound_return_state
        stk v m bound _bc
        (STK  : sound_stack gh stk m bound)
        (VRS  : valid_returnstate pi ge gh m v):
      sound_state_base gh (Returnstate stk v m _bc).

Lemma sound_stack_succ_imp [gh gh' stk m m' bound bound']
  (STACK : sound_stack gh stk m bound)
  (IMP : forall gh1 m1, succ_state pi ge bound' gh' m' gh1 m1 -> succ_state pi ge bound gh m gh1 m1):
  sound_stack gh' stk m' bound'.
Proof.
  inversion STACK; constructor; intros; eauto.
Qed.

Lemma sound_stack_succ [gh gh' stk m m' bound]
  (SUCC : succ_state pi ge bound gh m gh' m')
  (STACK : sound_stack gh stk m bound):
  sound_stack gh' stk m' bound.
Proof.
  eapply sound_stack_succ_imp; eauto using succ_state_trans.
Qed.


Lemma sound_succ_state gh pc s0 ibi s1  stk f sp pc' e' m' _bc
  (ANALYZE : (analyze pi f)!!pc = Astate s0)
  (AT : f.(fn_code)!pc = Some ibi)
  (IN : In (pc', Astate s1) (flat_transfer_block pi ibi s0))
  (MATCH : amatch gh sp e' m' s1)
  (STACK : sound_stack gh stk m' sp):
  sound_state_base gh (State stk f (Vptr sp Ptrofs.zero) pc' e' m' _bc).
Proof.
  intros. exploit analyze_succ; eauto. intros (s2 & AN & AM).
  econstructor; eauto.
Qed.

Lemma propagate_to_final ib fin s0 s1 x
    (MID : match_tree (fun l : outcome => l = (Astate s1, Some fin))
                      (transfer_iblock pi (entry ib) s0))
    (END : In x (transfer_final pi fin s1)):
    In x (flat_transfer_block pi ib s0).
Proof.
  unfold flat_transfer_block.
  rewrite In_binary_tree_flatten_outcomes.
  unfold transfer_block.
  apply apply_match_tree with (P := (fun l : outcome => l = (Astate s1, Some fin))).
  - intros. subst; rewrite Astate_filter. exact END.
  - assumption.
Qed.


Definition final_preserv_gh (f : final) : bool :=
  match f with
  | Bgoto _ | Bjumptable _ _ => true
  | _ => false
  end.

Lemma sound_step_base_exec_iblock stack f sp pc rs m _bc0 _bc1 _bc2 trace gh ib rs' m' fin st'
  (SOUND: sound_state_base gh (State stack f sp pc rs m _bc0))
  (PC: (fn_code f) ! pc = Some ib)
  (ISTEP: iblock_istep ge sp _bc1 rs m (entry ib) rs' m' (Some fin))
  (FINAL: final_step ge stack f sp rs' m' _bc2 fin trace st'):
  if final_preserv_gh fin
  then sound_state_base gh st'
  else exists gh', sound_state_base gh' st'.
Proof.
  inv SOUND.
  eapply transfer_iblock_correct in ISTEP as (MATCH_ISTEP & SUCC); eauto.
  rewrite match_outcomes_iff_exists in MATCH_ISTEP.
  case MATCH_ISTEP as (aa' & IN' & MATCH').
  unfold In_tree in IN'.
  eapply sound_stack_succ in STK; eauto. clear SUCC.
  clear MATCH.
  inversion FINAL; subst; simpl; try rename bc' into _bc'.
  - (* goto *)
    eapply sound_succ_state; eauto.
    eapply propagate_to_final; eauto.
    left. reflexivity.

  - (* return *)
    inv H.
    ecase sound_return as (gh' & VRS & SUCC); eauto.
    exists gh'; econstructor; eauto.
    eapply sound_stack_succ; eauto.
  
  - (* call *)
    eapply propagate_to_final in IN'.
      2:{ cbn. left. reflexivity. }
    ecase transfer_call_correct as (gh_ce0 & VCS & RT); eauto.
    exists gh_ce0; constructor; eauto.
    econstructor.
    intros gh_ce1 m_ce1 vres VRS SUCC.
    ecase RT as (s1 & gh_cr1 & TR & MATH_CR1 & SUCC1); eauto.
    rewrite TR in IN'.
    eapply (sound_stack_succ SUCC1) in STK.
    ecase analyze_succ as (s1' & -> & MATCH_CR1'); eauto.

  - (* tailcall *)
    inv H1.
    ecase sound_tailcall as (gh' & VCS & IMP); eauto.
    exists gh'; constructor; eauto.
    exact (sound_stack_succ_imp STK IMP).

  - (* builtin *)
    eapply propagate_to_final in IN'.
      2:{ simpl. left. reflexivity. }
    ecase transfer_builtin_correct as (aa2 & gh' & TR & MATCH2 & SUCC); eauto.
    rewrite TR in IN'.
    ecase analyze_succ as (s2 & ? & ?); eauto.
    exists gh'; econstructor; eauto.
    eapply sound_stack_succ; eauto.

  - (* jumptable *)
    eapply propagate_to_final in IN'.
      2:{ simpl.
          eapply list_nth_z_in.
          eapply list_nth_z_mapi.
          eassumption. }
    rewrite Int.repr_unsigned in IN'.
    ecase transfer_jumpi_correct as (aa2 & TR & MATCH2); eauto.
    rewrite TR in IN'.
    ecase analyze_succ as (s2 & ? & ?); eauto.
    econstructor; eauto.
Qed.

Theorem sound_step_base strict st t st' gh
  (STEP:  BTL.step strict ge st t st')
  (SOUND: sound_state_base gh st):
  exists gh', sound_state_base gh' st'.
Proof.
  inversion STEP; subst; rename bc into _bc; try rename bc' into _bc'; inversion SOUND; subst.
  - (* exec_iblock *)
    case STEP0 as (rs' & m' & fin & ISTEP & FINAL).
    exploit sound_step_base_exec_iblock; eauto.
    case final_preserv_gh; eauto.

  - (* internal call *)
    ecase function_init as (aa & gh' & ENTRY & MATCH & SUCC); eauto.
    ecase analyze_entrypoint as (aa' & ? & ?); eauto.
    exists gh'; econstructor; eauto.
    apply Mem.alloc_result in ALLOC; subst stk.
    eapply sound_stack_succ; eauto.

   - (* external call *)
    ecase sound_external_call as (gh' & VRS & SUCC); eauto.
    exists gh'; econstructor; eauto.
    eapply sound_stack_succ; eauto.

  - (* return *)
    inv STK.
    ecase MATCH as (aa & gh1 & AN & MATCH1 & SUCC); eauto using succ_state_refl.
    exists gh1; econstructor; eauto.
Qed.

End STEP.

Section PROGRAM.
Variable prog: program.
Let ge := Genv.globalenv prog.

Inductive sound_state (st : state) : Prop :=
  | sound_state_intro
      (SOUND: forall cunit, linkorder cunit prog -> exists gh, sound_state_base (get_prog_info cunit) ge gh st).

Remark sound_state_inv st cunit:
  sound_state st -> linkorder cunit prog -> exists bc, sound_state_base (get_prog_info cunit) ge bc st.
Proof.
  intros. inv H. eauto.
Qed.

Theorem sound_initial st
  (INIT : initial_state prog st):
  sound_state st.
Proof.
  constructor; intros cu LINK.
  inversion INIT; subst.
  ecase initial_valid_callstate as (gh & ?); eauto.
  exists gh; repeat constructor; auto.
Qed.

Theorem sound_step strict st t st'
  (STEP  : BTL.step strict ge st t st')
  (SOUND : sound_state st):
  sound_state st'.
Proof.
  inversion SOUND.
  constructor; intros cu LO.
  ecase SOUND0 as [bc]; eauto.
  eapply sound_step_base; eauto.
Qed.

End PROGRAM.

End SOUNDNESS.

End BTL_AbstractAnalysis.
