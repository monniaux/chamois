(** A Liveness checker on RTLpath *)


Require Import Coqlib.
Require Import Maps.
Require Import Lattice.
Require Import AST.
Require Import Op.
Require Import Registers.
Require Import Globalenvs Smallstep RTL RTLpath.
Require Import Bool.

Local Open Scope lazy_bool_scope.

Local Notation ext alive := (fun r => Regset.In r alive).

Notation "'ASSERT' A 'IN' B" := (if A then B else None)
         (at level 200, A at level 100, B at level 200)
         : option_monad_scope.

Local Open Scope option_monad_scope.

Local Hint Resolve Regset.mem_2 Regset.subset_2.

Lemma lazy_and_true (b1 b2: bool): b1 &&& b2 = true <-> b1 = true /\ b2 = true.
Proof.
  destruct b1; simpl; intuition.
Qed.

Fixpoint list_mem (rl: list reg) (alive: Regset.t) {struct rl}: bool :=
  match rl with
  | nil => true
  | r1 :: rs => Regset.mem r1 alive &&& list_mem rs alive
  end.

Lemma list_mem_correct (rl: list reg) (alive: Regset.t):
  list_mem rl alive = true -> forall r, List.In r rl -> ext alive r.
Proof.
  induction rl; simpl; try rewrite lazy_and_true; intuition subst; auto.
Qed.

Definition exit_checker {A} (f: function) (alive: Regset.t) (pc: node) (v:A): option A :=
   SOME path <- f.(fn_path)!pc IN
   ASSERT Regset.subset path.(path_uses) alive IN
   Some v.

Definition iinst_checker (f: function) (alive: Regset.t) (i: instruction): option (Regset.t * node)  :=
  match i with
  | Inop pc' => Some (alive, pc')
  | Iop op args dst pc' => 
      ASSERT list_mem args alive IN
      Some (Regset.add dst alive, pc')
  | Iload chunk addr args dst pc' =>
      ASSERT list_mem args alive IN
      Some (Regset.add dst alive, pc')
  | Istore chunk addr args src pc' =>
      ASSERT Regset.mem src alive IN
      ASSERT list_mem args alive IN
      Some (alive, pc')
  | Icond cond args ifso ifnot =>
      ASSERT list_mem args alive IN
      exit_checker f alive ifso (alive, ifnot)
  | _ => None (* TODO jumptable ? *)
  end.

Fixpoint ipath_checker (path:nat) (f: function) (alive: Regset.t) (pc:node): option (Regset.t * node) :=
  match path with
  | O => Some (alive, pc)
  | S p =>
    SOME i <- f.(fn_code)!pc IN
    SOME res <- iinst_checker f alive i IN
    ipath_checker p f (fst res) (snd res)
  end.

Definition reg_option_mem (or: option reg) (alive: Regset.t) :=
  match or with None => true | Some r => Regset.mem r alive end.

Definition reg_sum_mem (ros: reg + ident) (alive: Regset.t) :=
  match ros with inl r => Regset.mem r alive | inr s => true end.

Fixpoint reg_list_add (rl: list reg) (alive: Regset.t) {struct rl} : Regset.t :=
  match rl with
  | nil => alive
  | r1 :: rs => reg_list_add rs (Regset.add r1 alive)
  end.

Fixpoint exit_list_checker (f: function) (alive: Regset.t) (l: list node): bool :=
   match l with
   | nil => true
   | pc::l' => exit_checker f alive pc tt &&& exit_list_checker f alive l'
   end.

Definition inst_checker (f: function) (alive: Regset.t) (i: instruction): option unit :=
   match i with
   | Icall sig ros args res pc' =>
      ASSERT list_mem args alive IN
      ASSERT reg_sum_mem ros alive IN
      exit_checker f (Regset.add res alive) pc' tt
   | Itailcall sig ros args =>
      ASSERT list_mem args alive IN
      ASSERT reg_sum_mem ros alive IN
      Some tt
   | Ibuiltin ef args res pc' =>
      ASSERT list_mem (params_of_builtin_args args) alive IN 
      exit_checker f (reg_list_add (params_of_builtin_res res) alive) pc' tt
   | Ijumptable arg tbl =>
      ASSERT Regset.mem arg alive IN
      ASSERT exit_list_checker f alive tbl IN
      Some tt
   | Ireturn optarg =>
      ASSERT (reg_option_mem optarg) alive IN 
      Some tt
   | _ => 
      SOME res <- iinst_checker f alive i IN
      exit_checker f (fst res) (snd res) tt
   end.

Definition path_checker (f: function) (pc: node) (path:path_info): bool :=
  (SOME res <- ipath_checker (path.(path_size)) f (path.(path_uses)) pc  IN
   SOME i <- f.(fn_code)!(snd res) IN
   inst_checker f (fst res) i) &&& true.





(* AUTRES LEMMES *)


Lemma regset_add_spec live r1 r2: Regset.In r1 (Regset.add r2 live) <-> (r1 = r2 \/ Regset.In r1 live).
Proof.
  destruct (Pos.eq_dec r1 r2).
  - subst. intuition; eapply Regset.add_1; auto.
  - intuition. 
    * right. eapply Regset.add_3; eauto.
    * eapply Regset.add_2; auto.
Qed.

(*
Lemma regset_remove_spec live r1 r2: Regset.In r1 (Regset.remove r2 live) <-> (Regset.In r1 live /\ r1 <> r2).
Proof.
  intuition.
  - eapply Regset.remove_3; eauto.
  - eapply Regset.remove_1; [| eauto]. auto.
  - eapply Regset.remove_2; eauto.
Qed.

Lemma reg_list_live_spec args r: forall live, Regset.In r (reg_list_live args live) <-> List.In r args \/ (Regset.In r live).
Proof.
  induction args; simpl.
  + intuition.
  + intros; rewrite IHargs, regset_add_spec. intuition.
Qed.
*)


Definition eqlive_reg (alive: Regset.elt -> Prop) (rs1 rs2: regset): Prop :=
 forall r, (alive r) -> rs1#r = rs2#r. 

Lemma eqlive_reg_refl alive rs: eqlive_reg alive rs rs.
Proof.
  unfold eqlive_reg; auto.
Qed.

Lemma eqlive_reg_symmetry alive rs1 rs2: eqlive_reg alive rs1 rs2 -> eqlive_reg alive rs2 rs1.
Proof.
  unfold eqlive_reg; intros; symmetry; auto.
Qed.

Lemma eqlive_reg_trans alive rs1 rs2 rs3: eqlive_reg alive rs1 rs2 -> eqlive_reg alive rs2 rs3 -> eqlive_reg alive rs1 rs3.
Proof.
  unfold eqlive_reg; intros H0 H1 r H. rewrite H0; eauto.
Qed.

Lemma eqlive_reg_notin alive rs r v: ~(alive r) -> eqlive_reg alive rs (rs # r <- v).
Proof.
  unfold eqlive_reg; intros NOTALIVE r0 ALIVE.
  destruct (Pos.eq_dec r r0) as [H|H].
  - subst; tauto.
  - rewrite Regmap.gso; auto.
Qed.

Lemma eqlive_reg_update (alive: Regset.elt -> Prop) rs1 rs2 r v: eqlive_reg (fun r1 => r1 <> r /\ alive r1) rs1 rs2 -> eqlive_reg alive (rs1 # r <- v) (rs2 # r <- v).
Proof.
  unfold eqlive_reg; intros EQLIVE r0 ALIVE.
  destruct (Pos.eq_dec r r0) as [H|H].
  - subst. rewrite! Regmap.gss. auto.
  - rewrite! Regmap.gso; auto.
Qed.

Lemma eqlive_reg_monotonic (alive1 alive2: Regset.elt -> Prop) rs1 rs2: eqlive_reg alive2 rs1 rs2 -> (forall r, alive1 r -> alive2 r) ->  eqlive_reg alive1 rs1 rs2.
Proof.
  unfold eqlive_reg; intuition.
Qed.

Lemma eqlive_reg_list (alive: Regset.elt -> Prop) args rs1 rs2: eqlive_reg alive rs1 rs2 -> (forall r, List.In r args -> (alive r)) -> rs1##args = rs2##args.
Proof.
  induction args; simpl; auto.
  intros EQLIVE ALIVE; rewrite IHargs; auto.
  unfold eqlive_reg in EQLIVE.
  rewrite EQLIVE; auto.
Qed.



(* ESSAIS 


Section PRESERVATION.

Variable prog: program.

Let ge := Genv.globalenv prog.

(** ESSAI pour voir:

Lemme faux, juste pour se faire la main sur transfer et step...

REM: peux-être faut-il un transfer plus faible qui rend ce lemme vrai ?
Sinon la preuve de simulation au niveau RTLpath risque d'être infaisable ?

*)
Lemma step_transfer_wrong i stk f sp pc rs1 m m' t rs1' rs2 (after: Regset.t): 
  f.(fn_code)!pc = Some i ->
  step ge (State stk f sp pc rs1 m) t (State stk f sp pc rs1' m') ->
  (eqlive_reg (ext (transfer f pc after)) rs1 rs2) ->
  exists rs2', step ge (State stk f sp pc rs2 m) t (State stk f sp pc rs2' m') /\ (eqlive_reg (ext after) rs1' rs2').
Proof.
  intros PC STEP. unfold transfer; rewrite PC.
  inv STEP.
  + (* Inop *) rewrite H6 in PC. inv PC. intros. eexists; split.
    - eapply exec_Inop; eauto.
    - auto.
  + (* Iop *) rewrite H6 in PC. inv PC. destruct (Regset.mem res after) eqn:RES.
     -  eexists; split. 
       * eapply exec_Iop; eauto.
         erewrite eqlive_reg_list; eauto.
         { eapply eqlive_reg_symmetry; eauto. }
         intros r; rewrite reg_list_live_spec. intuition.
       * eapply eqlive_reg_update. 
         eapply eqlive_reg_monotonic; eauto.
         intros; rewrite reg_list_live_spec, regset_remove_spec.
         intuition.
     - (* cas faux: ici, on voudrait juste dire que le res est inutile pour la suite du calcul *)
Abort.



End PRESERVATION.


Definition is_live (live: PMap.t Regset.t) (f: RTL.function): Prop 
  := False.


Lemma is_live_eqlive_reg pc' f live pc i rs1 rs2:
  f.(fn_code)!pc = Some i ->
  is_live live f ->
  In pc' (successors_instr i) ->
  eqlive_reg (ext live#pc) rs1 rs2 ->
  eqlive_reg (ext (transfer f pc' live#pc')) rs1 rs2.
Proof.
  unfold is_live; intro PC; intros.
  eapply eqlive_reg_monotonic; eauto.
  eapply Liveness.analyze_solution; eauto.
Qed.

Ltac exploit_liveness pc' := refine (modusponens _ _ (is_live_eqlive_reg pc' _ _ _ _ _ _ _ _ _ _) _); [ eauto | eauto | try (simpl; intuition) | eauto | eauto].

(* Y aura-t-il besoin de chose comme ça ? *)
Inductive eqlive_stackframes: stackframe -> stackframe -> Prop :=
  | eqlive_stackframe_intro live res f sp pc rs1 rs2 
      (LIVE: is_live live f)
      (EQUIV: eqlive_reg (ext (live#pc)) rs1 rs2):
       eqlive_stackframes (Stackframe res f sp pc rs1) (Stackframe res f sp pc rs2).

Inductive eqlive_states: state -> state -> Prop :=
  | eqlive_states_intro 
      live st1 st2 f sp pc rs1 rs2 m
      (STACKS: list_forall2 eqlive_stackframes st1 st2)
      (LIVE: is_live live f)
      (EQUIV: eqlive_reg (ext (live#pc)) rs1 rs2):
      eqlive_states (State st1 f sp pc rs1 m) (State st2 f sp pc rs2 m)
  | eqlive_states_call st1 st2 f args m
      (STACKS: list_forall2 eqlive_stackframes st1 st2):
      eqlive_states (Callstate st1 f args m) (Callstate st2 f args m)
  | eqlive_states_return st1 st2 v m
      (STACKS: list_forall2 eqlive_stackframes st1 st2):
      eqlive_states (Returnstate st1 v m) (Returnstate st2 v m).

*)