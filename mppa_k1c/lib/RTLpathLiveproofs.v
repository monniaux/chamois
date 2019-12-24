(** Building a RTLpath program with liveness annotation.
*)


Require Import Coqlib.
Require Import Maps.
Require Import Lattice.
Require Import AST.
Require Import Op.
Require Import Registers.
Require Import Globalenvs Smallstep RTL RTLpath RTLpathLivegen.
Require Import Bool Errors.
Require Import Program.


Local Open Scope lazy_bool_scope.

Local Notation ext alive := (fun r => Regset.In r alive).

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

Local Hint Resolve Regset.mem_2 Regset.subset_2.

Lemma lazy_and_true (b1 b2: bool): b1 &&& b2 = true <-> b1 = true /\ b2 = true.
Proof.
  destruct b1; simpl; intuition.
Qed.

Lemma list_mem_correct (rl: list reg) (alive: Regset.t):
  list_mem rl alive = true -> forall r, List.In r rl -> ext alive r.
Proof.
  induction rl; simpl; try rewrite lazy_and_true; intuition subst; auto.
Qed.

Lemma eqlive_reg_list (alive: Regset.elt -> Prop) args rs1 rs2: eqlive_reg alive rs1 rs2 -> (forall r, List.In r args -> (alive r)) -> rs1##args = rs2##args.
Proof.
  induction args; simpl; auto.
  intros EQLIVE ALIVE; rewrite IHargs; auto.
  unfold eqlive_reg in EQLIVE.
  rewrite EQLIVE; auto.
Qed.

Lemma eqlive_reg_listmem (alive: Regset.t) args rs1 rs2: eqlive_reg (ext alive) rs1 rs2 -> list_mem args alive = true -> rs1##args = rs2##args.
Proof.
  intros; eapply eqlive_reg_list; eauto.
  intros; eapply list_mem_correct; eauto.
Qed.


(* TODO: suite à revoir... 

Inductive eqlive_stackframes: stackframe -> stackframe -> Prop :=
  | eqlive_stackframe_intro path res f sp pc rs1 rs2
      (PATH: f.(fn_path)!pc = Some path)
      (LIVE: path_checker f pc path <> None)
      (EQUIV: eqlive_reg (ext path.(input_regs)) rs1 rs2):
       eqlive_stackframes (Stackframe res f sp pc rs1) (Stackframe res f sp pc rs2).

Inductive eqlive_states: state -> state -> Prop :=
  | eqlive_states_intro 
      path st1 st2 f sp pc rs1 rs2 m
      (STACKS: list_forall2 eqlive_stackframes st1 st2)
      (PATH: f.(fn_path)!pc = Some path)
      (LIVE: path_checker f pc path <> None)
      (EQUIV: eqlive_reg (ext path.(input_regs)) rs1 rs2):
      eqlive_states (State st1 f sp pc rs1 m) (State st2 f sp pc rs2 m)
  | eqlive_states_call st1 st2 f args m
      (* TODO: add info on f *)
      (STACKS: list_forall2 eqlive_stackframes st1 st2):
      eqlive_states (Callstate st1 f args m) (Callstate st2 f args m)
  | eqlive_states_return st1 st2 v m
      (* TODO: add info on f *)
      (STACKS: list_forall2 eqlive_stackframes st1 st2):
      eqlive_states (Returnstate st1 v m) (Returnstate st2 v m).

(* ESSAIS *)

Section PRESERVATION.

Variable prog: program.

Let pge := Genv.globalenv prog.
Let ge := Genv.globalenv (program_RTL prog).

Theorem step_eqlive t s1 s1' s2: 
  step ge pge s1 t s1' ->
  (eqlive_states s1 s2) ->
  exists s2', step ge pge s2 t s2' /\ (eqlive_states s1' s2').
Proof.
  destruct 1 as [path stack f sp rs m pc t s PATH STEP | | | ].
  - intros EQLIVE; inv EQLIVE; simplify_someHyps. 
    intro PATH.
    admit.
  - intros EQLIVE; inv EQLIVE.
    eexists; split.
    * eapply exec_function_internal; eauto.
    * eapply eqlive_states_intro; eauto.
Qed.

(*
path : path_info
stack : list stackframe
f : function
sp : Values.val
rs : regset
m : Memory.Mem.mem
pc : positive
t : Events.trace
s : state
STEP : path_step ge pge (psize path) stack f sp rs m pc t s
st2 : list stackframe
rs2 : regset
STACKS : list_forall2 eqlive_stackframes stack st2
EQUIV : eqlive_reg (ext (input_regs path)) rs rs2
LIVE : path_checker f pc path <> None
PATH : (fn_path f) ! pc = Some path
______________________________________(1/1)
exists s2' : state, step ge pge (State st2 f sp pc rs2 m) t s2' /\ eqlive_states s s2'
*)

End PRESERVATION.
*)