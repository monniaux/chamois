(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Common definition and proofs on Asmblock required by various modules *)

Require Import Coqlib.
Require Import Integers Memory Globalenvs.
Require Import Values.
Require Import Asmblock.
Require Import Axioms.

Definition bblock_simu (ge: Genv.t fundef unit) (f: function) (bb bb': bblock) :=
  forall rs m rs' m' t,
    exec_bblock ge f bb rs m t rs' m' -> exec_bblock ge f bb' rs m t rs' m'.
    
Definition bblock_simu_aux (ge: Genv.t fundef unit) (f: function) (bb bb': bblock) :=
  forall rs m,
    bbstep ge f bb rs m <> Stuck ->
    bbstep ge f bb rs m = bbstep ge f bb' rs m.

#[global] Hint Extern 2 (_ <> _) => congruence: asmgen.

Lemma preg_of_data:
  forall r, data_preg (preg_of r) = true.
Proof.
  intros. destruct r; reflexivity.
Qed.

Lemma dreg_of_data:
  forall r, data_preg (dreg_of r) = true.
Proof.
  intros. destruct r; reflexivity.
Qed.
#[global] Hint Resolve preg_of_data dreg_of_data: asmgen.

Lemma data_diff:
  forall r r',
  data_preg r = true -> data_preg r' = false -> r <> r'.
Proof.
  congruence.
Qed.
#[global] Hint Resolve data_diff: asmgen.

Lemma preg_of_not_PC:
  forall r, preg_of r <> PC.
Proof.
  intros. apply data_diff; auto with asmgen.
Qed.

Lemma preg_of_not_SP:
  forall r, preg_of r <> SP.
Proof.
  intros. unfold preg_of; destruct r; simpl; try discriminate.
Qed.
#[global] Hint Resolve preg_of_not_SP preg_of_not_PC: asmgen.

Ltac desif :=
  repeat match goal with
  | [ |- context[ if ?f then _ else _ ] ] => destruct f
  end.

Ltac decomp :=
  repeat match goal with
  | [ |- context[ match (?rs ?r) with | _ => _ end ] ] => destruct (rs r)
  end.

Ltac Simplif :=
  ((desif)
  || (unfold compare_int)
  || (unfold compare_float)
  || (unfold compare_float32)
  || decomp
  || (rewrite Pregmap.gss)
  || (rewrite Pregmap.gso by eauto with asmgen)
  ); auto with asmgen.

Ltac Simpl := repeat Simplif.

(* For Asmblockgenproof0 *)

Theorem exec_basic_instr_pc:
  forall ge b rs1 m1 rs2 m2,
  exec_basic ge b rs1 m1 = Next rs2 m2 ->
  rs2 PC = rs1 PC.
Proof.
  intros. destruct b; try destruct i; try destruct i; try destruct ld; try destruct ld;
  try destruct st; try destruct st; try destruct a.
  all: try (inv H; simpl in *; auto; Simpl).
  all: try (unfold exec_load_aux in H1; try destruct (Mem.loadv _ _ _); inv H1; Simpl).
  all: try (unfold exec_store_aux in H0; try destruct (Mem.storev _ _ _); inv H0; auto; Simpl).
  all: try (unfold exec_load_double_aux in H1; repeat destruct (Mem.loadv _ _ _); inv H1; Simpl).
  all: try (unfold exec_store_double_aux in H0; repeat destruct (Mem.storev _ _ _); inv H0; auto).
  all: try (destruct o; simpl in *; inv H1; auto).
  (* alloc *)
  - destruct (Mem.alloc _ _ _); destruct (Mem.store _ _ _); inv H1; auto; Simpl.
  (* free *)
  - destruct (rs1 SP); try discriminate; destruct (Mem.free _ _ _ _); inv H1; Simpl.
  (* divs *)
  - destruct (Archi.hardware_idiv tt); destruct (Val.divs (rs1 r1) (rs1 r2));
    inv H1; Simpl.
  (* divu *)
  - destruct (Archi.hardware_idiv tt); destruct (Val.divu (rs1 r1) (rs1 r2));
    inv H1; Simpl.
Qed.
