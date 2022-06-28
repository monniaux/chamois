(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

Require Import FunInd.
Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import Compopts AST Linking.
Require Import Values Memory Globalenvs Builtins Events.
Require Import Registers Op BTL.
Require Import ValueDomain ValueAOp Liveness.
Require ValueAnalysis.
(** * The dataflow analysis *)

Definition areg := ValueAnalysis.areg.

Definition aregs := ValueAnalysis.aregs.

(** Analysis of function calls.  We treat specially the case where
  neither the arguments nor the global variables point within the
  stack frame of the current function.  In this case, no pointer
  within the stack frame escapes during the call. *)

Definition mafter_public_call := ValueAnalysis.mafter_public_call.

Definition mafter_private_call := ValueAnalysis.mafter_private_call.

Definition analyze_call := ValueAnalysis.analyze_call.

Definition transfer_call := ValueAnalysis.transfer_call.

Definition abuiltin_arg := ValueAnalysis.abuiltin_arg.

Definition set_builtin_res := ValueAnalysis.set_builtin_res.

Definition transfer_builtin_default := ValueAnalysis.transfer_builtin_default.

Definition eval_static_builtin_function := ValueAnalysis.eval_static_builtin_function.

Definition transfer_builtin := ValueAnalysis.transfer_builtin.

Fixpoint transfer_iblock (rm: romem) (ae: aenv) (am: amem) (ib : iblock) :
  VA.t * option final :=
  match ib with
  | BF fi iinfo => ((VA.State ae am), (Some fi))
  | Bnop iinfo =>  ((VA.State ae am), None)
  | Bop op args res iinfo =>
      let a := eval_static_operation op (aregs ae args) in
      ((VA.State (AE.set res a ae) am), None)
  | Bload trap chunk addr args dst iinfo =>
      let a := loadv chunk rm am
                     (eval_static_addressing addr (aregs ae args)) in
      ((VA.State (AE.set dst a ae) am), None)
  | Bstore chunk addr args src iinfo =>
      let am' := storev chunk am
                        (eval_static_addressing addr (aregs ae args))
                        (areg ae src) in
      ((VA.State ae am'), None)
  | Bseq b1 b2 =>
      match transfer_iblock rm ae am b1 with
      | (VA.Bot, _) => (VA.Bot, None)
      | (s', Some fi) => (s', Some fi)
      | ((VA.State ae' am'), None) =>
          transfer_iblock rm ae' am' b2
      end
  | Bcond cond args ifso ifnot iinfo =>
       ((VA.State ae am), None)
  end.

Section SOUNDNESS.
Variable bc: block_classification.
Variable ge: genv.
Variable sp: block.
Hypothesis STACK: bc sp = BCstack.

Lemma transfer_iblock_correct :
  forall ib rm ae am e m ae' am' e' m' ofi,
    ematch bc e ae ->
    mmatch bc m am ->
    iblock_istep ge  (Vptr sp Ptrofs.zero) e m ib e' m' ofi ->
    transfer_iblock rm ae am ib = ((VA.State ae' am'), ofi) ->
    ematch bc e' ae' /\
    mmatch bc m' am'.
Proof.
  induction ib; cbn; intros; inv H1; inv H2.
  - auto.
  - auto.
  - split. 2: auto; fail.
    rename m' into m.
    Check (eval_static_operation_sound bc). ge _ sp STACK op (e ## args) m v (aregs ae args)).
