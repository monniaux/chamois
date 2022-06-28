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
  | Bload TRAP chunk addr args dst iinfo =>
      let a := loadv chunk rm am
                     (eval_static_addressing addr (aregs ae args)) in
      ((VA.State (AE.set dst a ae) am), None)
  | Bload NOTRAP chunk addr args dst iinfo =>
      ((VA.State (AE.set dst Vtop ae) am), None)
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
       ((VA.State ae am), None) (* TODO *)
  end.

Lemma romatch_storev
     : forall (bc : block_classification) (chunk : memory_chunk) 
         (m : mem) (ptr v : val) 
         (m' : mem) (rm : romem),
       Mem.storev chunk m ptr v = Some m' ->
       romatch bc m rm -> romatch bc m' rm.
Proof.
  intros.
  unfold Mem.storev in *.
  destruct ptr; try discriminate.
  eapply romatch_store; eauto.
Qed.

Section SOUNDNESS.
Variable bc: block_classification.
Variable ge: genv.
Variable GENV : genv_match bc ge.
Variable sp: block.
Hypothesis STACK: bc sp = BCstack.

Lemma transfer_iblock_correct :
  forall ib rm ae am e m ae' am' e' m' ofi aofi
    (EMATCH : ematch bc e ae)
    (MMATCH : mmatch bc m am)
    (ROMATCH : romatch bc m rm)
    (STEP : iblock_istep ge  (Vptr sp Ptrofs.zero) e m ib e' m' ofi)
    (TRANSFER : transfer_iblock rm ae am ib = ((VA.State ae' am'), aofi)),
    ematch bc e' ae' /\ mmatch bc m' am' /\ romatch bc m' rm /\ ofi = aofi.
Proof.
  induction ib; cbn; intros; inv STEP.
  - inv TRANSFER; auto.
  - inv TRANSFER; auto.
  - (* Bop *)
    inv TRANSFER; split. 2: auto; fail.
    rename m' into m.
    apply ematch_update; auto.
    apply (eval_static_operation_sound bc ge GENV sp STACK op (e ## args) m v (aregs ae args));
    eauto with va.
  - (* Bload *)
    destruct trap.
    + inv TRANSFER.
      split. 2: auto; fail.
      rename m' into m.
      inv LOAD.
      apply ematch_update; auto.
      eapply loadv_sound; try eassumption.
      apply (eval_static_addressing_sound bc ge GENV sp STACK addr (e ## args));
        eauto with va.
    + inv TRANSFER.
      split. 2: auto; fail.
      rename m' into m.
      inv LOAD.
      * apply ematch_update; auto.
        eapply vmatch_top.
        eapply loadv_sound; try eassumption.
        apply (eval_static_addressing_sound bc ge GENV sp STACK addr (e ## args));
        eauto with va.
      * apply ematch_update; auto.
        constructor.
  - (* Bstore *) inv TRANSFER.
    split. auto; fail.
    split.
    { rename e' into e.
      eapply storev_sound; eauto.
      apply (eval_static_addressing_sound bc ge GENV sp STACK addr (e ## args));
        eauto with va. }
    split. 2: auto; fail.
    Check romatch_store.
    eapply romatch_storev; eauto.

  - (* Bseq *)
    destruct (transfer_iblock rm ae am ib1) as (s1, ofi1) eqn:TRANSFER1.
    destruct s1. inv TRANSFER.
    destruct ofi1 as [fi1 | ].
    + inv TRANSFER.
      eapply IHib1; eauto.
    + rename ae0 into ae1.
      rename am0 into am1.
      rename ae' into ae2.
      rename am' into am2.
      rename e' into e1.
      rename m' into m1.
      rename fin into fin1.
      destruct (IHib1 rm ae am e m ae1 am1 e1 m1 _ _ EMATCH MMATCH ROMATCH EXEC TRANSFER1) as (_ & _ & _ & ABSURD).
      discriminate ABSURD.
  - (* Bseq *)
    destruct (transfer_iblock rm ae am ib1) as (s1, ofi1) eqn:TRANSFER1.
    destruct s1. inv TRANSFER.
    destruct ofi1 as [fi1 | ].
    + inv TRANSFER.
      rename e' into e2.
      rename m' into m2.
      rename rs1 into e1.
      rename ae' into ae1.
      rename am' into am1.
      destruct (IHib1 rm ae am e m ae1 am1 e1 m1 _ _ EMATCH MMATCH ROMATCH EXEC1 TRANSFER1) as (_ & _ & _ & ABSURD).
      discriminate ABSURD.
    + inv TRANSFER.
      rename rs1 into e1.
      rename e' into e2.
      rename m' into m2.
      rename ae0 into ae1.
      rename am0 into am1.
      rename ae' into ae2.
      rename am' into am2.
      rename H0 into TRANSFER2.
      destruct (IHib1 rm ae am e m ae1 am1 e1 m1 _ _ EMATCH MMATCH ROMATCH EXEC1 TRANSFER1) as (EMATCH1 & MMATCH1 & ROMATCH1 & _).
      destruct (IHib2 rm ae1 am1 e1 m1 ae2 am2 e2 m2 _ _ EMATCH1 MMATCH1 ROMATCH1 EXEC2 TRANSFER2) as (EMATCH2 & MMATCH2 & ROMATCH2 & EQUAL2).
      subst aofi.
      auto.
  - admit.
Admitted.
      
      
      
