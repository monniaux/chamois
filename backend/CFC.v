(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Copyright VERIMAG. All rights reserved.                   *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib Maps List Integers.
Import ListNotations.
Require Import AST.
Require Import RTL Op Registers.
Require Import CounterMeasures.

(** This pass adds intra-procedural control-flow checking *)

Section transfer_instruction.

Variable gsr rts : reg.
Variable abort : node.

Definition set_xor_gsr {e} c rs sig1 sig2 pred : _ -> seqinstr e :=
  Sscond1 c rs
          (Seinstr (Iop (Oxorimm sig1) [gsr] rts))
          (Seinstr (Iop (Oxorimm sig2) [gsr] rts))
          pred.

Definition add_test {e} sig next : seqinstr e :=
  Ssinstr (Iop Oxor [gsr;rts] gsr) ;;
  Sscond2 (Ccompimm Cne sig) [gsr] Secatch (Seinstr Inop) (Some false) ;;
  next.

Parameter hash_signature : node -> int.

Definition mk_signatures (d1 d2 : node) :=
  let s1 := hash_signature d1 in
  let s2 := hash_signature d2 in
  if Int.eq s1 s2 then
    if Int.eq s1 Int.zero then (Int.one, s2) else (Int.zero, s2)
  else (s1, s2).

Definition transf_cond c rs d1 d2 pred :=
  let sigs := mk_signatures d1 d2 in
  set_xor_gsr c rs (fst sigs) (snd sigs) pred;;
  Second c rs
    (add_test (fst sigs) (Seinstr Inop))
    (add_test (snd sigs) (Seinstr Inop))
    pred.

End transfer_instruction.

Definition transf_function (f : function) : function :=
  let res :=
    if in_dec eq_function_attr (Harden CFC) (fn_attr f) then
      let initstate := mkstate (Pos.succ (max_pc_function f)) (fn_code f) in
      let maxr := max_reg_function f in
      let gsr := Pos.succ maxr in
      let rts := Pos.succ gsr in
      transf_function
        (Seinstr (Iop (Ointconst (Int.repr 42)) [] gsr))
        transf_nop_default transf_op_default
        transf_load_default transf_store_default
        transf_call_default transf_tailcall_default transf_builtin_default
        (transf_cond gsr rts)
        transf_jumptable_default transf_return_default
        f
    else (fn_code f, fn_entrypoint f)
  in mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) (fst res) (snd res) (fn_attr f).

Definition transf_fundef (fd: fundef) : fundef :=
  AST.transf_fundef transf_function fd.

Definition transf_program (p: program): program :=
  AST.transform_program transf_fundef p.
