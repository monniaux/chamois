(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Alexandre Bérard   VERIMAG, UGA                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

Require Import Coqlib Floats Values Memory.
Require Import Integers.
Require Import Op Registers.
Require Import BTL.
Require Import BTL_SEtheory.
Require Import BTL_SEsimuref.
Require Import Compopts.
Require Import OptionMonad.
Require Import Archi.

Import SvalNotations.

(** Functions to manage lists of "fake" values *)

Definition make_lfsv_cmp (is_inv: bool) (fsv1 fsv2: sval) : list_sval :=
  let (fsvfirst, fsvsec) := if is_inv then (fsv1, fsv2) else (fsv2, fsv1) in
  let lfsv := fScons fsvfirst fSnil in
  fScons fsvsec lfsv.

Definition make_lfsv_single (fsv: sval) : list_sval :=
  fScons fsv fSnil.

(** Bits of code copied from arm/Asmgen.v, used for 32-bit decomposition *)

Fixpoint decompose_int_arm (N: nat) (n p: int) : list int :=
  match N with
  | Datatypes.O =>
      if Int.eq n Int.zero then nil else n :: nil
  | Datatypes.S M =>
      if Int.eq (Int.and n (Int.shl (Int.repr 3) p)) Int.zero then
        decompose_int_arm M n (Int.add p (Int.repr 2))
      else
        let m := Int.shl (Int.repr 255) p in
        Int.and n m ::
        decompose_int_arm M (Int.and n (Int.not m)) (Int.add p (Int.repr 2))
  end.

Fixpoint decompose_int_thumb (N: nat) (n p: int) : list int :=
  match N with
  | Datatypes.O =>
      if Int.eq n Int.zero then nil else n :: nil
  | Datatypes.S M =>
      if Int.eq (Int.and n (Int.shl Int.one p)) Int.zero then
        decompose_int_thumb M n (Int.add p Int.one)
      else
        let m := Int.shl (Int.repr 255) p in
        Int.and n m ::
        decompose_int_thumb M (Int.and n (Int.not m)) (Int.add p Int.one)
  end.

Fixpoint is_immed_arith_arm (n: nat) (x: int) {struct n}: bool :=
  match n with
  | Datatypes.O => false
  | Datatypes.S n =>
      Int.eq x (Int.and x (Int.repr 255)) ||
      is_immed_arith_arm n (Int.rol x (Int.repr 2))
  end.

Fixpoint is_immed_arith_thumb (n: nat) (x: int) {struct n}: bool :=
  match n with
  | Datatypes.O => true
  | Datatypes.S n =>
      Int.eq x (Int.and x (Int.repr 255)) ||
      (Int.eq (Int.and x Int.one) Int.zero
       && is_immed_arith_thumb n (Int.shru x Int.one))
  end.

Definition is_immed_arith_thumb_special (x: int): bool :=
  let l1 := Int.and x (Int.repr 255) in
  let l2 := Int.shl l1 (Int.repr 8) in
  let l3 := Int.shl l2 (Int.repr 8) in
  let l4 := Int.shl l3 (Int.repr 8) in
  let l13 := Int.or l1 l3 in
  let l24 := Int.or l2 l4 in
  Int.eq x l13 || Int.eq x l24 || Int.eq x (Int.or l13 l24).

Definition is_immed_arith (x: int): bool :=
  if thumb tt
  then is_immed_arith_thumb 24%nat x || is_immed_arith_thumb_special x
  else is_immed_arith_arm 16%nat x.

Definition decompose_int_base (n: int): list int :=
  if thumb tt
  then if is_immed_arith_thumb_special n
       then n :: nil
       else decompose_int_thumb 24%nat n Int.zero
  else decompose_int_arm 12%nat n Int.zero.

Definition decompose_int (n: int) : list int :=
  match decompose_int_base n with
  | nil => Int.zero :: nil
  | l   => l
  end.

Definition iterate_op (op1: int -> operation) (op2: int -> operation) (l: list int) (lfsv: list_sval) :=
  match l with
  | nil =>
      fSop (op1 Int.zero) lfsv (**r should never happen *)
  | x :: l' =>
      List.fold_left (fun fsv i =>
        fSop (op2 i) (make_lfsv_single fsv))
      l' (fSop (op1 x) lfsv)
  end.

(** Smart construcors for integer immediate arguments. *)
Definition addimm (fsv1: sval) (n: int) :=
  if Int.ltu (Int.repr (-256)) n then
    let lfsv := make_lfsv_single fsv1 in
    fSop (OEsubimm (Int.neg n)) lfsv
  else
   (let d1 := decompose_int n in
    let d2 := decompose_int (Int.neg n) in
    let lfsv := (make_lfsv_single fsv1) in
    if Nat.leb (List.length d1) (List.length d2)
    then iterate_op OEaddimm OEaddimm d1 lfsv
    else iterate_op OEsubimm OEsubimm d2 lfsv).

Definition rsubimm (fsv1: sval) (n: int) :=
  iterate_op OErsbimm OEaddimm (decompose_int n) (make_lfsv_single fsv1).

Definition andimm (fsv1: sval) (n: int) :=
  if is_immed_arith n
  then fSop (OEandimm n) (make_lfsv_single fsv1)
  else iterate_op OEbicimm OEbicimm (decompose_int (Int.not n)) (make_lfsv_single fsv1).

Definition orimm (fsv1: sval) (n: int) :=
  iterate_op OEorrimm OEorrimm (decompose_int n) (make_lfsv_single fsv1).

Definition xorimm (fsv1: sval) (n: int) :=
  iterate_op OEeorimm OEeorimm (decompose_int n) (make_lfsv_single fsv1).

Definition loadimm (n: int) :=
  let d1 := decompose_int n in
  let d2 := decompose_int (Int.not n) in
  let l1 := List.length d1 in
  let l2 := List.length d2 in
  if Nat.leb l1 1%nat then
    fSop (OEmovimm n) fSnil
  else if Nat.leb l2 1%nat then
    fSop (OEmvnimm (Int.not n)) fSnil
  else if Archi.thumb2_support then
    fSop (Ointconst n) fSnil (* we keep the same behavior in Thumb2, because movt can't be an operation *)
  else if Nat.leb l1 l2 then
    iterate_op OEmovimm OEorrimm d1 fSnil
  else
    iterate_op OEmvnimm OEbicimm d2 fSnil.

(** Target op expansions using "fake" values *)
Function target_op_expanse (op: operation) (lsv: list sval) :=
  match op, lsv with
  | Ointconst n, nil =>
       Some (loadimm n)
  | Oaddimm n, sv1 :: nil =>
      Some (addimm sv1 n)
  | Orsubimm n, sv1 :: nil =>
      Some (rsubimm sv1 n)
  | Oandimm n, sv1 :: nil =>
      Some (andimm sv1 n)
  | Oorimm n, sv1 :: nil =>
      Some (orimm sv1 n)
  | Oxorimm n, sv1 :: nil =>
      Some (xorimm sv1 n)
  | _, _ => None
  end.

(** Target op simplifications using "fake" values *)

Definition rewrite_ops (RRULES: rrules_set) (op: operation) (lsv: list sval) (iinfo : option BTL.inst_info)
  : option (sval * list okclause) :=
  match RRULES with
  | RRexpansions =>
      match target_op_expanse op lsv with
      | Some sv => Some (sv, nil)
      | None => None
      end
  | _ => None
  end.

Definition rewrite_cbranches (RRULES: rrules_set)
  (cond: condition) (args: list sval) (iinfo : BTL.inst_info) : option (condition * list_sval * list okclause) :=
  None.
