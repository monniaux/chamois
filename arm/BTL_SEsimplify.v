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
Require Import OptionMonad ImpHCons.
Require Import Archi.

Import Notations.
Import SvalNotations.
Import PureComparisons.

Local Open Scope option_monad_scope.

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

(** * Affine terms rewritings *)

Declare Scope hashlist_match.
Notation "'[]'" := (Snil _): hashlist_match.
Notation "'[' sv1 ';' sv2 ']'" := (Scons sv1 (Scons sv2 (Snil _) _) _): hashlist_match.

Declare Scope hashlist_full.
Notation "[ \ h ]" := (Snil h): hashlist_full.
Notation "[ sv1 \ h1 ; sv2 \ h2 ; \ h3 ]" := (Scons sv1 (Scons sv2 (Snil h1) h2) h3) (h2 at next level): hashlist_full.

Local Open Scope hashlist_full.

Definition op_aff32_arm := Oadd.

Function select_op_aff32_arm op :=
  match op with
  | Oadd => true
  | _ => false
  end.

Function find_subterm_aff32_arm sv :=
  match sv with
  | Sinput true r h => Some (inr r)
  | Sop (Ointconst l) [ \ h1 ] h2 => Some (inl l)
  | _ => None
  end.

Definition find_term_const_aff32_arm sv1 sv2 :=
  match find_subterm_aff32_arm sv1, find_subterm_aff32_arm sv2 with
  | Some (inl l), _ => Some (l, sv2)
  | _, Some (inl l) => Some (l, sv1)
  | _, _ => None
  end.

Function find_mul_aff32_arm sv :=
  match sv with
  | Sop Omul [ sv1 \ h1 ; sv2 \ h2; \ h3 ] h4 =>
      find_term_const_aff32_arm sv1 sv2
  | _ => None
  end.

Definition build_const_aff32_arm l := fSop (Ointconst l) fSnil.
Definition build_mul_aff32_arm sv1 sv2 := fSop Omul (make_lfsv_cmp false sv1 sv2).
Definition build_flsv_single sv := fScons sv fSnil.

Definition scale_aff32_arm l1 sv :=
  match find_mul_aff32_arm sv with
  | Some (l2, sv') =>
      let const := build_const_aff32_arm (Int.mul l1 l2) in
      build_mul_aff32_arm const sv'
  | None =>
      match find_subterm_aff32_arm sv with
      | Some (inl l2) =>
          build_const_aff32_arm (Int.mul l1 l2)
      | _ =>
          let const := build_const_aff32_arm l1 in
          build_mul_aff32_arm const sv
      end
  end.

Function is_aff32_arm sv :=
  match sv with
  | Sfoldr op l sv0 h =>
      if select_op_aff32_arm op then Some ((Oadd, l), sv0)
      else None
  | _ => None
  end.

Definition merge_aff32_arm sv1 sv2 :=
  match find_mul_aff32_arm sv1, find_mul_aff32_arm sv2 with
  | Some (l1, sv1), Some (l2, sv2) =>
      let const := build_const_aff32_arm (Int.add l1 l2) in
      Some (build_mul_aff32_arm const sv1)
  | Some (l, sv), None
  | None, Some (l, sv) =>
      let const := build_const_aff32_arm (Int.add Int.one l) in
      Some (build_mul_aff32_arm const sv)
  | _, _ => match find_subterm_aff32_arm sv1 with
            | Some (inr _) =>
                let const := build_const_aff32_arm (Int.repr 2) in
                Some (build_mul_aff32_arm const sv1)
            | _ => None
            end
  end.

Definition acc0_aff32_arm sv1 sv2 :=
  match find_subterm_aff32_arm sv1, find_subterm_aff32_arm sv2 with
  | Some (inl l1), Some (inl l2) => build_const_aff32_arm (Int.add l1 l2)
  | _, _ => fSop op_aff32_arm (make_lfsv_cmp false sv1 sv2)
  end.

Definition compare_aff32_arm sv1 sv2 :=
  match find_mul_aff32_arm sv1, find_mul_aff32_arm sv2 with
  | Some (l1, sv1), Some (l2, sv2) => fast_cmp sval_get_hid sv1 sv2
  | Some (l, sv), None => fast_cmp sval_get_hid sv sv2
  | None, Some (l, sv) => fast_cmp sval_get_hid sv sv1
  | _, _ => fast_cmp sval_get_hid sv1 sv2
  end.

Declare Scope sum_type_scope.

Notation "'INL' X <- A 'IN' B" := (match A with inl X => B | inr _ => None end)
         (at level 200, X name, A at level 100, B at level 200)
         : sum_type_scope.

Local Open Scope sum_type_scope.

Definition foldrof_aff32_arm sv: (operation * list_sval * sval) :=
  match is_aff32_arm sv with
  | Some (op, lsv, sv0) => (op, lsv, sv0)
  | None =>
      match find_subterm_aff32_arm sv with
      | Some (inl l) => (op_aff32_arm, fSnil, build_const_aff32_arm l)
      | _ =>
          let lsv := build_flsv_single sv in
          (op_aff32_arm, lsv, build_const_aff32_arm Int.zero)
      end
  end.

Local Open Scope lazy_bool_scope.

Definition add_foldr_aff32_arm sv1 sv2 :=
  let (t1, sv0_1) := foldrof_aff32_arm sv1 in let (op1, lsv1) := t1 in
  let (t2, sv0_2) := foldrof_aff32_arm sv2 in let (op2, lsv2) := t2 in
  if eq_operation op1 op2 &&& select_op_aff32_arm op1 then
    let lsv := merge merge_aff32_arm compare_aff32_arm lsv1 lsv2 in
    SOME s_l1_sv <- find_subterm_aff32_arm sv0_1 IN
    SOME s_l2_sv <- find_subterm_aff32_arm sv0_2 IN
    INL l1 <- s_l1_sv IN INL l2 <- s_l2_sv IN
    let const := build_const_aff32_arm (Int.add l1 l2) in
    Some (fSfoldr op1 lsv const)
  else None.

(** Rewriting SR *)

Set Printing Projections.

Definition op_strength_reduction (op: operation) (lsv: list sval) :=
  match op, lsv with
  | Oaddimm l, sv :: nil =>
      let const := build_const_aff32_arm l in
      add_foldr_aff32_arm const sv
  | Oshift sa, sv :: nil =>
      match sa with
      | Slsl a =>
          if negb (Int.ltu a.(s_amount) Int.iwordsize) then None else
          let l := Int.shl Int.one a.(s_amount) in
          Some (rescale select_op_aff32_arm (scale_aff32_arm l) sv)
      | _ => None
      end
  | Oaddshift sa, sv1 :: sv2 :: nil =>
      match sa with
      | Slsl a =>
          if negb (Int.ltu a.(s_amount) Int.iwordsize) then None else
          let l := Int.shl Int.one a.(s_amount) in
          match find_subterm_aff32_arm sv1 with
          | Some (inl l2) => let const := build_const_aff32_arm l2 in
                 add_foldr_aff32_arm const (rescale select_op_aff32_arm (scale_aff32_arm l) sv2)
          | _ => add_foldr_aff32_arm sv1 (rescale select_op_aff32_arm (scale_aff32_arm l) sv2)
          end
      | _ => None
      end
  | Oadd, sv1 :: sv2 :: nil => add_foldr_aff32_arm sv1 sv2
  | Omul, sv1 :: sv2 :: nil =>
      SOME l_sv <- find_term_const_aff32_arm sv1 sv2 IN
      let (l, sv) := l_sv in
      Some (rescale select_op_aff32_arm (scale_aff32_arm l) sv)
  | Omla, sv1 :: sv2 :: sv3 :: nil =>
      SOME l_sv <- find_term_const_aff32_arm sv1 sv2 IN
      let (l, sv) := l_sv in
      match find_subterm_aff32_arm sv3 with
      | Some (inl l2) =>
          let const := build_const_aff32_arm l2 in
          add_foldr_aff32_arm const (rescale select_op_aff32_arm (scale_aff32_arm l) sv)
      | _ =>
          add_foldr_aff32_arm sv3 (rescale select_op_aff32_arm (scale_aff32_arm l) sv)
      end
  | _, _ => None
  end.

(** Target op simplifications using "fake" values *)

Definition rewrite_ops (RRULES: rrules_set) (op: operation) (lsv: list sval) (iinfo : option BTL.inst_info)
  : option (sval * list okclause) :=
  match RRULES with
  | RRexpansions =>
      SOME sv <- target_op_expanse op lsv IN
      Some (sv, nil)
  | RRlct true _ =>
      SOME sv <- op_strength_reduction op lsv IN
      Some (sv, nil)
  | _ => None
  end.

Definition rewrite_cbranches (RRULES: rrules_set)
  (cond: condition) (args: list sval) (iinfo : BTL.inst_info) : option (condition * list_sval * list okclause) :=
  None.

(** * Branch pruning *)

Local Open Scope impure_scope.

Definition branch_pruning (cond: condition) (lsv: list_sval): ?? (option bool) := RET None.
