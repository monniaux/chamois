(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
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
Require Import Asmgen.
Require Import OptionMonad ImpHCons.
Require Import IntPromotionCommon.
Require Import FunInd.

Import SvalNotations.
Import PureComparisons.

(** Functions to manage lists of "fake" values *)

Definition make_lfsv_cmp (is_inv: bool) (fsv1 fsv2: sval) : list_sval :=
  let (fsvfirst, fsvsec) := if is_inv then (fsv1, fsv2) else (fsv2, fsv1) in
  let lfsv := fScons fsvfirst fSnil in
  fScons fsvsec lfsv.


Local Open Scope option_monad_scope.
Local Open Scope positive_scope.

(** * Affine terms rewritings *)

Declare Scope hashlist_match.
Notation "'[]'" := (Snil _): hashlist_match.
Notation "'[' sv1 ';' sv2 ']'" := (Scons sv1 (Scons sv2 (Snil _) _) _): hashlist_match.

Declare Scope hashlist_full.
Notation "[ \ h ]" := (Snil h): hashlist_full.
Notation "[ sv1 \ h1 ; sv2 \ h2 ; \ h3 ]" := (Scons sv1 (Scons sv2 (Snil h1) h2) h3) (h2 at next level): hashlist_full.

Local Open Scope hashlist_full.

Definition op_aff64_aarch64 := Oaddl.

Function select_op_aff64_aarch64 op :=
  match op with
  | Oaddl => true
  | _ => false
  end.

Function find_subterm_aff64_aarch64 sv :=
  match sv with
  | Sinput true r h => Some (inr r)
  | Sop (Olongconst l) [ \ h1 ] h2 => Some (inl l)
  | _ => None
  end.

Definition find_term_const_aff64_aarch64 sv1 sv2 :=
  match find_subterm_aff64_aarch64 sv1, find_subterm_aff64_aarch64 sv2 with
  | Some (inl l), _ => Some (l, sv2)
  | _, Some (inl l) => Some (l, sv1)
  | _, _ => None
  end.

Function find_mul_aff64_aarch64 sv :=
  match sv with
  | Sop Omull [ sv1 \ h1 ; sv2 \ h2; \ h3 ] h4 =>
      find_term_const_aff64_aarch64 sv1 sv2
  | _ => None
  end.

Definition build_const_aff64_aarch64 l := fSop (Olongconst l) fSnil.
Definition build_mul_aff64_aarch64 sv1 sv2 := fSop Omull (make_lfsv_cmp false sv1 sv2).
Definition build_flsv_single sv := fScons sv fSnil.

Definition scale_aff64_aarch64 l1 sv :=
  match find_mul_aff64_aarch64 sv with
  | Some (l2, sv') =>
      let const := build_const_aff64_aarch64 (Int64.mul l1 l2) in
      build_mul_aff64_aarch64 const sv'
  | None =>
      match find_subterm_aff64_aarch64 sv with
      | Some (inl l2) =>
          build_const_aff64_aarch64 (Int64.mul l1 l2)
      | _ =>
          let const := build_const_aff64_aarch64 l1 in
          build_mul_aff64_aarch64 const sv
      end
  end.

Function is_aff64_aarch64 sv :=
  match sv with
  | Sfoldr op l sv0 h =>
      if select_op_aff64_aarch64 op then Some ((Oaddl, l), sv0)
      else None
  | _ => None
  end.

Definition merge_aff64_aarch64 sv1 sv2 :=
  match find_mul_aff64_aarch64 sv1, find_mul_aff64_aarch64 sv2 with
  | Some (l1, sv1), Some (l2, sv2) =>
      let const := build_const_aff64_aarch64 (Int64.add l1 l2) in
      Some (build_mul_aff64_aarch64 const sv1)
  | Some (l, sv), None
  | None, Some (l, sv) =>
      let const := build_const_aff64_aarch64 (Int64.add Int64.one l) in
      Some (build_mul_aff64_aarch64 const sv)
  | _, _ => match find_subterm_aff64_aarch64 sv1 with
            | Some (inr _) =>
                let const := build_const_aff64_aarch64 (Int64.repr 2) in
                Some (build_mul_aff64_aarch64 const sv1)
            | _ => None
            end
  end.

Definition acc0_aff64_aarch64 sv1 sv2 :=
  match find_subterm_aff64_aarch64 sv1, find_subterm_aff64_aarch64 sv2 with
  | Some (inl l1), Some (inl l2) => build_const_aff64_aarch64 (Int64.add l1 l2)
  | _, _ => fSop op_aff64_aarch64 (make_lfsv_cmp false sv1 sv2)
  end.

Definition compare_aff64_aarch64 sv1 sv2 :=
  match find_mul_aff64_aarch64 sv1, find_mul_aff64_aarch64 sv2 with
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

Definition foldrof_aff64_aarch64 sv: (operation * list_sval * sval) :=
  match is_aff64_aarch64 sv with
  | Some (op, lsv, sv0) => (op, lsv, sv0)
  | None =>
      match find_subterm_aff64_aarch64 sv with
      | Some (inl l) => (op_aff64_aarch64, fSnil, build_const_aff64_aarch64 l)
      | _ =>
          let lsv := build_flsv_single sv in
          (op_aff64_aarch64, lsv, build_const_aff64_aarch64 Int64.zero)
      end
  end.

Local Open Scope lazy_bool_scope.

Definition add_foldr_aff64_aarch64 sv1 sv2 :=
  let (t1, sv0_1) := foldrof_aff64_aarch64 sv1 in let (op1, lsv1) := t1 in
  let (t2, sv0_2) := foldrof_aff64_aarch64 sv2 in let (op2, lsv2) := t2 in
  if eq_operation op1 op2 &&& select_op_aff64_aarch64 op1 then
    let lsv := merge merge_aff64_aarch64 compare_aff64_aarch64 lsv1 lsv2 in
    SOME s_l1_sv <- find_subterm_aff64_aarch64 sv0_1 IN
    SOME s_l2_sv <- find_subterm_aff64_aarch64 sv0_2 IN
    INL l1 <- s_l1_sv IN INL l2 <- s_l2_sv IN
    let const := build_const_aff64_aarch64 (Int64.add l1 l2) in
    Some (fSfoldr op1 lsv const)
  else None.

(** Rewriting SR *)

Set Printing Projections.

Definition op_strength_reduction (op: operation) (lsv: list sval) :=
  match op, lsv with
  | Oaddlimm l, sv :: nil =>
      let const := build_const_aff64_aarch64 l in
      add_foldr_aff64_aarch64 const sv
  | Oshiftl s a, sv :: nil => 
      match s with
        | Slsl => 
                  if negb (Int.ltu a.(a64_amount) Int64.iwordsize') then None else
                  let l := Int64.shl' Int64.one a.(a64_amount) in
                  Some (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv)
        | _ => None
        end
  | Oaddlshift s a, sv1 :: sv2 :: nil =>
      match s with
        | Slsl => 
                  if negb (Int.ltu a.(a64_amount) Int64.iwordsize') then None else
                  let l := Int64.shl' Int64.one a.(a64_amount) in
                  match find_subterm_aff64_aarch64 sv1 with
                  | Some (inl l2) => let const := build_const_aff64_aarch64 l2 in
                         add_foldr_aff64_aarch64 const (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv2)
                  | _ => add_foldr_aff64_aarch64 sv1 (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv2)
                  end
        | _ => None
        end
  | Oaddl, sv1 :: sv2 :: nil =>
      add_foldr_aff64_aarch64 sv1 sv2
  | Omull, sv1 :: sv2 :: nil =>
      SOME l_sv <- find_term_const_aff64_aarch64 sv1 sv2 IN
      let (l, sv) := l_sv in
      Some (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv)
  | Omulladd, sv1 :: sv2 :: sv3 :: nil =>
      SOME l_sv <- find_term_const_aff64_aarch64 sv2 sv3 IN
      let (l, sv) := l_sv in
      match find_subterm_aff64_aarch64 sv1 with
      | Some (inl l2) => let const := build_const_aff64_aarch64 l2 in
                         add_foldr_aff64_aarch64 const (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv)
      | _ => add_foldr_aff64_aarch64 sv1 (rescale select_op_aff64_aarch64 (scale_aff64_aarch64 l) sv)
      end
  | _, _ => None
  end.

Local Close Scope positive_scope.

(** Choosing what to do according to rewriting rules set *)

Definition rewrite_ops (RRULES: rrules_set) (op: operation) (lsv: list sval) (iinfo : option BTL.inst_info)
  : option (sval * list okclause) :=
  match RRULES with
  | RRlct true _ => SOME sv <- op_strength_reduction op lsv IN
                    Some (sv, nil)
  | _ => None
  end.

Definition rewrite_cbranches (RRULES: rrules_set)
  (cond: condition) (args: list sval) (iinfo : BTL.inst_info) : option (condition * list_sval * list okclause) :=
  None.
