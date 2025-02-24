(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Rozeanne Madondo   VERIMAG, UGA                   *)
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
Require Import IntPromotionCommon IntPromotion. 
Require Import FunInd.

Import Notations.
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

(** Rewriting promotions *)


Definition promote_sval (sgn : bool) (sv : sval) : sval :=
  fSop (Oextend (if sgn then Xsgn32 else Xuns32) (mk_amount64 Int.zero)) (fScons sv fSnil).

Definition promote_svalb (sgn : bool) (sv : sval) (b : bool) : sval :=
  if b then promote_sval sgn sv else sv.

Definition ok_cast_sgn (sgn ceq sgn' : bool) : bool :=
  ceq || bool_eq sgn' sgn.


Definition unpromote_arg (sgn ceq : bool) (arg : sval) (prom : bool) : option sval :=
  if prom
  then match arg with
       | Sop (Oextend sign {| a64_amount := shift |}) (Scons arg (Snil _) _) _ =>
          if Int.eq_dec shift Int.zero
          then ASSERT (ok_cast_sgn sgn ceq (testsign sign)) IN Some arg
          else None
       | _ => None
       end
  else Some arg.

Fixpoint unpromote_args (sgn : bool) (args : list sval) (pargs : list bool) (cargs : list bool)
  : option (list_sval) :=
  match args, pargs, cargs with
  | nil, nil, nil => Some fSnil
  | arg :: args, prom :: pargs, ceq :: cargs =>
      SOME r0 <- unpromote_arg  sgn ceq arg prom     IN
      SOME rs <- unpromote_args sgn args pargs cargs IN
      Some (fScons r0 rs)
  | _, _, _ => None
  end.

Definition unpromote_op (op : operation) (args : list sval) (iinfo : option inst_info):
  option (sval * list okclause) :=
  SOME iinfo <- iinfo IN
  match iinfo.(inst_promotion) with
  | IPromotedOp op0 prom sgn ret_sgn =>
      (* In this case, we should always return Some (None means that there is a bug somewhere) *)
      SOME op' <- op_prom_sgb sgn prom                                IN
      ASSERT (eq_operation op' op)                                    IN
      ASSERT (ok_cast_sgn sgn prom.(op_prom_res_eq) ret_sgn)          IN
      SOME args0 <- unpromote_args sgn args
                        prom.(op_prom_args) prom.(op_prom_args_eq)    IN
      let sv0 := fSop op0 args0                                       in
      let okc := fOKpromotableOp op0 prom args0                       in
      Some (promote_svalb ret_sgn sv0 prom.(op_prom_res), okc :: nil)
  | _ => None
  end.

(** Choosing what to do according to rewriting rules set *)

Definition rewrite_ops (RRULES: rrules_set) (op: operation) (lsv: list sval) (iinfo : option BTL.inst_info)
  : option (sval * list okclause) :=
  match RRULES with
  | RRlct true _ => SOME sv <- op_strength_reduction op lsv IN
                    Some (sv, nil)
  | RRpromotion  => unpromote_op op lsv iinfo
  | _ => None
  end.

Definition unpromote_condition (cond : condition) (args : list sval) (iinfo : inst_info)
  : option (condition * list_sval * list okclause) :=
  match iinfo.(inst_promotion) with
  | IPromotedCond cond0 prom sgn =>
      (* In this case, we should always return Some *)
      SOME cond' <- cond_prom_sgb sgn prom                                  IN
      ASSERT (eq_condition cond' cond)                                      IN
      SOME args0 <- unpromote_args sgn args
                        (map (fun _ => true) args) prom.(cond_prom_args_eq) IN
      let okc := fOKpromotableCond cond0 prom args0                         in
      Some (cond0, args0, okc :: nil)
  | _ => None
  end.


Definition rewrite_cbranches (RRULES: rrules_set)
  (cond: condition) (args: list sval) (iinfo : BTL.inst_info) : option (condition * list_sval * list okclause) :=
  match RRULES with
  | RRpromotion => unpromote_condition cond args iinfo
  | _ => None
  end.

(** * Branch pruning *)

Local Open Scope impure_scope.

Definition branch_pruning (cond: condition) (lsv: list_sval): ?? (option bool) := RET None.
 
