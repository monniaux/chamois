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

(** Backend specific functions for the LCT algorithm *)

open Op
open Camlcoq
open LazyCodeCore

let is_constant_op : operation -> bool = function
  | Ointconst _ -> true
  | _ -> false

let get_const_from_reg (r : P.t) : ci32 =
  match Hashtbl.find constants r with
  | Ointconst i, _ -> i
  | _ -> failwith "get_const_from_reg: unsupported constant"

  (** Matching "injuring" operations, which slightly modify the value of a
  variable with a constant argument: for now, we only target immediate
  additions and additions whose at least one argument was detected as
  a constant by the [is_constant_op] function above. *)
let match_injuring_op (op: operation) (args: P.t list) (dst: P.t) (cargs: P.t list): (P.t * ci32) option =
  let check_arg_dst arg =
    match List.find_opt (P.( = ) arg) cargs with Some reg -> reg = dst | None -> false
  in
  match op with
  | Oaddimm l ->
      let arg = List.hd args in
      if check_arg_dst arg then Some (arg, l) else None
  | Oadd ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && (not is_c2) then None
      else
        let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
        if check_arg_dst ax then Some (ax, get_const_from_reg ac) else None
  | _ -> None

(** Auxiliary function for candidate detection.
    The [o_pc] parameter must be defined when calling from the
    detection procedure, as we use the destination register to initialize
    affine forms. Otherwise, it may be None when the call comes from
    the forward replace function.
    Currently, we target multiplication, additions and shifts *)
let is_sr_candidate_op (op : operation) (args : P.t list) (dst : P.t) (o_pc : P.t option) :
  ckey_t option =
    if flags.ok_sr then
    match (op, args) with
    | Omul, [ a1; a2 ] ->
        let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
        if is_c1 || is_c2 then (
          let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
          (match o_pc with
           | Some pc -> aff_mul_int32_uset pc dst ax (get_const_from_reg ac) false
           | _ -> ());
           Some (CSR (SRmul, op, args)))
        else None
    | Oshift (Slsl l), [ a1 ] ->
        let l = Integers.Int.shl Integers.Int.one l in
          (match o_pc with Some pc -> aff_mul_int32_uset pc dst a1 l false | _ -> ());
           Some (CSR (SRmul, op, args))
    | Omla, [ a1; a2; a3 ] ->
        let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
        if is_c1 || is_c2 then (
          let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
          (match o_pc with
           | Some pc ->
               (aff_mul_int32_uset pc dst ax (get_const_from_reg ac) false;
                if is_constant_reg a3 then aff_add1_int32_uset pc dst dst (get_const_from_reg a3) true
                else aff_add2_int32_uset pc dst dst a3 true)
           | _ -> ());
          Some (CSR (SRmul, op, args)))
        else None
    | Oadd, [ a1; a2 ] ->
        (match o_pc with Some pc -> aff_add2_int32_uset pc dst a1 a2 false | _ -> ());
        Some (CSR (SRadd, op, args))
    | Oaddshift (Slsl l), [ a1; a2 ] ->
        let l = Integers.Int.shl Integers.Int.one l in
        (match o_pc with
         | Some pc ->
           (aff_mul_int32_uset pc dst a2 l false;
            if is_constant_reg a1 then
              aff_add1_int32_uset pc dst dst (get_const_from_reg a1) true
            else aff_add2_int32_uset pc dst dst a1 true)
         | _ -> ());
        Some (CSR (SRmul, op, args))
    | Oaddimm l, [ a1 ] ->
        (match o_pc with Some pc -> aff_add1_int32_uset pc dst a1 l true | _ -> ());
        None
    | _ -> None
    else None

(** Returns true for multiplicative SR operations working with immediates. *)
let is_immediate_sr_op : operation -> bool = function Oshift (Slsl l) -> true | _ -> false

(* This is the operation that we will use to insert an update in SR. *)
let mk_sr_update_op (l: ci32): operation = Oaddimm l
let is_sr_update_op : operation -> sr_size option = function Oaddimm _ -> Some SR32 | _ -> None

let is_affine_op : operation -> bool = function
  | Oaddshift (Slsl _) | Oaddimm _ | Omla | Oadd | Oshift _ | Omul -> true
  | _ -> false
