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
open Maps
open AST
open BTL
open BTLtypes
open BTLcommonaux
open RTLcommonaux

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
        Printf.eprintf "Oaddshift %d [ x%d, x%d ]\n" (Camlcoq.Z.to_int l) (p2i a1) (p2i a2);
        let l = Integers.Int.shl Integers.Int.one l in
        (match o_pc with
         | Some pc ->
           (aff_mul_int32_uset pc dst a2 l false;
            if is_constant_reg a1 then
              aff_add1_int32_uset pc dst dst (get_const_from_reg a1) true
            else
              aff_add2_int32_uset pc dst dst a1 true)
         | _ -> ());
        Some (CSR (SRmul, op, args))
    | Oaddimm l, [ a1 ] ->
        (match o_pc with Some pc -> aff_add1_int32_uset pc dst a1 l true | _ -> ());
         if dst <> a1 then Some (CSR (SRadd, op, args)) else None
           | _ -> None
         else None

(** Returns true for multiplicative SR operations working with immediates. *)
let is_immediate_sr_op : operation -> bool = function Oshift (Slsl l) -> true | _ -> false

(* Extracting the constant value from a SR key. *)
let extract_ckey_const : ckey_t -> ci32 = function
  | CSR (SRmul, Oshift (Slsl l), _) -> Integers.Int.shl Integers.Int.one l
  | CSR (SRmul, Omul, args) ->
      let r = List.find is_constant_reg args in
      get_const_from_reg r
  | CSR (SRmul, Omla, [ a1; a2; a3 ]) ->
      let r = List.find is_constant_reg [ a1 ; a2 ] in
      get_const_from_reg r
  | _ -> failwith "extract_ckey_const: unsupported ckey"


(* This is the operation that we will use to insert an update in SR. *)
let mk_sr_update_op (l: ci32): operation = Oaddimm l
let is_sr_update_op : operation -> sr_size option = function Oaddimm _ -> Some SR32 | _ -> None

let is_affine_op : operation -> bool = function
  | Oaddshift (Slsl _) | Oaddimm _ | Omla | Oadd | Oshift _ | Omul -> true
  | _ -> false

let get_block (im : OrdIS.t IM.t) : int =
  let nb_block = ref Int.zero in
  IM.iter (fun k v -> nb_block := k) im;
  (!nb_block)

(* Auxiliary function needed to refold MULL and ADD in MADD operation *)
let get_numblock_from_ib ib lcandidates : int =
  match ib with
  | Bop (Omul, args, dst, iinfo) ->
      if List.exists (fun (ckey, cand) -> ckey = (CSR (SRmul, Omul, args))) lcandidates then
      let (ckey, cand) =
        List.find (fun (ckey, cand) -> ckey = (CSR (SRmul, Omul, args))) lcandidates in
      (get_block cand.lhs) else 0
  | Bop (Oadd, args, dst, iinfo) ->
      if List.exists (fun (ckey, cand) ->
        match ckey with
        | CCM (CMop (NOTRAP, Oadd, args)) -> true
        | CSR (SRadd, Oadd, args) -> true
        | _ -> false) lcandidates
      then let (ckey, cand) = List.find (fun (ckey, cand) ->
        match ckey with
        | CCM (CMop (NOTRAP, Oadd, args)) -> true
        | CSR (SRadd, Oadd, args) -> true
        | _ -> false) lcandidates in
      (get_block cand.lhs) else 0
  | _ -> 0

(** Main function that refold simplified operations in the btl code. See simplify_trivial_ops *)
let refold_ops btl id2blk lcandidates =
  let gm = ref PTree.empty in
  let rec refold_ops_rec pc ib =
    match ib with
    | Bseq (Bop (Omul, [ a1; a2 ], dst, iinfo), Bop (Oadd, [ a3; a4 ], dst1, iinfo1)) ->
        if (iinfo.iinfo_shadow.unfolded = 1) && (iinfo1.iinfo_shadow.unfolded = 1) && (dst = a4) then
          Bop (Omla, [ a1; a2; a3 ], dst1, def_iinfo ())
        else ib
    (*
    | Bseq (Bop (Oaddshift (Slsl n), [ a1; a2 ], at, iinfo1),
            Bload (trap, chunk, Aindexed z, [ at' ], dst, iinfo2)) when
      (iinfo1.iinfo_shadow.unfolded = 1) && (iinfo2.iinfo_shadow.unfolded = 1) && (at = at') && (z = Z.zero) ->
        Bload (trap, chunk, Aindexed2shift (Slsl n), [ a1; a2 ], dst, def_iinfo ())
    | Bseq (Bop (Oaddshift (Slsl n), [ a1; a2 ], at, iinfo1),
            Bstore (chunk, Aindexed z, [ at' ], dst, iinfo2)) when
      (iinfo1.iinfo_shadow.unfolded = 1) && (iinfo2.iinfo_shadow.unfolded = 1) && (at = at') && (z = Z.zero) ->
        Bstore (chunk, Aindexed2shift (Slsl n), [ a1; a2 ], dst, def_iinfo ())
    *)
    | Bseq (ib1, ib2) ->
        Bseq (refold_ops_rec pc ib1, refold_ops_rec pc ib2)
    | ib -> ib
  in
  let btl_refold = ref PTree.empty in
  List.iter
    (fun (pc, ibf) ->
       let ib' = refold_ops_rec pc ibf.entry in
       let ibf' = mk_ibinfo ib' ibf.binfo in
       btl_refold := PTree.set pc ibf' !btl_refold)
     (PTree.elements btl);
     (!btl_refold, !gm)

let simplify_trivial_ops btl id2blk =
  let gm = ref PTree.empty in
  let rec simplify_trivial_ops_rec pc ib =
    match ib with
    | Bop (Omla, [ a1; a2; a3 ], dst, iinfo) ->
      llog 2 "UNFOLD\n";
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (is_c1 || is_c2) && a3 = dst then
        let at = r2pi () in
        Bseq (Bop (Omul, [ a1; a2 ], at, BTL.make_def_inst_info (def_iinfo_unfolded 1)),
              Bop (Oadd, [ a3; at ], dst, BTL.make_def_inst_info (def_iinfo_unfolded 1)))
      else ib
    (* this was a handmade shift extraction inside load/store insts adressings
    | Bload (trap, chunk, Aindexed2shift (Slsl n), [ a1; a2 ], dst, iinfo) ->
        let at = r2pi () in
        Bseq (Bop (Oaddshift (Slsl n), [ a1; a2 ], at, BTL.make_def_inst_info (def_iinfo_unfolded 1)),
              Bload (trap, chunk, Aindexed Z.zero, [ at ], dst, BTL.make_def_inst_info (def_iinfo_unfolded 1)))
    | Bstore (chunk, Aindexed2shift (Slsl n), [ a1; a2 ], from, iinfo) ->
        let at = r2pi () in
        Bseq (Bop (Oaddshift (Slsl n), [ a1; a2 ], at, BTL.make_def_inst_info (def_iinfo_unfolded 1)),
              Bstore (chunk, Aindexed Z.zero, [ at ], from, BTL.make_def_inst_info (def_iinfo_unfolded 1)))
    *)
    | Bseq (ib1, ib2) ->
        Bseq (simplify_trivial_ops_rec pc ib1, simplify_trivial_ops_rec pc ib2)
    | ib -> ib
  in
  let btl' = ref PTree.empty in
  List.iter
    (fun (pc, ibf) ->
      let ib' = simplify_trivial_ops_rec pc ibf.entry in
      let clone bi = {bi with bnumb = bi.bnumb} in
      let ibf' = mk_ibinfo ib' (clone ibf.binfo) in
      btl' := PTree.set pc ibf' !btl')
    (PTree.elements btl);
  (!btl', !gm)
