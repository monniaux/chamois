(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        VERIMAG, UGA                   *)
(*           Hugo Strappazzon   VERIMAG, UGA                   *)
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
open BTL
open RTLcommonaux
open BTLcommonaux

let is_constant_op : operation -> bool = function
  | Olongconst _ -> true
  | Ointconst _ -> false  (*Only considering long for now*)
  | _ -> false


let get_const_from_reg (r : P.t) : ci64 =
  match Hashtbl.find constants r with
  | Olongconst l, _ -> l
  | _ -> failwith "get_const_from_reg: unsupported constant"

(** Matching "injuring" operations, which slightly modify the value of a
  variable with a constant argument: for now, we only target immediate
  additions and additions whose at least one argument was detected as
  a constant by the [is_constant_op] function above.
  Only on long (not int). *)
let match_injuring_op (op : operation) (args : P.t list) (dst : P.t) (cargs : P.t list) :
   (P.t * ci64) option =
  let check_arg_dst arg = 
    match List.find_opt (P.( = ) arg) cargs with Some reg -> reg = dst | None -> false
  in
  match op with
  | Oaddlimm l ->
    let arg = List.hd args in
    if check_arg_dst arg then Some (arg, l) else None
  | Oaddl ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && (not is_c2) then None
      else
        let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
        if check_arg_dst ax then Some (ax, get_const_from_reg ac) else None
  | Oaddimm _ -> None
  | Oadd -> None
  | _ -> None

(** Auxiliary function for candidate detection.
    The [o_pc] parameter must be defined when calling from the
    detection procedure, as we use the destination register to initialize
    affine forms. Otherwise, it may be None when the call comes from
    the forward replace function.
    Currently, we target multiplication, additions and shifts (additive multiplication still not working)
    Only on long (not int). *)
  let is_sr_candidate_op (op : operation) (args : P.t list) (dst : P.t) (o_pc : P.t option) :
  ckey_t option =
  if flags.ok_sr then
    match (op, args) with
    | Omull, [ a1; a2 ] ->
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if is_c1 || is_c2 then (
        let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
        (match o_pc with
        | Some pc -> aff_mul_int64_uset pc dst ax (get_const_from_reg ac) false
        | _ -> ());
        Some (CSR (SRmul, op, args)))
      else None
    | Oshiftl (Slsl, l), [ a1 ] ->
      let l = Integers.Int64.shl Integers.Int64.one l in
      (match o_pc with Some pc -> aff_mul_int64_uset pc dst a1 l false | _ -> ());
      Some (CSR (SRmul, op, args))
    | Omulladd, [ a1; a2; a3] -> 
      let is_c2 = is_constant_reg a2 and is_c3 = is_constant_reg a3 in
      if is_c2 || is_c3 then (
        let ax, ac = if is_c2 then (a3, a2) else (a2, a3) in
          (match o_pc with
          | Some pc -> (aff_mul_int64_uset pc dst ax (get_const_from_reg ac) false; 
                                                                 if is_constant_reg a1 then aff_add1_int64_uset pc dst dst (get_const_from_reg a1) true
                                                                 else aff_add2_int64_uset pc dst dst a1 true
          )
          | _ -> ());
          Some (CSR (SRmul, op, args)))
      else None 
    | Oaddl, [ a1; a2 ] ->
        (match o_pc with Some pc -> aff_add2_int64_uset pc dst a1 a2 false | _ -> ());
        Some (CSR (SRadd, op, args))
    | Oaddlimm l, [ a1 ] ->
        (match o_pc with Some pc -> aff_add1_int64_uset pc dst a1 l true | _ -> ());
        if dst <> a1 then Some (CSR (SRadd, op, args)) else None
    | _ -> None
    else None

(** Returns true for multiplicative SR operations working with immediates. *)
let is_immediate_sr_op : operation -> bool = function Oshiftl (Slsl, l) -> true | _ -> false

(* Extracting the constant value from a SR key. *)
let extract_ckey_const : ckey_t -> ci64 = function
  | CSR (SRmul, Oshiftl (Slsl, l), _) -> Integers.Int64.shl Integers.Int64.one l
  | CSR (SRmul, Omull, args) ->
      let r = List.find is_constant_reg args in
      get_const_from_reg r
  | CSR (SRmul, Omulladd, [ a1; a2; a3]) ->
      let r = List.find is_constant_reg [ a2; a3] in
      get_const_from_reg r
  | _ -> failwith "extract_ckey_const: unsupported ckey"


(* This is the operation that we will use to insert an update in SR. *)
let mk_sr_update_op (l : ci64) : operation = Oaddlimm l
let is_sr_update_op : operation -> bool = function Oaddlimm _ -> true | _ -> false

let is_affine_op : operation -> bool = function
  | Oaddlimm _ | Omulladd | Oaddl | Oshiftl _ | Omull -> true
  | _ -> false

let get_block (im : OrdIS.t IM.t) : int =
  let nb_block = ref Int.zero in
  IM.iter (fun k v -> nb_block := k) im;
  (!nb_block)

(* Auxiliary function needed to refold MULL and ADD in MADD operation *)

let get_numblock_from_ib ib lcandidates : int =
  match ib with
  | Bop(Omull, args, dst, iinfo) -> 
      if List.exists (fun (ckey, cand) -> ckey = (CSR (SRmul, Omull, args))) lcandidates then
      let (ckey, cand) =
        List.find (fun (ckey, cand) -> ckey = (CSR (SRmul, Omull, args))) lcandidates in
      (get_block cand.lhs) else 0
  | Bop(Oaddl, args, dst, iinfo) ->
      if List.exists (fun (ckey, cand) -> match ckey with
                                          | CCM (CMop (NOTRAP, Oaddl, args)) -> true
                                          | CSR (SRadd, Oaddl, args) -> true
                                          | _ -> false) lcandidates 
      then let (ckey, cand) = List.find (fun (ckey, cand) -> match ckey with
                                          | CCM (CMop (NOTRAP, Oaddl, args)) -> true
                                          | CSR (SRadd, Oaddl, args) -> true
                                          | _ -> false) lcandidates in
      (get_block cand.lhs) else 0
  | _ -> 0

(* modify the <unfolded> field in the iinfo_shadow of the target add operation *)
let modify_add (btl : code) a b =
  let rec modify_rec (pc, ib) =
    match ib with
    | Bop(Oaddl, [a; b], dst, iinfo) ->
        if iinfo.iinfo_shadow.inumb = -1 then iinfo.iinfo_shadow.unfolded <- 2 else ()
    | Bseq(ib1,ib2) -> modify_rec (pc, ib1); modify_rec (pc, ib2)
    | _ -> ()
  in
  List.iter (fun (pc,ib) -> modify_rec (pc, ib.entry)) (PTree.elements btl)

(* Main function that refold operations in the btl code *)
let refold_ops btl id2blk lcandidates =
  let gm = ref PTree.empty in
  let rec refold_ops_rec pc ib =
    match ib with
    | Bop(Omull, [ a1; a2 ], dst, iinfo) -> if iinfo.iinfo_shadow.unfolded = 1 then
     (if (List.exists (fun (ckey, cand) -> 
        match ckey with
        | CCM (CMop (NOTRAP, Oaddl, [a; dst])) ->
            (get_numblock_from_ib ib lcandidates) = (get_block cand.lhs)
        | CSR (SRadd, Oaddl, [a; dst]) ->
            (get_numblock_from_ib ib lcandidates) = (get_block cand.lhs)
        | _ -> false)
          lcandidates)
      then (let (ckey, cand) = List.find (fun (ckey, cand) ->
        match ckey with
        | CCM (CMop (NOTRAP, Oaddl, [a; dst])) ->
            (get_numblock_from_ib ib lcandidates) = (get_block cand.lhs)
        | CSR (SRadd, Oaddl, [a; dst]) ->
            (get_numblock_from_ib ib lcandidates) = (get_block cand.lhs)
        | _ -> false) lcandidates in
        match ckey with
        | CCM (CMop (NOTRAP, Oaddl, [a; dst])) ->
            (modify_add btl a dst); Bop(Omulladd, [ a; a1; a2 ], a, def_iinfo ())
        | CSR (SRadd, Oaddl, [a;dst]) ->
            (modify_add btl a dst);Bop(Omulladd, [ a; a1; a2 ], a, def_iinfo ())
        | _ -> ib) 
        else ib
     )else ib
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
  let rec delete_flagged_rec pc ib =
    match ib with
    | Bop(Oaddl, args, dst, iinfo) -> if iinfo.iinfo_shadow.unfolded = 2
                                      then (Bnop (Some iinfo)) else ib
    | Bseq (ib1, ib2) ->
        Bseq (delete_flagged_rec pc ib1, delete_flagged_rec pc ib2)
    | ib -> ib
  in
  let btl' = ref PTree.empty in
  List.iter
    (fun (pc, ibf) ->
      let ib' = delete_flagged_rec pc ibf.entry in
      let ibf' = mk_ibinfo ib' ibf.binfo in
      btl' := PTree.set pc ibf' !btl')
    (PTree.elements !btl_refold); 
  (!btl', !gm)


(* Detect Omulladd operations with destination in first argument and unfold it in Omull and 
    Oaddl *)
let simplify_trivial_ops btl id2blk =
  let gm = ref PTree.empty in
  let rec simplify_trivial_ops_rec pc ib =
    match ib with
    | Bop (Omulladd, [ a1; a2; a3 ], dst, iinfo) ->
     let at = r2pi () in
     if a1 = dst then (
       Bseq(Bop(Omull, [ a2; a3 ], at, iinfo), Bop(Oaddl, [ a1; at ], dst, iinfo )))
     else ib
    | Bseq (ib1, ib2) ->
        Bseq (simplify_trivial_ops_rec pc ib1, simplify_trivial_ops_rec pc ib2)
    | ib -> ib
  in
  let btl' = ref PTree.empty in
  List.iter
    (fun (pc, ibf) ->
      let ib' = simplify_trivial_ops_rec pc ibf.entry in
      let ibf' = mk_ibinfo ib' ibf.binfo in
      btl' := PTree.set pc ibf' !btl')
    (PTree.elements btl);
  (!btl', !gm)

