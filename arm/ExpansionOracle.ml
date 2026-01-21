(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*           Alexandre Bérard   UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** Rewriting oracle to lift up macro-instructions expansion from
    Asmgen to BTL (RISC-V & ARM only) *)

open BTL
open Op
open! Integers
open RTLcommonaux
open BTLcommonaux
open AST
open Camlcoq
open Maps
open Asmblockgen
open PrintBTL
open DebugPrint

(** Tools *)

let rec iblock_to_list ib =
  match ib with
  | Bseq (ib1, ib2) -> iblock_to_list ib1 @ iblock_to_list ib2
  | _ -> [ ib ]

let rec list_to_iblock lib =
  match lib with
  | i1 :: k -> if List.length lib > 1 then Bseq (i1, list_to_iblock k) else i1
  | [] -> failwith "list_to_iblock: called on empty list"

(** Mini CSE (a dynamic numbering is applied during expansion. 
    The CSE algorithm is inspired by the "static" one used in backend/CSE.v *)

(** Below are the types for rhs and equations *)

type rhs = RHSop of operation * int list | RHSmove
type seq = Seq of int * rhs

(** This is a mini abstraction to have a simpler representation during expansion
    - (Sr r) is inserted if the value was found in register r
    - (Sexp dest rhs args iinfo) represent an instruction
    - (Scond cond args ib1 ib2 iinfo) represents a condition
*)

type expl =
  | Sr of P.t
  | Sexp of P.t * rhs * P.t list * inst_info
  | Scond of condition * P.t list * iblock * iblock * inst_info

(** Record used during the "dynamic" value numbering *)

type numb = {
  mutable nnext : int;  (** Next unusued value number *)
  mutable seqs : seq list;  (** equations *)
  mutable nreg : (P.t, int) Hashtbl.t;  (** mapping registers to values *)
  mutable nval : (int, P.t list) Hashtbl.t;
      (** reverse mapping values to registers containing them *)
}

let print_list_pos l =
  debug "[";
  List.iter (fun i -> debug "%d;" (p2i i)) l;
  debug "]\n"

let empty_numbering () =
  { nnext = 1; seqs = []; nreg = Hashtbl.create 100; nval = Hashtbl.create 100 }

let rec get_nvalues vn = function
  | [] -> []
  | r :: rs ->
      let v =
        match Hashtbl.find_opt !vn.nreg r with
        | Some v ->
            debug "getnval r=%d |-> v=%d\n" (p2i r) v;
            v
        | None ->
            let n = !vn.nnext in
            debug "getnval r=%d |-> v=%d\n" (p2i r) n;
            !vn.nnext <- !vn.nnext + 1;
            Hashtbl.replace !vn.nreg r n;
            Hashtbl.replace !vn.nval n [ r ];
            n
      in
      let vs = get_nvalues vn rs in
      v :: vs

let get_nval_ornil vn v =
  match Hashtbl.find_opt !vn.nval v with None -> [] | Some l -> l

let forget_reg vn rd =
  match Hashtbl.find_opt !vn.nreg rd with
  | Some v ->
      debug "forget_reg: r=%d |-> v=%d\n" (p2i rd) v;
      let old_regs = get_nval_ornil vn v in
      debug "forget_reg: old_regs are:\n";
      print_list_pos old_regs;
      Hashtbl.replace !vn.nval v
        (List.filter (fun n -> not (P.eq n rd)) old_regs)
  | None -> debug "forget_reg: no mapping for r=%d\n" (p2i rd)

let update_reg vn rd v =
  debug "update_reg: update v=%d with r=%d\n" v (p2i rd);
  forget_reg vn rd;
  let old_regs = get_nval_ornil vn v in
  Hashtbl.replace !vn.nval v (rd :: old_regs)

let rec find_valnum_rhs rh = function
  | [] -> None
  | Seq (v, rh') :: tl -> if rh = rh' then Some v else find_valnum_rhs rh tl

let set_unknown vn rd =
  debug "set_unknown: rd=%d\n" (p2i rd);
  forget_reg vn rd;
  Hashtbl.remove !vn.nreg rd

let set_res_unknown vn res = match res with BR r -> set_unknown vn r | _ -> ()

let addrhs vn rd rh =
  match find_valnum_rhs rh !vn.seqs with
  | Some vres ->
      debug "addrhs: Some v=%d\n" vres;
      Hashtbl.replace !vn.nreg rd vres;
      update_reg vn rd vres
  | None ->
      let n = !vn.nnext in
      debug "addrhs: None v=%d\n" n;
      !vn.nnext <- !vn.nnext + 1;
      !vn.seqs <- Seq (n, rh) :: !vn.seqs;
      update_reg vn rd n;
      Hashtbl.replace !vn.nreg rd n

let addsop vn v op rd =
  debug "addsop\n";
  if op = Omove then (
    update_reg vn rd (List.hd v);
    Hashtbl.replace !vn.nreg rd (List.hd v))
  else addrhs vn rd (RHSop (op, v))

let rec kill_mem_operations = function
  | (Seq (v, RHSop (op, vl)) as eq) :: tl ->
      if op_depends_on_memory op then kill_mem_operations tl
      else eq :: kill_mem_operations tl
  | [] -> []
  | eq :: tl -> eq :: kill_mem_operations tl

let reg_valnum vn v =
  debug "reg_valnum: trying to find a mapping for v=%d\n" v;
  match Hashtbl.find !vn.nval v with
  | [] -> None
  | r :: rs ->
      debug "reg_valnum: found a mapping r=%d\n" (p2i r);
      Some r

let rec reg_valnums vn = function
  | [] -> Some []
  | v :: vs -> (
      match (reg_valnum vn v, reg_valnums vn vs) with
      | Some r, Some rs -> Some (r :: rs)
      | _, _ -> None)

let find_rhs vn rh =
  match find_valnum_rhs rh !vn.seqs with
  | None -> None
  | Some vres -> reg_valnum vn vres

(** Functions to perform the dynamic reduction during CSE *)

let extract_arg l =
  if List.length l > 0 then
    match List.hd l with
    | Sr r -> (r, List.tl l)
    | Sexp (rd, _, _, _) -> (rd, l)
    | _ -> failwith "extract_arg: final instruction arg can not be extracted"
  else failwith "extract_arg: trying to extract on an empty list"

let extract_final vn fl fdest =
  if List.length fl > 0 then
    match List.hd fl with
    | Sr r ->
        if not (P.eq r fdest) then (
          let v = get_nvalues vn [ r ] in
          addsop vn v Omove fdest;
          Sexp (fdest, RHSmove, [ r ], def_iinfo ()) :: List.tl fl)
        else List.tl fl
    | _ -> fl
  else failwith "extract_final: trying to extract on an empty list"

let addinst vn op args rd =
  let v = get_nvalues vn args in
  let rh = RHSop (op, v) in
  match find_rhs vn rh with
  | Some r ->
      debug "addinst: rhs found with r=%d\n" (p2i r);
      Sr r
  | None ->
      addsop vn v op rd;
      Sexp (rd, rh, args, def_iinfo ())

(** Expansion functions *)

let iterate_op vn la dest op1 op2 l =
  let n = List.length l - 1 in
  let reg_list = dest :: Seq.(map (fun _ -> r2pi ()) (take n (repeat ())) |> List.of_seq) in
  let rec iter_loop = function
    | [] -> assert false
    | (i, r) :: [] ->
        [ addinst vn (op1 i) la r ]
    | (i, r) :: l' ->
        let il = iter_loop l' in
        let r', l = extract_arg il in
        let i2 = addinst vn (op2 i) [ r' ] r in
        i2 :: l in
  let iter_list = Seq.zip (List.to_seq (List.rev l)) (List.to_seq reg_list) |> List.of_seq in
  iter_loop iter_list

let addimm vn a1 dest n =
  if Int.ltu (Int.repr (Z.of_sint (-256))) n
  then
    [ addinst vn (OEsubimm (Int.neg n)) [ a1 ] dest ]
  else
    let d1 = decompose_int n in
    let d2 = decompose_int (Int.neg n) in
    if (List.length d1) <= (List.length d2)
    then iterate_op vn [ a1 ] dest (fun n -> OEaddimm n) (fun n -> OEaddimm n) d1
    else iterate_op vn [ a1 ] dest (fun n -> OEsubimm n) (fun n -> OEsubimm n) d2

let rsubimm vn a1 dest n =
  iterate_op vn [ a1 ] dest (fun n -> OErsbimm n) (fun n -> OEaddimm n) (decompose_int n)

let andimm vn a1 dest n =
  if is_immed_arith n
  then [ addinst vn (OEandimm n) [ a1 ] dest ]
  else iterate_op vn [ a1 ] dest (fun n -> OEbicimm n) (fun n -> OEbicimm n) (decompose_int (Int.not n))

let orimm vn a1 dest n =
  iterate_op vn [ a1 ] dest (fun n -> OEorrimm n) (fun n -> OEorrimm n) (decompose_int n)

let xorimm vn a1 dest n =
  iterate_op vn [ a1 ] dest (fun n -> OEeorimm n) (fun n -> OEeorimm n) (decompose_int n)

let loadimm vn dest n =
  let d1 = decompose_int n in
  let d2 = decompose_int (Int.not n) in
  let l1 = List.length d1 in
  let l2 = List.length d2 in
  if l1 <= 1 then
    [ addinst vn (OEmovimm n) [] dest ]
  else if l2 <= 1 then
    [ addinst vn (OEmvnimm (Int.not n)) [] dest ]
  else if Archi.thumb2_support then
    [ addinst vn (Ointconst n) [] dest ]
  else if l1 <= l2 then
    iterate_op vn [] dest (fun n -> OEmovimm n) (fun n -> OEorrimm n) d1
  else
    iterate_op vn [] dest (fun n -> OEmvnimm n) (fun n -> OEbicimm n) d2

(** Return olds args if the CSE numbering is empty *)

let get_arguments vn vals args =
  match reg_valnums vn vals with Some args' -> args' | None -> args

let rec gen_btl_list vn exp =
  match exp with
  | Sr r :: _ ->
      failwith "write_tree: there are still some symbolic values in the list"
  | Sexp (rd, RHSop (op, vals), args, iinfo) :: k ->
      let args = get_arguments vn vals args in
      let inst = Bop (op, args, rd, iinfo) in
      inst :: gen_btl_list vn k
  | [ Sexp (rd, RHSmove, args, iinfo) ] -> [ Bop (Omove, args, rd, iinfo) ]
  | [ Scond (cond, args, succ1, succ2, iinfo) ] ->
      let ib = Bcond (cond, args, succ1, succ2, iinfo) in
      [ ib ]
  | [] -> []
  | _ -> failwith "write_tree: invalid list"

let reg pp r = Printf.fprintf pp "x%d" (P.to_int r)

let expanse_list li =
  debug "#### New block for expansion oracle\n";
  let exp = ref [] in
  let was_branch = ref false in
  let was_exp = ref false in
  let vn = ref (empty_numbering ()) in
  let rec expanse_list_rec li =
    match li with
    | [] -> li
    | i :: li' ->
        was_branch := false;
        was_exp := false;
        (if !Clflags.option_fexpanse_others then
         match i with
         (* Others expansions *)
         | Bop (Ointconst n, nil, dest, iinfo) ->
             debug "Bop/Ointconst\n";
             exp := loadimm vn dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | Bop (Oaddimm n, a1 :: nil, dest, iinfo) ->
             debug "Bop/Oaddimm\n";
             exp := addimm vn a1 dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | Bop (Orsubimm n, a1 :: nil, dest, iinfo) ->
             debug "Bop/Orsubimm\n";
             exp := rsubimm vn a1 dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | Bop (Oandimm n, a1 :: nil, dest, iinfo) ->
             debug "Bop/Oandimm\n";
             exp := andimm vn a1 dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | Bop (Oorimm n, a1 :: nil, dest, iinfo) ->
             debug "Bop/Oorimm\n";
             exp := orimm vn a1 dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | Bop (Oxorimm n, a1 :: nil, dest, iinfo) ->
             debug "Bop/Oxorimm\n";
             exp := xorimm vn a1 dest n;
             exp := extract_final vn !exp dest;
             was_exp := true
         | _ -> ());
        if not !was_exp then (
          (match i with
          | Bop (op, args, dest, iinfo) ->
              let v = get_nvalues vn args in
              addsop vn v op dest
          | Bload (_, _, _, _, dst, _) -> set_unknown vn dst
          | Bstore (_, _, _, _, _) ->
              !vn.seqs <- kill_mem_operations !vn.seqs
          | _ -> ());
          i :: expanse_list_rec li')
        else
          let hd = gen_btl_list vn (List.rev !exp) in
          hd @ expanse_list_rec li'
  in
  expanse_list_rec li

let expanse btl fi n ibf =
  let ret = if !Clflags.option_fexpanse_rtlcond || !Clflags.option_fexpanse_others then
    let lib = iblock_to_list ibf.entry in
    let new_lib = expanse_list lib in
    let ibf' = mk_ibinfo (list_to_iblock new_lib) ibf.binfo in
    PTree.set n ibf' btl
  else btl in
  (*debug_flag := true;*)
  debug "before expansion:\n";
  print_btl_code stderr btl;
  debug "after expansion:\n";
  print_btl_code stderr ret;
  (*debug_flag := false;*)
  ret
