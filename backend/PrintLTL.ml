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

(** Pretty-printers for RTL code *)

open Printf
open Camlcoq
open Datatypes
open Maps
open AST
open LTL
open PrintAST
open PrintOp

let mreg pp r =
  match Machregsnames.name_of_register r with
  | Some s -> fprintf pp "%s" s
  | None -> fprintf pp "<unknown machreg>"

let rec mregs pp = function
  | [] -> ()
  | [r] -> mreg pp r
  | r1::rl -> fprintf pp "%a, %a" mreg r1 mregs rl

let slot pp (sl, ofs, ty) =
  match sl with
  | Locations.Local ->
      fprintf pp "local(%ld,%s)" (camlint_of_coqint ofs) (name_of_type ty)
  | Locations.Incoming ->
      fprintf pp "incoming(%ld,%s)" (camlint_of_coqint ofs) (name_of_type ty)
  | Locations.Outgoing ->
      fprintf pp "outgoing(%ld,%s)" (camlint_of_coqint ofs) (name_of_type ty)

let loc pp l =
  match l with
  | Locations.R r -> mreg pp r
  | Locations.S(sl, ofs, ty) -> slot pp (sl, ofs, ty)

let rec locs pp = function
  | [] -> ()
  | [r] -> loc pp r
  | r1::rl -> fprintf pp "%a, %a" loc r1 locs rl

let ros pp = function
  | Coq_inl r -> mreg pp r
  | Coq_inr s -> fprintf pp "\"%s\"" (extern_atom s)

let print_succ pp s dfl =
  let s = P.to_int s in
  if s <> dfl then fprintf pp "goto %d" s

let print_instruction pp succ = function
  | Lop(op, args, res) ->
      fprintf pp "%a = %a" mreg res (print_operation mreg) (op, args)
  | Lload(trap,chunk, addr, args, dst) ->
      fprintf pp "%a = %s[%a]%a"
        mreg dst (name_of_chunk chunk) (print_addressing mreg) (addr, args)
        print_trapping_mode trap
  | Lgetstack(sl, ofs, ty, dst) ->
      fprintf pp "%a = %a" mreg dst slot (sl, ofs, ty)
  | Lsetstack(src, sl, ofs, ty) ->
      fprintf pp "%a = %a" slot (sl, ofs, ty) mreg src
  | Lstore(chunk, addr, args, src) ->
      fprintf pp "%s[%a] = %a"
         (name_of_chunk chunk) (print_addressing mreg) (addr, args) mreg src
  | Lcall(sg, fn) ->
      fprintf pp "call %a" ros fn
  | Ltailcall(sg, fn) ->
      fprintf pp "tailcall %a" ros fn
  | Lbuiltin(ef, args, res) ->
      fprintf pp "%a = %s(%a)"
        (print_builtin_res mreg) res
        (name_of_external ef)
        (print_builtin_args loc) args
  | Lbranch s ->
      print_succ pp s succ
  | Lcond(cond, args, s1, s2, info) ->
      fprintf pp "if (%a) goto %d else goto %d (prediction: %s)"
        (print_condition mreg) (cond, args)
        (P.to_int s1) (P.to_int s2)
        (match info with None -> "none" | Some true -> "branch" | Some false -> "fallthrough")
  | Ljumptable(arg, tbl) ->
      let tbl = Array.of_list tbl in
      fprintf pp "jumptable (%a)" mreg arg;
      for i = 0 to Array.length tbl - 1 do
        fprintf pp "\n\t\tcase %d: goto %d" i (P.to_int tbl.(i))
      done
  | Lreturn ->
      fprintf pp "return"

let rec print_instructions pp succ = function
  | [] -> ()
  | [i] ->  print_instruction pp succ i
  | i :: il ->
      print_instruction pp succ i;
      fprintf pp "; ";
      print_instructions pp succ il

let print_block pp (pc, blk) =
  fprintf pp "%5d:\t" pc;
  print_instructions pp (pc - 1) blk;
  fprintf pp "\n"

let print_function pp id f =
  fprintf pp "%s() [stacksize=%Ld] {\n" (extern_atom id) (Z.to_int64 f.fn_stacksize);
  let instrs =
    List.sort
      (fun (pc1, _) (pc2, _) -> compare pc2 pc1)
      (List.rev_map
        (fun (pc, i) -> (P.to_int pc, i))
        (PTree.elements f.fn_code)) in
  print_succ pp f.fn_entrypoint
    (match instrs with (pc1, _) :: _ -> pc1 | [] -> -1);
  List.iter (print_block pp) instrs;
  fprintf pp "}\n\n"

let print_globdef pp (id, gd) =
  match gd with
  | Gfun(Internal f) -> print_function pp id f
  | _ -> ()

let print_program pp (prog: LTL.program) =
  List.iter (print_globdef pp) prog.prog_defs

let destination : string option ref = ref None

let print_if passno prog =
  match !destination with
  | None -> ()
  | Some f ->
      let oc = open_out (f ^ "." ^ Z.to_string passno) in
      print_program oc prog;
      close_out oc

let spill_analysis pp f =
  let is_getstack = function
    | LTL.Lgetstack(_, _, _, _) -> true
    | _ -> false in
  let rec count_getstack = function
    | [] -> 0
    | i :: il -> (if is_getstack i then 1 else 0) + (count_getstack il) in
  let is_setstack = function
    | LTL.Lsetstack(_, _, _, _) -> true
    | _ -> false in
  let rec count_setstack = function
    | [] -> 0
    | i :: il -> (if is_setstack i then 1 else 0) + (count_setstack il) in
  let instrs =
    List.sort
      (fun (pc1, _) (pc2, _) -> compare pc2 pc1)
      (List.rev_map
        (fun (pc, i) -> (P.to_int pc, i))
        (PTree.elements f.fn_code)) in
  let get_cnt = List.fold_left (fun cnt (_, blk) ->
    cnt + (count_getstack blk)) 0 instrs in
  let set_cnt = List.fold_left (fun cnt (_, blk) ->
    cnt + (count_setstack blk)) 0 instrs in
  fprintf pp "spill trace:\n";
  fprintf pp "- getstack: %d\n" get_cnt;
  fprintf pp "- setstack: %d\n\n" set_cnt
