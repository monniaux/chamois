(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*           Alexandre Bérard   Framatome, VERIMAG             *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

(** This work is highly inspired from Leo's Peephole for Aarch64, adapted to ARM32 *)

open Camlcoq
open Asmblock
open Asm
open Printf
open Int32
open PostpassSchedulingOracle
open InstructionScheduler
open InstructionSchedulerTypes

module IS = Set.Make (Int)

(* If true, the oracle will print a msg for each applied peephole *)
let debug = false

let debug_print fmt =
  if debug then (flush stderr; flush stdout; eprintf fmt)
  else Printf.ifprintf stderr fmt

let get_successors problem =
  let nr_instructions = get_nr_instructions problem in
  let successors = Array.make nr_instructions [] in
  List.iter (fun ctr ->
      successors.(ctr.instr_from) <- ctr.instr_to::successors.(ctr.instr_from))
    problem.latency_constraints;
  successors;;

let get_predecessors problem =
  let nr_instructions = get_nr_instructions problem in
  let predecessors = Array.make (nr_instructions+1) [] in
  List.iter (fun ctr ->
      predecessors.(ctr.instr_to) <- ctr.instr_from::predecessors.(ctr.instr_to))
    problem.latency_constraints;
  predecessors;;

let is_valid_immofs_f z =
  z <= 252 && z >= -256 && z mod 4 = 0

let is_valid_immofs_b z =
  z <= 256 && z >= -252 && z mod 4 = 0

let is_valid_ldi = function
  | Asmblock.Pldr | Asmblock.Pldr_a -> true
  | _ -> false

let is_valid_sti = function
  | Asmblock.Pstr | Asmblock.Pstr_a -> true
  | _ -> false

let ls_double_prev_reg = function
| DR d ->
  (match d with
   | IR i ->
     (match i with
      | IR1 -> Some IR0
      | IR3 -> Some IR2
      | IR5 -> Some IR4
      | IR7 -> Some IR6
      | IR9 -> Some IR8
      | IR11 -> Some IR10
      | IR13 -> Some IR12
      | _ -> None)
   | FR _ -> None)
| _ -> None

let is_valid_ldr ldi1 ldi2 rd1 rd2 ra1 ra2 i1 i2 =
  let z1 = to_int @@ camlint_of_coqint i1
  and z2 = to_int @@ camlint_of_coqint i2 in
  let c = is_valid_ldi ldi1
          && is_valid_ldi ldi2
          && ireg_eq ra1 ra2 in
  match Asm.ls_double_next_reg (DR (IR rd1)), ls_double_prev_reg (DR (IR rd2)), c with
  | Some rd2', _, true when rd2' = rd2 && (z2 = z1 + 4) && is_valid_immofs_f z1 -> true (* forward change *)
  | _, Some rd1', true when rd1' = rd1 && (z2 + 4 = z1) && is_valid_immofs_b z1 -> true (* backward change *)
  | _ -> false

let is_valid_str sti1 sti2 rs1 rs2 ra1 ra2 i1 i2 =
  let z1 = to_int @@ camlint_of_coqint i1
  and z2 = to_int @@ camlint_of_coqint i2 in
  let c = is_valid_sti sti1
          && is_valid_sti sti2
          && ireg_eq ra1 ra2 in
  match Asm.ls_double_next_reg (DR (IR rs1)), ls_double_prev_reg (DR (IR rs2)), c with
  | Some rs2', _, true when rs2' = rs2 && (z2 = z1 + 4) && is_valid_immofs_f z1 -> true (* forward change *)
  | _, Some rs1', true when rs1' = rs1 && (z2 + 4 = z1) && is_valid_immofs_b z1 -> true (* backward change *)
  | _ -> false

let perform_peephole bb =
  let problem = build_problem bb in
  let insta = Array.of_list bb.body in
  (*let nr_instructions = get_nr_instructions problem in*)
  let nr_instructions = Array.length insta in
  let successors = get_successors problem
  and predecessors = get_predecessors problem in
  
  (*
  debug_print "successors:";
  Array.iteri (fun i l ->
    debug_print "\n .(%d):" i;
    List.iter (fun i -> debug_print " %d" i) l) successors;
  debug_print "\n";
  *)

  let ready = snd @@ Array.fold_left (fun (i, s) preds ->
    (i + 1, if preds = [] then IS.add i s else s)) (0, IS.empty) predecessors in

  (*
  debug_print "ready (begin):";
  IS.iter (fun i -> debug_print " %d" i) ready;
  debug_print "\n";
  *)

  (* TODO: find a way to print instructions *)
  (* returns an integer option, index of candidate, and proposed transformation *)
  let rec find_peephole_cand c1 is =
    match IS.choose_opt is with
    | Some i when i < nr_instructions ->
        let c2 = insta.(i) in
        begin match c1, c2 with
        | PLoad (Pcldi (ldi1, rd1, ra1, SOimm i1)), PLoad (Pcldi (ldi2, rd2, ra2, SOimm i2))
          when is_valid_ldr ldi1 ldi2 rd1 rd2 ra1 ra2 i1 i2 ->
            debug_print "found LDRD candidates (1)\n";
            Some (i, PLoad (Pclddi (rd1, rd2, ra1, (chunk_ldi ldi1), (chunk_ldi ldi2), (SOimm i1))))
        | PStore (Pcsti (sti1, rs1, ra1, SOimm i1)), PStore (Pcsti (sti2, rs2, ra2, SOimm i2))
          when is_valid_str sti1 sti2 rs1 rs2 ra1 ra2 i1 i2 ->
            debug_print "found STRD candidates (1)\n";
            Some (i, PStore (Pcstdi (rs1, rs2, ra1, (chunk_sti sti1), (chunk_sti sti2), (SOimm i1))))
        | _ -> find_peephole_cand c1 (IS.remove i is)
        end
    | _ -> None in

  let rec loop ready =
    match IS.choose_opt ready with
    | Some i when i < nr_instructions ->
        (* consume current instruction *)
        let ready = IS.remove i ready in
        let c1 = insta.(i) in

        (*
        debug_print "loop: i=%d\n" i;
        debug_print "ready:";
        IS.iter (fun i -> debug_print " %d" i) ready;
        debug_print "\n";
        *)

        (* populate ready instructions with current's successors *)
        let ready = IS.union ready (IS.of_list successors.(i)) in
      
        let ready = begin match find_peephole_cand c1 ready with
        | Some (j, cp) ->
            (* replace instructions with found candidate *)
            insta.(i) <- cp;
            insta.(j) <- Pnop false;
            (* also populate ready instruction with successors of removed node *)
            let ready' = IS.union ready (IS.of_list successors.(j)) in
            IS.remove j ready'
        | None -> ready
        end in


        loop ready
    | _ -> () in

  loop ready;
  Array.to_list insta

(* peephole will use scheduling structures to know inter-instrcution dependencies *)
let optimize_bb (bb: bblock) =
  if !Clflags.option_fcoalesce_mem then perform_peephole bb
  else bb.body

let peephole_opt bb =
  Timing.time_coq [ 'P'; 'e'; 'e'; 'p'; 'h'; 'o'; 'l'; 'e'; ' '; 'o'; 'r'; 'a'; 'c'; 'l'; 'e'; ] optimize_bb bb
