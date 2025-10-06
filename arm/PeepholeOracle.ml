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

(** Printing utilities *)

(* If true, the oracle will print a msg for each applied peephole *)
let debug = false

let debug_print fmt =
  if debug then (flush stderr; flush stdout; eprintf fmt)
  else Printf.ifprintf stderr fmt

let ireg oc r = output_string oc (TargetPrinter.int_reg_name r)
let freg oc r = output_string oc (TargetPrinter.float_reg_name r)
let dreg oc r = match r with IR r -> ireg oc r | FR r -> freg oc r

let shift_op oc = function
  | SOimm n -> fprintf oc "#%a" PrintAsmaux.coqint n
  | SOreg r -> ireg oc r
  | SOlsl(r, n) -> fprintf oc "%a, lsl #%a" ireg r PrintAsmaux.coqint n
  | SOlsr(r, n) -> fprintf oc "%a, lsr #%a" ireg r PrintAsmaux.coqint n
  | SOasr(r, n) -> fprintf oc "%a, asr #%a" ireg r PrintAsmaux.coqint n
  | SOror(r, n) -> fprintf oc "%a, ror #%a" ireg r PrintAsmaux.coqint n

let dummy_print_arith oc ai =
  match ai with
  | PArithP (_, rd) ->
      fprintf oc "PArithP %a" dreg rd
  | PArithPP (_, rd, rs) ->
      fprintf oc "PArithPP %a %a" dreg rd dreg rs
  | PArithRO (_, rd, o) ->
      fprintf oc "PArithRO %a %a" ireg rd shift_op o
  | PArithAPP (_, rd, rs) ->
      fprintf oc "PArithAPP %a %a" dreg rd dreg rs
  | PArithPPP (_, rd, r1, r2) ->
      fprintf oc "PArithPPP %a %a %a" dreg rd dreg r1 dreg r2
  | PArithRRO (_, rd, rs, o) ->
      fprintf oc "PArithRRO %a %a %a" ireg rd ireg rs shift_op o
  | PArithAFFF (_, rd, r1, r2) ->
      fprintf oc "PArithAFFF %a %a %a" freg rd freg r1 freg r2
  | PArithRRRR (_, rd, r1, r2, r3) ->
      fprintf oc "PArithRRRR %a %a %a %a" ireg rd ireg r1 ireg r2 ireg r3
  | PArithDRRRR (_, rd1, rd2, r1, r2) ->
      fprintf oc "PArithDRRRR %a %a %a %a" ireg rd1 ireg rd2 ireg r1 ireg r2
  | PArithComparisonF (_, r1) ->
      fprintf oc "PArithComparisonF %a" freg r1
  | PArithComparisonFF (_, r1, r2) ->
      fprintf oc "PArithComparisonFF %a %a" freg r1 freg r2
  | PArithComparisonRO (_, r1, o) ->
      fprintf oc "PArithComparisonRO %a %a" ireg r1 shift_op o
  | _ ->
      fprintf oc "PArithUnknown"

let dummy_print_load oc ld =
  match ld with
  | Pcldi (_, rd, ra, o) ->
      fprintf oc "Pcldi %a, [%a, %a]" ireg rd ireg ra shift_op o
  | Pcldf (_, rd, ra, i) ->
      fprintf oc "Pcldf %a, [%a, #%a]" freg rd ireg ra PrintAsmaux.coqint i
  | Pcldipi (_, rd, ra, o) ->
      fprintf oc "Pcldipi %a, [%a], %a" ireg rd ireg ra shift_op o
  | Pclddi (rd1, rd2, ra, _, _, i1, i2) ->
      fprintf oc "Pclddi %a, %a [%a, #%a, #%a]" ireg rd1 ireg rd2 ireg ra PrintAsmaux.coqint i1 PrintAsmaux.coqint i2

let dummy_print_basic oc inst =
  match inst with
  | PArith ai ->
      dummy_print_arith oc ai
  | PLoad ld ->
      dummy_print_load oc ld
  | PStore _ ->
      fprintf oc "PStore"
  | PMemcpy (cp, ras, rad, ns, nd) ->
      let ns' = match ns with Some ns -> Z.to_int ns | None -> 0 in
      let nd' = match nd with Some nd -> Z.to_int nd | None -> 0 in
      fprintf oc "PMemcpy %a %a %d %d" ireg ras ireg rad ns' nd'
  | Pnop _ ->
      fprintf oc "Pnop"
  | _ ->
      fprintf oc "Punknown"

let dummy_print_insta insta =
  Array.iteri (fun i inst -> debug_print ".(%d): %a\n" i dummy_print_basic inst) insta

(** Peephole algorithm *)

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

let sld_is_valid_immofs_f_thumb z =
  z < 1016 && z >= -1020 && z mod 4 = 0

let sld_is_valid_immofs_b_thumb z =
  z < 1020 && z >= -1016 && z mod 4 = 0

let sld_is_valid_immofs_f z =
  z < 252 && z >= 0

let sld_is_valid_immofs_b z =
  z < 256 && z >= 4

let ld_is_valid_ldi = function
  | Asmblock.Pldr | Asmblock.Pldr_a -> true
  | _ -> false

let sd_is_valid_sti = function
  | Asmblock.Pstr | Asmblock.Pstr_a -> true
  | _ -> false

let sld_is_valid_regs rd1 rd2 ra = rd1 <> rd2 && rd1 <> ra && rd2 <> ra

let ls_double_next_reg = function
  | DR d ->
    (match d with
     | IR i ->
       (match i with
        | IR0 -> Some IR1
        | IR2 -> Some IR3
        | IR4 -> Some IR5
        | IR6 -> Some IR7
        | IR8 -> Some IR9
        | IR10 -> Some IR11
        | IR12 -> Some IR13
        | _ -> None)
     | FR _ -> None)
  | _ -> None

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

let valid_ldrd ldi1 ldi2 rd1 rd2 ra1 ra2 i1 i2 =
  let z1 = to_int @@ camlint_of_coqint i1
  and z2 = to_int @@ camlint_of_coqint i2 in
  let c = ld_is_valid_ldi ldi1
          && ld_is_valid_ldi ldi2
          && ireg_eq ra1 ra2
          && sld_is_valid_regs rd1 rd2 ra1 in
  if !Clflags.option_mthumb
  then if c && (z2 = z1 + 4) && sld_is_valid_immofs_f_thumb z1      (* forward change *)
       then Some (PLoad (Pclddi (rd1, rd2, ra1, (chunk_ldi ldi1), (chunk_ldi ldi2), i1, i2)))
       else if c && (z2 + 4 = z1) && sld_is_valid_immofs_b_thumb z1 (* backward change *)
       then Some (PLoad (Pclddi (rd2, rd1, ra1, (chunk_ldi ldi2), (chunk_ldi ldi1), i2, i1)))
       else None
  else
  match c, ls_double_next_reg (DR (IR rd1)), ls_double_prev_reg (DR (IR rd1)) with
  | true, Some rd2', _ when rd2' = rd2 && (z2 = z1 + 4) && sld_is_valid_immofs_f z1 -> (* forward change *)
      Some (PLoad (Pclddi (rd1, rd2, ra1, (chunk_ldi ldi1), (chunk_ldi ldi2), i1, i2)))
  | true, _, Some rd2' when rd2' = rd2 && (z2 + 4 = z1) && sld_is_valid_immofs_b z1 -> (* backward change *)
      Some (PLoad (Pclddi (rd1, rd2, ra1, (chunk_ldi ldi1), (chunk_ldi ldi2), i1, i2)))
  | _ -> None

let valid_strd sti1 sti2 rs1 rs2 ra1 ra2 i1 i2 =
  let z1 = to_int @@ camlint_of_coqint i1
  and z2 = to_int @@ camlint_of_coqint i2 in
  let c = sd_is_valid_sti sti1
          && sd_is_valid_sti sti2
          && ireg_eq ra1 ra2
          && sld_is_valid_regs rs1 rs2 ra1 in
  if !Clflags.option_mthumb
  then if c && (z2 = z1 + 4) && sld_is_valid_immofs_f_thumb z1      (* forward change *)
       then Some (PStore (Pcstdi (rs1, rs2, ra1, (chunk_sti sti1), (chunk_sti sti2), i1, i2)))
       (*
       else if c && (z2 + 4 = z1) && sld_is_valid_immofs_b_thumb z1 (* backward change *)
       then Some (PStore (Pcstdi (rs2, rs1, ra1, (chunk_sti sti2), (chunk_sti sti1), i2, i1)))
       *) (* FIXME: we can't permute stores *)
       else None
  else
  match c, ls_double_next_reg (DR (IR rs1)), ls_double_prev_reg (DR (IR rs1)) with
  | true, Some rs2', _ when rs2' = rs2 && (z2 = z1 + 4) && sld_is_valid_immofs_f z1 -> (* forward change *)
      Some (PStore (Pcstdi (rs1, rs2, ra1, (chunk_sti sti1), (chunk_sti sti2), i1, i2)))
  | true, _, Some rs2' when rs2' = rs2 && (z2 + 4 = z1) && sld_is_valid_immofs_b z1 -> (* backward change *)
      Some (PStore (Pcstdi (rs1, rs2, ra1, (chunk_sti sti1), (chunk_sti sti2), i1, i2)))
  | _ -> None

let pi_transl_ldi = function
  | Asmblock.Pldr -> Asmblock.Pldr_pi
  | Asmblock.Pldr_a -> Asmblock.Pldr_api
  | Asmblock.Pldrb -> Asmblock.Pldrb_pi
  | Asmblock.Pldrh -> Asmblock.Pldrh_pi
  | Asmblock.Pldrsb -> Asmblock.Pldrsb_pi
  | Asmblock.Pldrsh -> Asmblock.Pldrsh_pi

let pi_transl_sti = function
  | Asmblock.Pstr -> Asmblock.Pstr_pi
  | Asmblock.Pstr_a -> Asmblock.Pstr_api
  | Asmblock.Pstrb -> Asmblock.Pstrb_pi
  | Asmblock.Pstrh -> Asmblock.Pstrh_pi

(* Thumb mode does not support post-indexing with register addressing *)
let pi_valid_addressing so =
  (not !Clflags.option_mthumb) || (match so with SOimm _ -> true | _ -> false)

let lpi_valid_shiftop so rd1 =
  match so with
  | SOreg r | SOlsl (r, _) | SOlsr (r, _) | SOasr (r, _) | SOror (r, _) -> r <> rd1
  | _ -> true

let valid_ldr_pi ldi rd1 rd2 ra1 ra2 i so =
  (* no need to check for offset as it's the same *)
  let chk = pi_transl_ldi ldi in
  let c = ireg_eq ra1 ra2 && ireg_eq ra2 rd2
          && not (ireg_eq ra1 rd1)
          && pi_valid_addressing so
          && lpi_valid_shiftop so rd1
          && i = Z.zero in
  if c then Some (PLoad (Pcldipi (chk, rd1, ra1, so)))
  else None

let valid_str_pi sti rs1 rd2 ra1 ra2 i so =
  (* no need to check for offset as it's the same *)
  let chk = pi_transl_sti sti in
  let c = ireg_eq ra1 ra2 && ireg_eq ra2 rd2
          && not (ireg_eq ra1 rs1)
          && pi_valid_addressing so
          && i = Z.zero in
  if c then Some (PStore (Pcstipi (chk, rs1, ra1, so)))
  else None

let pi_is_valid_memcpy = function
  | Asmblock.Pmemcpy8 _  | Asmblock.Pmemcpy16 _
  | Asmblock.Pmemcpy32 _ | Asmblock.Pmemcpy64 _ -> true
  | Asmblock.Pmemcpyf64 _ -> false

let memcpy_tr_list = function
  | Asmblock.Pmemcpy8 tr
  | Asmblock.Pmemcpy16 tr
  | Asmblock.Pmemcpy32 tr -> [IR tr]
  | Asmblock.Pmemcpyf64 tr -> [FR tr]
  | Asmblock.Pmemcpy64 (tr1, tr2) -> [IR tr1; IR tr2]

let valid_memcpy_pi cp ras rad ns nd rd raa i =
  let trl = memcpy_tr_list cp in
  match ns, nd with
  | ns, None ->
    (* placing post incr. on store (dest.) *)
    let c = pi_is_valid_memcpy cp
            && ireg_eq rad raa && ireg_eq rd raa
            && not (List.mem (IR rad) trl)
            && not (ireg_eq ras rad) in
    if c then Some (Asmblock.PMemcpy (cp, ras, rad, ns, Some i))
    else None
  | None, nd ->
    (* placing post incr. on load (src.) *)
    let c = pi_is_valid_memcpy cp
            && ireg_eq ras raa && ireg_eq rd raa
            && not (List.mem (IR ras) trl)
            && not (ireg_eq ras rad) in
    if c then Some (Asmblock.PMemcpy (cp, ras, rad, Some i, nd))
    else None
  | _, _ -> None

let rec perform_peephole (bb: bblock) =
  let problem = build_problem bb in
  let insta = Array.of_list bb.body in
  let nr_instructions = Array.length insta in
  let successors = get_successors problem
  and predecessors = get_predecessors problem in
  
  let ready = snd @@ Array.fold_left (fun (i, s) preds ->
    (i + 1, if preds = [] then IS.add i s else s)) (0, IS.empty) predecessors in

  (* returns an integer option, index of candidate, and proposed transformation *)
  let rec find_peephole_cand (c1, i) is =
    match IS.choose_opt is with
    | Some j when j < nr_instructions ->
        let c2 = insta.(j) in
        begin match c1, c2 with
        | PLoad (Pcldi (ldi1, rd1, ra1, SOimm i1)), PLoad (Pcldi (ldi2, rd2, ra2, SOimm i2)) ->
            (match valid_ldrd ldi1 ldi2 rd1 rd2 ra1 ra2 i1 i2 with
             | Some inst ->
                 debug_print "found LDRD candidate | fusing (%d, %d)\n" i j;
                 Some (j, inst)
             | None -> find_peephole_cand (c1, i) (IS.remove j is))
        | PLoad (Pcldi (ldi, rd1, ra1, SOimm i1)), PArith (PArithRRO (Padd, rd2, ra2, so)) ->
            (match valid_ldr_pi ldi rd1 rd2 ra1 ra2 i1 so with
             | Some inst ->
                 debug_print "found post incr. LDR candidate | fusing (%d, %d)\n" i j;
                 Some (j, inst)
             | None -> find_peephole_cand (c1, i) (IS.remove j is))
        | PStore (Pcsti (sti1, rs1, ra1, SOimm i1)), PStore (Pcsti (sti2, rs2, ra2, SOimm i2)) ->
            (match valid_strd sti1 sti2 rs1 rs2 ra1 ra2 i1 i2 with
             | Some inst ->
                 debug_print "found STRD candidate | fusing (%d, %d)\n" i j;
                 Some (j, inst)
             | None -> find_peephole_cand (c1, i) (IS.remove j is))
        | PStore (Pcsti (sti, rs1, ra1, SOimm i1)), PArith (PArithRRO (Padd, rd2, ra2, so)) ->
            (match valid_str_pi sti rs1 rd2 ra1 ra2 i1 so with
             | Some inst ->
                 debug_print "found post incr. STR candidate | fusing (%d, %d)\n" i j;
                 Some (j, inst)
             | None -> find_peephole_cand (c1, i) (IS.remove j is))
        | PMemcpy (cp, ras, rad, ns, nd), PArith (PArithRRO (Padd, rd, raa, SOimm i')) ->
            (match valid_memcpy_pi cp ras rad ns nd rd raa i' with
             | Some inst ->
                 debug_print "found post incr. MEMCPY candidate | fusing (%d, %d)\n" i j;
                 Some (j, inst)
             | None -> find_peephole_cand (c1, i) (IS.remove j is))
        | _ -> find_peephole_cand (c1, i) (IS.remove j is)
        end
    | _ -> None in

  let recompute_ready i ready =
    (* get rid of instruction in predecessors *)
    Array.iteri (fun li l ->
      predecessors.(li) <- List.filter ((<>) i) l) predecessors;

    (* successor instructions with no predecessors go to ready list *)
    let no_pred = IS.of_list
      (List.map fst
       (List.filter (fun (i, l) -> l = [])
        (Array.(to_list (mapi (fun i l -> (i, l)) predecessors))))) in
    let new_ready = IS.(inter no_pred (of_list (successors.(i)))) in
    IS.(union (remove i ready) new_ready) in

  debug_print "ready list (init):";
  IS.iter (fun i -> debug_print " %d" i) ready;
  debug_print "\n";

  let rec loop ready =
    match IS.choose_opt ready with
    | Some i when i < nr_instructions ->
        debug_print "scheduling %d...\n" i;
        (* consume current instruction *)
        let ready = recompute_ready i ready in
        let c1 = insta.(i) in
        debug_print "ready list:";
        IS.iter (fun i -> debug_print " %d" i) ready;
        debug_print "\n";
        let ready =
          begin match find_peephole_cand (c1, i) ready with
          | Some (j, cp) ->
              (* replace instructions with transformed candidate *)
              insta.(i) <- cp;
              insta.(j) <- Pnop false; (* this is removed later *)
              (* j is scheduled: recompute ready instructions *)
              recompute_ready j ready
          | None -> ready
          end in
        loop ready
    | _ -> () in

  debug_print "successors:";
  Array.iteri (fun i l ->
    debug_print "\n .(%d):" i;
    List.iter (fun i -> debug_print " %d" i) l) successors;
  debug_print "\n";
  debug_print "insta:\n";
  dummy_print_insta insta;
  debug_print "\n";

  debug_print "ready:";
  IS.iter (fun n -> debug_print " %d" n) ready;
  debug_print "\n";

  loop ready;

  let bb' = Array.to_list insta in
  if bb.body = bb' then bb'
  else
    (debug_print "peephole updated, restarting...\n";
     perform_peephole { header = bb.header; body = bb'; exit = bb.exit })

(* peephole will use scheduling structures for data dependency purposes *)
let optimize_bb (bb: bblock) =
  if !Clflags.option_fcoalesce_mem then perform_peephole bb
  else bb.body

let peephole_opt bb =
  Timing.time_coq [ 'P'; 'e'; 'e'; 'p'; 'h'; 'o'; 'l'; 'e'; ' '; 'o'; 'r'; 'a'; 'c'; 'l'; 'e'; ] optimize_bb bb
