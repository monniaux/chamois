(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

open Asmblock
open OpWeightsAsm
open InstructionScheduler
open InstructionSchedulerTypes

let debug = false

let stats = false

(**
 * Extracting infos from Asm instructions
 *)

type location = Reg of Asm.preg | Mem

type ab_inst_rec = {
  inst : instruction;
  write_locs : location list;
  read_locs : location list;
  is_control : bool;
}

(** Asm constructor to real instructions *)

exception OpaqueInstruction

let reg_of_pc = Reg Asm.PC

let reg_of_dreg r = Reg (Asm.DR r)

let reg_of_ireg r = Reg (Asm.DR (Asm.IR r))

let reg_of_freg r = Reg (Asm.DR (Asm.FR r))

let reg_of_cr r = Reg (Asm.CR r)

let reg_of_shift_op = function
  | Asm.SOreg r | Asm.SOlsl (r, _) | Asm.SOlsr (r, _)
  | Asm.SOasr (r, _) | Asm.SOror (r, _) -> Some (reg_of_ireg r)
  | _ -> None

let flags_wlocs = [ reg_of_cr Asm.CN; reg_of_cr Asm.CZ; reg_of_cr Asm.CC; reg_of_cr Asm.CV ]

let get_shift_op_rlocs = function
  | Some r -> [ r ]
  | _ -> []

let get_testcond_rlocs c =
  match c with
  | Asm.TCeq -> [ reg_of_cr Asm.CZ ]
  | Asm.TCne -> [ reg_of_cr Asm.CZ ]
  | Asm.TChs -> [ reg_of_cr Asm.CC ]
  | Asm.TClo -> [ reg_of_cr Asm.CC ]
  | Asm.TCmi -> [ reg_of_cr Asm.CN ]
  | Asm.TCpl -> [ reg_of_cr Asm.CN ]
  | Asm.TChi -> [ reg_of_cr Asm.CZ; reg_of_cr Asm.CC ]
  | Asm.TCls -> [ reg_of_cr Asm.CZ; reg_of_cr Asm.CC ]
  | Asm.TCge -> [ reg_of_cr Asm.CN; reg_of_cr Asm.CV ]
  | Asm.TClt -> [ reg_of_cr Asm.CN; reg_of_cr Asm.CV ]
  | Asm.TCgt -> [ reg_of_cr Asm.CN; reg_of_cr Asm.CZ; reg_of_cr Asm.CV ]
  | Asm.TCle -> [ reg_of_cr Asm.CN; reg_of_cr Asm.CZ; reg_of_cr Asm.CV ]

let arith_p_rec i rd = { 
  inst = i; write_locs = [ rd ]; read_locs = []; is_control = false; 
}

let arith_pp_rec i i' rd r1 = {
  inst = i; write_locs = [ rd ]; read_locs = [ r1 ]; is_control = false
}

let arith_ro_rec i rd ro = {
  inst = i; write_locs = rd :: flags_wlocs; read_locs = (get_shift_op_rlocs ro); is_control = false
}

let arith_app_rec i i' rd r1 = {
  inst = i; write_locs = [ rd ]; read_locs = [ rd; r1 ]; is_control = false
}

let get_arith_ppp_wlocs = function
  | Pasr | Plsl | Plsr -> flags_wlocs
  | _ -> []

let get_arith_ppp_rlocs i' rd =
  match i' with
  | Pbfi _ -> [ rd ]
  | _ -> []

let arith_ppp_rec i i' rd r1 r2 = {
  inst = i; write_locs = rd :: (get_arith_ppp_wlocs i'); read_locs = [ r1; r2 ]; is_control = false
}

let arith_rro_rec i rd r1 ro = {
  inst = i; write_locs = rd :: flags_wlocs; read_locs = r1 :: (get_shift_op_rlocs ro); is_control = false
}

let arith_afff_rec i rd r1 r2 = {
  inst = i; write_locs = [ rd ]; read_locs = [ rd; r1; r2 ]; is_control = false
}

let arith_rrrr_rec i rd r1 r2 r3 = {
  inst = i; write_locs = [ rd ]; read_locs = [ r1; r2; r3 ]; is_control = false
}

let arith_drrrr_rec i rd1 rd2 r1 r2 = {
  inst = i; write_locs = [ rd1; rd2 ]; read_locs = [ r1; r2 ]; is_control = false
}

let arith_comparison_f_rec i r1 = {
  inst = i; write_locs = flags_wlocs; read_locs = [ r1 ]; is_control = false
}

let arith_comparison_ff_rec i r1 r2 = {
  inst = i; write_locs = flags_wlocs; read_locs = [ r1; r2 ]; is_control = false
}

(* FIXME: Mem here is due to the usage of mem in Asm.compare_int *)
let arith_comparison_ro_rec i r1 ro = {
  inst = i; write_locs = flags_wlocs; read_locs = [ Mem; r1 ] @ (get_shift_op_rlocs ro); is_control = false
}

let pflid_rec i rd = {
  inst = i; write_locs = [ reg_of_ireg Asm.IR14; rd ]; read_locs = [ reg_of_ireg Asm.IR14 ]; is_control = false
}

let pfto_rec i rd rs = {
  inst = i; write_locs = [ reg_of_freg Asm.FR6; rd ]; read_locs = [ reg_of_freg Asm.FR6; rs ]; is_control = false
}

let pmovite_rec i c rd r1 r2 = {
  inst = i; write_locs = [ rd ];
  read_locs = (get_shift_op_rlocs r1) @ (get_shift_op_rlocs r2) @ (get_testcond_rlocs c);
  is_control = false
}

let pfmovite_rec i c rd r1 r2 = {
  inst = i; write_locs = [ rd ]; read_locs = [ r1; r2 ] @ (get_testcond_rlocs c); is_control = false
}

let arith_rec i =
  match i with
  | PArithP (_, rd) ->
      arith_p_rec (PBasic (PArith i)) (reg_of_dreg rd)
  | PArithPP (i', rd, r1) ->
      arith_pp_rec (PBasic (PArith i)) i' (reg_of_dreg rd) (reg_of_dreg r1)
  | PArithRO (_, rd, ro) ->
      arith_ro_rec (PBasic (PArith i)) (reg_of_ireg rd) (reg_of_shift_op ro)
  | PArithAPP (i', rd, r1) ->
      arith_app_rec (PBasic (PArith i)) i' (reg_of_dreg rd) (reg_of_dreg r1)
  | PArithPPP (i', rd, r1, r2) ->
      arith_ppp_rec (PBasic (PArith i)) i' (reg_of_dreg rd) (reg_of_dreg r1) (reg_of_dreg r2)
  | PArithRRO (_, rd, r1, ro) ->
      arith_rro_rec (PBasic (PArith i)) (reg_of_ireg rd) (reg_of_ireg r1) (reg_of_shift_op ro)
  | PArithAFFF (_, rd, r1, r2) ->
      arith_afff_rec (PBasic (PArith i)) (reg_of_freg rd) (reg_of_freg r1) (reg_of_freg r2)
  | PArithRRRR (_, rd, r1, r2, r3) ->
      arith_rrrr_rec (PBasic (PArith i)) (reg_of_ireg rd) (reg_of_ireg r1) (reg_of_ireg r2) (reg_of_ireg r3)
  | PArithDRRRR (_, rd1, rd2, r1, r2) ->
      arith_drrrr_rec (PBasic (PArith i)) (reg_of_ireg rd1) (reg_of_ireg rd2) (reg_of_ireg r1) (reg_of_ireg r2)
  | PArithComparisonF (_, r1) ->
      arith_comparison_f_rec (PBasic (PArith i)) (reg_of_freg r1)
  | PArithComparisonFF (_, r1, r2) ->
      arith_comparison_ff_rec (PBasic (PArith i)) (reg_of_freg r1) (reg_of_freg r2)
  | PArithComparisonRO (_, r1, ro) ->
      arith_comparison_ro_rec (PBasic (PArith i)) (reg_of_ireg r1) (reg_of_shift_op ro)
  | Pflid (rd, _) ->
      pflid_rec (PBasic (PArith i)) (reg_of_freg rd)
  | Pftosizd (rd, rs) | Pftouizd (rd, rs)
  | Pftosizs (rd, rs) | Pftouizs (rd, rs) ->
      pfto_rec (PBasic (PArith i)) (reg_of_ireg rd) (reg_of_freg rs)
  | Pmovite (c, rd, ifso, ifnot) ->
      pmovite_rec (PBasic (PArith i)) c (reg_of_ireg rd) (reg_of_shift_op ifso) (reg_of_shift_op ifnot)
  | Pfmovite (c, rd, ifso, ifnot) ->
      pfmovite_rec (PBasic (PArith i)) c (reg_of_freg rd) (reg_of_freg ifso) (reg_of_freg ifnot)

let load_ldi_rec ld rd ra ro = {
  inst = ld; write_locs = [ rd ]; read_locs = [ Mem; ra ] @ (get_shift_op_rlocs ro); is_control = false
}

let load_ldipi_rec ld rd ra ro = {
  inst = ld; write_locs = [ rd; ra ] @ flags_wlocs; read_locs = [ Mem; ra ] @ (get_shift_op_rlocs ro); is_control = false
}

let load_ldf_rec ld rd ra = {
  inst = ld; write_locs = [ rd ]; read_locs = [ Mem; ra ]; is_control = false
}

let load_lddi_rec ld rd1 rd2 ra = {
  inst = ld; write_locs = [ rd1; rd2 ]; read_locs = [ Mem; ra ]; is_control = false
}

let load_rec i =
  match i with
  | Pcldi (_, rd, ra, ro) ->
      load_ldi_rec (PBasic (PLoad i)) (reg_of_ireg rd) (reg_of_ireg ra) (reg_of_shift_op ro)
  | Pcldipi (_, rd, ra, ro) ->
      load_ldipi_rec (PBasic (PLoad i)) (reg_of_ireg rd) (reg_of_ireg ra) (reg_of_shift_op ro)
  | Pcldf (_, rd, ra, _) ->
      load_ldf_rec (PBasic (PLoad i)) (reg_of_freg rd) (reg_of_ireg ra)
  | Pclddi (rd1, rd2, ra, _, _, _, _) ->
      load_lddi_rec (PBasic (PLoad i)) (reg_of_ireg rd1) (reg_of_ireg rd2) (reg_of_ireg ra)

let store_sti_rec st rs ra ro = {
  inst = st; write_locs = [ Mem ]; read_locs = [ Mem; rs; ra ] @ (get_shift_op_rlocs ro); is_control = false
}

let store_stipi_rec st rs ra ro = {
  inst = st; write_locs = [ Mem; ra ] @ flags_wlocs; read_locs = [ Mem; rs; ra ] @ (get_shift_op_rlocs ro); is_control = false
}

let store_stf_rec st rs ra = {
  inst = st; write_locs = [ Mem ]; read_locs = [ Mem; rs; ra ]; is_control = false
}

let store_stdi_rec st rs1 rs2 ra = {
  inst = st; write_locs = [ Mem ]; read_locs = [ Mem; rs1; rs2; ra ]; is_control = false
}

let store_rec i =
  match i with
  | Pcsti (_, rs, ra, ro) ->
      store_sti_rec (PBasic (PStore i)) (reg_of_ireg rs) (reg_of_ireg ra) (reg_of_shift_op ro)
  | Pcstipi (_, rs, ra, ro) ->
      store_stipi_rec (PBasic (PStore i)) (reg_of_ireg rs) (reg_of_ireg ra) (reg_of_shift_op ro)
  | Pcstf (_, rs, ra, _) ->
      store_stf_rec (PBasic (PStore i)) (reg_of_freg rs) (reg_of_ireg ra)
  | Pcstdi (rs1, rs2, ra, _, _, _, _) ->
      store_stdi_rec (PBasic (PStore i)) (reg_of_ireg rs1) (reg_of_ireg rs2) (reg_of_ireg ra)

let mcpy_rs_ret_addr = function
  | Asm.PostIncr n | Asm.PreIncr n -> Some n
  | _ -> None

let memcpy_tri_rec cp ras rad tr mas mad =
  let si = match mcpy_rs_ret_addr mas with | Some _ -> true | _ -> false
  and di = match mcpy_rs_ret_addr mad with | Some _ -> true | _ -> false in
  let flags_wlocs' = if si || di then flags_wlocs else [] in
  { inst = cp; write_locs = Mem :: tr :: flags_wlocs'; read_locs = [ Mem; ras; rad; tr ]; is_control = false }

let memcpy_2tri_rec cp ras rad tr1 tr2 mas mad =
  let si = match mcpy_rs_ret_addr mas with | Some _ -> true | _ -> false
  and di = match mcpy_rs_ret_addr mad with | Some _ -> true | _ -> false in
  let flags_wlocs' = if si || di then flags_wlocs else [] in
  { inst = cp; write_locs = Mem :: tr1 :: tr2 :: flags_wlocs'; read_locs = [ Mem; ras; rad; tr1; tr2 ]; is_control = false }

let memcpy_trf_rec cp ras rad tr =
  { inst = cp; write_locs = [ Mem; tr ]; read_locs = [ Mem; ras; rad; tr ]; is_control = false }

let memcpy_rec i ras rad mas mad =
  match i with
  | Pmemcpy8 tr | Pmemcpy16 tr | Pmemcpy32 tr ->
      memcpy_tri_rec (PBasic (PMemcpy (i, ras, rad, mas, mad))) (reg_of_ireg ras) (reg_of_ireg rad) (reg_of_ireg tr) mas mad
  | Pmemcpy64 (tr1, tr2) ->
      memcpy_2tri_rec (PBasic (PMemcpy (i, ras, rad, mas, mad))) (reg_of_ireg ras) (reg_of_ireg rad) (reg_of_ireg tr1) (reg_of_ireg tr2) mas mad

let allocframe_rec i = {
  inst = i; write_locs = [ Mem; reg_of_ireg Asm.IR12; reg_of_ireg Asm.IR13 ];
  read_locs = [ Mem; reg_of_ireg Asm.IR13 ]; is_control = false
}

let freeframe_rec i = {
  inst = i; write_locs = [ Mem; reg_of_ireg Asm.IR13 ];
  read_locs = [ Mem; reg_of_ireg Asm.IR13 ]; is_control = false
}

let loadsymbol_rec i rd = {
  inst = i; write_locs = [ rd ]; read_locs = [ Mem ]; is_control = false
}

let pdiv_reglist = if Archi.hardware_idiv () then [] else [
  reg_of_ireg Asm.IR0;  reg_of_ireg Asm.IR1; reg_of_ireg Asm.IR2; reg_of_ireg Asm.IR3;
  reg_of_ireg Asm.IR12; reg_of_freg Asm.FR0; reg_of_freg Asm.FR1; reg_of_freg Asm.FR2;
  reg_of_freg Asm.FR3;  reg_of_freg Asm.FR4; reg_of_freg Asm.FR5; reg_of_freg Asm.FR6;
  reg_of_freg Asm.FR7
]

let pdiv_rec i rd r1 r2 = {
  inst = i; write_locs = rd :: pdiv_reglist; read_locs = [ r1; r2 ] @ pdiv_reglist; is_control = false
}

let nop_rec i = {
  inst = i; write_locs = []; read_locs = []; is_control = false
}

let cfi_rel_offset_rec i = {
  inst = i; write_locs = []; read_locs = [ Mem ]; is_control = false
}

let basic_rec i =
  match i with
  | PArith i' -> arith_rec i'
  | PLoad ld -> load_rec ld
  | PStore st -> store_rec st
  | PMemcpy (cp, ras, rad, mas, mad) -> memcpy_rec cp ras rad mas mad
  | Pmemcpyf64 (ras, rad, tr, i1, i2) -> memcpy_trf_rec (PBasic i) (reg_of_ireg ras) (reg_of_ireg rad) (reg_of_freg tr)
  | Pallocframe _ -> allocframe_rec (PBasic i)
  | Pfreeframe _ -> freeframe_rec (PBasic i)
  | Ploadsymbol (rd, _, _) -> loadsymbol_rec (PBasic i) (reg_of_ireg rd)
  | Psdiv (rd, r1, r2)
  | Pudiv (rd, r1, r2) -> pdiv_rec (PBasic i) (reg_of_ireg rd) (reg_of_ireg r1) (reg_of_ireg r2)
  | Pnop _ -> nop_rec (PBasic i)
  | Pcfi_rel_offset _ -> cfi_rel_offset_rec (PBasic i)

let builtin_rec i = {
  inst = i; write_locs = [ Mem ]; read_locs = [ Mem ]; is_control = true
}

let pb_rec i = {
  inst = i; write_locs = [ reg_of_pc ]; read_locs = [ reg_of_pc ]; is_control = true
}

let pbc_rec i c = {
  inst = i; write_locs = [ reg_of_pc ]; read_locs = [ reg_of_pc ]; is_control = true
}

let pbsymb_rec i = {
  inst = i; write_locs = [ reg_of_pc ]; read_locs = []; is_control = true
}

let pblsymb_rec i = {
  inst = i; write_locs = [ reg_of_pc; reg_of_ireg Asm.IR14 ]; read_locs = [ reg_of_pc ]; is_control = true
}

let pbreg_rec i r = {
  inst = i; write_locs = [ reg_of_pc ]; read_locs = [ r ]; is_control = true
}

let pblreg_rec i r = {
  inst = i; write_locs = [ reg_of_pc; reg_of_ireg Asm.IR14 ]; read_locs = [ r; reg_of_pc ]; is_control = true
}

let pbtbl_rec i r = {
  inst = i; write_locs = [ reg_of_pc; reg_of_ireg Asm.IR14 ]; read_locs = [ r; reg_of_pc ]; is_control = true
}

let ctl_flow_rec i =
  match i with
  | Pb _ -> pb_rec (PControl (PCtlFlow i))
  | Pbc (c, _) -> pbc_rec (PControl (PCtlFlow i)) c
  | Pbsymb _ -> pbsymb_rec (PControl (PCtlFlow i))
  | Pblsymb _ -> pblsymb_rec (PControl (PCtlFlow i))
  | Pbreg (r, _) -> pbreg_rec (PControl (PCtlFlow i)) (reg_of_ireg r)
  | Pblreg (r, _) -> pblreg_rec (PControl (PCtlFlow i)) (reg_of_ireg r)
  | Pbtbl (r, _) -> pbtbl_rec (PControl (PCtlFlow i)) (reg_of_ireg r)

let control_rec i =
  match i with
  | Pbuiltin _ -> builtin_rec (PControl i)
  | PCtlFlow i' -> ctl_flow_rec i'

let rec basic_recs body =
  match body with [] -> [] | bi :: body -> basic_rec bi :: basic_recs body

let exit_rec exit = match exit with None -> [] | Some ex -> [ control_rec ex ]

let instruction_recs bb = basic_recs bb.body @ exit_rec bb.exit

(**
 * Providing informations relative to the real instructions
 *)

type inst_info = {
  write_locs : location list;
  read_locs : location list;
  is_control : bool;
  (* resources consumed by the instruction *)
  usage : int array;
  latency : int;
}

(** Abstraction providing all the necessary informations for solving the scheduling problem *)

let rec_to_info (r : ab_inst_rec) : inst_info =
  let opweights = OpWeightsAsm.get_opweights () in
  let usage = opweights.resources_of_op r.inst 0
  and latency = opweights.latency_of_op r.inst 0 in
  {
    write_locs = r.write_locs;
    read_locs = r.read_locs;
    usage;
    latency;
    is_control = r.is_control;
  }

let instruction_infos bb = List.map rec_to_info (instruction_recs bb)

let instruction_usages bb =
  let usages = List.map (fun info -> info.usage) (instruction_infos bb) in
  Array.of_list usages

(**
 * Latency constraints building
 *)

module LocHash = Hashtbl

(* Hash table : location => list of instruction ids *)

let rec intlist n =
  if n < 0 then failwith "intlist: n < 0"
  else if n = 0 then []
  else (n - 1) :: intlist (n - 1)

let find_in_hash hashloc loc =
  match LocHash.find_opt hashloc loc with Some idl -> idl | None -> []

(* Returns a list of instruction ids *)
let rec get_accesses hashloc (ll : location list) =
  match ll with
  | [] -> []
  | loc :: llocs -> find_in_hash hashloc loc @ get_accesses hashloc llocs

let compute_latency (ifrom : inst_info) = ifrom.latency

let latency_constraints bb =
  let written = LocHash.create 70
  and read = LocHash.create 70
  and count = ref 0
  and constraints = ref []
  and instr_infos = instruction_infos bb in
  let step (i : inst_info) =
    let raw = get_accesses written i.read_locs
    and waw = get_accesses written i.write_locs
    and war = get_accesses read i.write_locs in
    List.iter
      (fun i ->
        constraints :=
          {
            instr_from = i;
            instr_to = !count;
            latency = compute_latency (List.nth instr_infos i);
          }
          :: !constraints)
      raw;
    List.iter
      (fun i ->
        constraints :=
          {
            instr_from = i;
            instr_to = !count;
            latency = compute_latency (List.nth instr_infos i);
          }
          :: !constraints)
      waw;
    List.iter
      (fun i ->
        constraints :=
          { instr_from = i; instr_to = !count; latency = 0 } :: !constraints)
      war;
    if i.is_control then
      List.iter
        (fun n ->
          constraints :=
            { instr_from = n; instr_to = !count; latency = 0 } :: !constraints)
        (intlist !count);
    (* Updating "read" and "written" hashmaps *)
    List.iter
      (fun loc ->
        LocHash.replace written loc [ !count ];
        LocHash.replace read loc []
        (* Clearing all the entries of "read" hashmap when a register is written *))
      i.write_locs;
    List.iter
      (fun loc -> LocHash.replace read loc (!count :: find_in_hash read loc))
      i.read_locs;
    count := !count + 1
  in
  List.iter step instr_infos;
  !constraints

(**
 * Using the InstructionScheduler
 *)

let opweights = OpWeightsAsm.get_opweights ()

let build_problem bb =
  {
    max_latency = -1;
    resource_bounds = opweights.pipelined_resource_bounds;
    live_regs_entry = Registers.Regset.empty; (* unused here *)
    typing = (fun x -> AST.Tint);             (* unused here *)
    reference_counting = None;
    instruction_usages = instruction_usages bb;
    latency_constraints = latency_constraints bb;
  }

let get_from_indexes indexes l = List.map (List.nth l) indexes

(*let is_basic = function PBasic _ -> true | _ -> false*)
let is_control = function PControl _ -> true | _ -> false

let to_control = function
  | PControl i -> i
  | _ -> failwith "to_control: basic instruction found"

let rec body_to_instrs bdy =
  match bdy with [] -> [] | i :: l' -> PBasic i :: body_to_instrs l'

let rec instrs_to_bdy instrs =
  match instrs with
  | [] -> []
  | PBasic i :: l' -> i :: instrs_to_bdy l'
  | PControl _ :: l' -> failwith "instrs_to_bdy: control instruction found"

let repack li hd =
  let last = List.nth li (List.length li - 1) in
  if is_control last then
    let cut_li =
      Array.to_list @@ Array.sub (Array.of_list li) 0 (List.length li - 1)
    in
    { header = hd; body = instrs_to_bdy cut_li; exit = Some (to_control last) }
  else { header = hd; body = instrs_to_bdy li; exit = None }

module TimeHash = Hashtbl

(*Hash table : time => list of instruction ids *)

(* Flattening the minpack result *)
let hashtbl2flatarray h maxint =
  let rec f i =
    match TimeHash.find_opt h i with
    | None -> if i > maxint then [] else f (i + 1)
    | Some bund -> bund @ f (i + 1)
  in
  f 0

let find_max l =
  let rec f = function
    | [] -> None
    | e :: l -> (
        match f l with
        | None -> Some e
        | Some m -> if e > m then Some e else Some m)
  in
  match f l with None -> raise Not_found | Some m -> m

(* We still use the minpack algorithm even without bundles, but the result is then flattened *)
(*(* [0, 2, 3, 1, 1, 2, 4, 5] -> [[0], [3, 4], [1, 5], [2], [6], [7]] *)*)
let minpack_list (l : int list) =
  let timehash = TimeHash.create (List.length l) in
  let rec f i = function
    | [] -> ()
    | t :: l ->
        (match TimeHash.find_opt timehash t with
        | None -> TimeHash.add timehash t [ i ]
        | Some bund -> TimeHash.replace timehash t (bund @ [ i ]));
        f (i + 1) l
  in
  f 0 l;
  hashtbl2flatarray timehash (find_max l)

let bb_to_instrs bb =
  body_to_instrs bb.body
  @ match bb.exit with None -> [] | Some e -> [ PControl e ]

let build_solution bb sol =
  (* Remove last element - the total *)
  let tmp = Array.to_list @@ Array.sub sol 0 (Array.length sol - 1) in
  let pack = minpack_list tmp and instrs = bb_to_instrs bb in
  repack (get_from_indexes pack instrs) bb.header

let print_schedule sched =
  print_string "[ ";
  Array.iter (fun x -> Printf.printf "%d; " x) sched;
  print_endline "]"

let do_schedule bb =
  let problem = build_problem bb in
  if debug then print_problem stdout problem;
  let solution = scheduler_by_name !Clflags.option_fpostpass_sched problem in
  match solution with
  | None -> failwith "Could not find a valid schedule"
  | Some (sol, _) ->
      if debug then print_schedule sol;
      build_solution bb sol

(* Pack result *)
let pack_result (bb : bblock) = (bb.body, bb.exit)

let smart_schedule bb =
  let bb' =
    try do_schedule bb with
    | OpaqueInstruction ->
        if debug then
          Printf.eprintf "OpaqueInstruction raised, using identity scheduling\n";
        bb (* Identity in case of failure *)
    | e ->
        let msg = Printexc.to_string e and stack = Printexc.get_backtrace () in
        Printf.eprintf "Postpass scheduling could not complete: %s\n%s" msg
          stack;
        failwith "Invalid schedule"
  in
  pack_result bb'

let bblock_schedule bb =
  let identity_mode = not !Clflags.option_fpostpass in
  if debug && not identity_mode then (
    Printf.eprintf "###############################\n";
    Printf.eprintf "SCHEDULING\n");
  if stats then (
    let oc =
      open_out_gen [ Open_append; Open_creat ] 0o666 "oracle_stats.csv"
    in
    Printf.fprintf oc "%d\n" (Camlcoq.Z.to_int (size bb));
    close_out oc);
  if identity_mode then pack_result bb else smart_schedule bb

(** Called schedule function from Coq *)

let schedule bb =
  Timing.time_coq
    [
      'P'; 'o'; 's'; 't'; 'p'; 'a'; 's'; 's'; 'S'; 'c'; 'h'; 'e'; 'd'; 'u';
      'l'; 'i'; 'n'; 'g'; ' '; 'o'; 'r'; 'a'; 'c'; 'l'; 'e';
    ]
    bblock_schedule bb
