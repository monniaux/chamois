(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Cyril Six          Kalray                         *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*                                                             *)
(*  Copyright Kalray. Copyright VERIMAG. All rights reserved.  *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

open Asmblock
open OpWeightsAsm
open InstructionScheduler

let debug = true

(**
 * Extracting infos from Asm instructions
 *)

type location = Reg of Asm.preg | Mem | IREG0_XZR

type ab_inst_rec = {
  inst : real_instruction;
  write_locs : location list;
  read_locs : location list;
  is_control : bool;
}

(** Asm constructor to real instructions *)

exception OpaqueInstruction

let arith_p_real = function
  | Padrp (_, _) -> Adrp
  | Pmovz (_, _, _) -> Movz
  | Pmovn (_, _, _) -> Movn
  | Pfmovimms _ -> Fmov (* TODO not sure about this and below too *)
  | Pfmovimmd _ -> Fmov

let arith_pp_real = function
  | Pmov -> Mov
  | Pmovk (_, _, _) -> Movk
  | Paddadr (_, _) -> Add
  | Psbfiz (_, _, _) -> Sbfiz
  | Psbfx (_, _, _) -> Sbfx
  | Pubfiz (_, _, _) -> Ubfiz
  | Pubfx (_, _, _) -> Ubfx
  | Pfmov -> Fmov
  | Pfcvtds -> Fcvt
  | Pfcvtsd -> Fcvt
  | Pfabs _ -> Fabs
  | Pfneg _ -> Fneg
  | Pscvtf (_, _) -> Scvtf
  | Pucvtf (_, _) -> Ucvtf
  | Pfcvtzs (_, _) -> Fcvtzs
  | Pfcvtzu (_, _) -> Fcvtzu
  | Paddimm (_, _) -> Add
  | Psubimm (_, _) -> Sub

let arith_ppp_real = function
  | Pasrv _ -> Asr
  | Plslv _ -> Lsl
  | Plsrv _ -> Lsr
  | Prorv _ -> Ror
  | Psmulh -> Smulh
  | Pumulh -> Umulh
  | Psdiv _ -> Sdiv
  | Pudiv _ -> Udiv
  | Paddext _ -> Add
  | Psubext _ -> Sub
  | Pfadd _ -> Fadd
  | Pfdiv _ -> Fdiv
  | Pfmul _ -> Fmul
  | Pfsub _ -> Fsub

let arith_rr0r_real = function
  | Padd (_, _) -> Add
  | Psub (_, _) -> Sub
  | Pand (_, _) -> And
  | Pbic (_, _) -> Bic
  | Peon (_, _) -> Eon
  | Peor (_, _) -> Eor
  | Porr (_, _) -> Orr
  | Porn (_, _) -> Orn

let arith_rr0_real = function
  | Pandimm (_, _) -> And
  | Peorimm (_, _) -> Eor
  | Porrimm (_, _) -> Orr

let arith_arrrr0_real = function Pmadd _ -> Madd | Pmsub _ -> Msub

let arith_comparison_p_real = function
  | Pfcmp0 _ -> Fcmp
  | Pcmpimm (_, _) -> Cmp
  | Pcmnimm (_, _) -> Cmn
  | Ptstimm (_, _) -> Tst

let arith_comparison_pp_real = function
  | Pcmpext _ -> Cmp
  | Pcmnext _ -> Cmn
  | Pfcmp _ -> Fcmp

let arith_comparison_r0r_real = function
  | Pcmp (_, _) -> Cmp
  | Pcmn (_, _) -> Cmn
  | Ptst (_, _) -> Tst

let arith_comparison_rr0r_real = function
  | Padd (_, _) -> Add
  | Psub (_, _) -> Sub
  | Pand (_, _) -> And
  | Pbic (_, _) -> Bic
  | Peon (_, _) -> Eon
  | Peor (_, _) -> Eor
  | Porr (_, _) -> Orr
  | Porn (_, _) -> Orn

let arith_comparison_rr0_real = function
  | Pandimm (_, _) -> And
  | Peorimm (_, _) -> Eor
  | Porrimm (_, _) -> Orr

let arith_comparison_arrrr0_real = function Pmadd _ -> Madd | Pmsub _ -> Msub

let store_rs_a_real = function
  | Pstrw -> Str
  | Pstrw_a -> Str
  | Pstrx -> Str
  | Pstrx_a -> Str
  | Pstrb -> Strb
  | Pstrh -> Strh
  | Pstrs -> Str
  | Pstrd -> Str
  | Pstrd_a -> Str

let load_rd_a_real = function
  | Pldrw -> Ldr
  | Pldrw_a -> Ldr
  | Pldrx -> Ldr
  | Pldrx_a -> Ldr
  | Pldrb _ -> Ldrb
  | Pldrsb _ -> Ldrsb
  | Pldrh _ -> Ldrh
  | Pldrsh _ -> Ldrsh
  | Pldrzw -> Ldr
  | Pldrsw -> Ldrsw
  | Pldrs -> Ldr
  | Pldrd -> Ldr
  | Pldrd_a -> Ldr

let loadsymbol_real = Ldr

let cvtsw2x_real = Sxtw

let cvtuw2x_real = Uxtw

let cset_real = Cset

let csel_real = Csel

let fmovi_real = Fmov

let fnmul_real = Fnmul

let b_real = B

let bc_real = B

let bl_real = Bl

let bs_real = B

let blr_real = Blr

let br_real = Br

let ret_real = Ret

let cbnz_real = Cbnz

let cbz_real = Cbz

let tbnz_real = Tbnz

let tbz_real = Tbz

let btbl_real = Btbl

let allocframe_real = Allocframe

let freeframe_real = Freeframe

let builtin_real = Builtin

let cvtx2w_real = Cvtx2w

let is_XZR = function IREG0_XZR -> true | _ -> false

let reg_of_pc = Reg Asm.PC

let reg_of_dreg r = Reg (Asm.DR r)

let reg_of_ireg r = Reg (Asm.DR (Asm.IR (Asm.RR1 r)))

let reg_of_iregsp r = Reg (Asm.DR (Asm.IR r))

let reg_of_ireg0 r =
  match r with Asm.RR0 ir -> reg_of_ireg ir | Asm.XZR -> IREG0_XZR

let reg_of_freg r = Reg (Asm.DR (Asm.FR r))

let reg_of_cr r = Reg (Asm.CR r)

let regXSP = Reg (Asm.DR (Asm.IR Asm.XSP))

let flags_wlocs =
  [ reg_of_cr Asm.CN; reg_of_cr Asm.CZ; reg_of_cr Asm.CC; reg_of_cr Asm.CV ]

let arith_p_rec i rd =
  {
    inst = arith_p_real i;
    write_locs = [ rd ];
    read_locs = [];
    is_control = false;
  }

let arith_pp_rec i rd rs =
  {
    inst = arith_pp_real i;
    write_locs = [ rd ];
    read_locs = [ rs ];
    is_control = false;
  }

let arith_ppp_rec i rd r1 r2 =
  {
    inst = arith_ppp_real i;
    write_locs = [ rd ];
    read_locs = [ r1; r2 ];
    is_control = false;
  }

let arith_rr0r_rec i rd r1 r2 =
  let rlocs = if is_XZR r1 then [ r2 ] else [ r1; r2 ] in
  {
    inst = arith_rr0r_real i;
    write_locs = [ rd ];
    read_locs = rlocs;
    is_control = false;
  }

let arith_rr0_rec i rd r1 =
  let rlocs = if is_XZR r1 then [] else [ r1 ] in
  {
    inst = arith_rr0_real i;
    write_locs = [ rd ];
    read_locs = rlocs;
    is_control = false;
  }

let arith_arrrr0_rec i rd r1 r2 r3 =
  let rlocs = if is_XZR r3 then [ r1; r2 ] else [ r1; r2; r3 ] in
  {
    inst = arith_arrrr0_real i;
    write_locs = [ rd ];
    read_locs = rlocs;
    is_control = false;
  }

let arith_comparison_pp_rec i r1 r2 =
  {
    inst = arith_comparison_pp_real i;
    write_locs = flags_wlocs;
    read_locs = [ r1; r2 ];
    is_control = false;
  }

let arith_comparison_r0r_rec i r1 r2 =
  let rlocs = if is_XZR r1 then [ r2 ] else [ r1; r2 ] in
  {
    inst = arith_comparison_r0r_real i;
    write_locs = flags_wlocs;
    read_locs = rlocs;
    is_control = false;
  }

let arith_comparison_p_rec i r1 =
  {
    inst = arith_comparison_p_real i;
    write_locs = flags_wlocs;
    read_locs = [ r1 ];
    is_control = false;
  }

let get_eval_addressing_rlocs a =
  match a with
  | Asm.ADimm (base, _) -> [ reg_of_iregsp base ]
  | Asm.ADreg (base, r) -> [ reg_of_iregsp base; reg_of_ireg r ]
  | Asm.ADlsl (base, r, _) -> [ reg_of_iregsp base; reg_of_ireg r ]
  | Asm.ADsxt (base, r, _) -> [ reg_of_iregsp base; reg_of_ireg r ]
  | Asm.ADuxt (base, r, _) -> [ reg_of_iregsp base; reg_of_ireg r ]
  | Asm.ADadr (base, _, _) -> [ reg_of_iregsp base ]
  | Asm.ADpostincr (base, _) -> []

let load_rec ld rd a =
  {
    inst = load_rd_a_real ld;
    write_locs = [ rd ];
    read_locs = [ Mem ] @ get_eval_addressing_rlocs a;
    is_control = false;
  }

let store_rec st r a =
  {
    inst = store_rs_a_real st;
    write_locs = [ Mem ];
    read_locs = [ r; Mem ] @ get_eval_addressing_rlocs a;
    is_control = false;
  }

let loadsymbol_rec rd id =
  {
    inst = loadsymbol_real;
    write_locs = [ rd ];
    read_locs = [ Mem ];
    is_control = false;
  }

let cvtsw2x_rec rd r1 =
  {
    inst = cvtsw2x_real;
    write_locs = [ rd ];
    read_locs = [ r1 ];
    is_control = false;
  }

let cvtuw2x_rec rd r1 =
  {
    inst = cvtuw2x_real;
    write_locs = [ rd ];
    read_locs = [ r1 ];
    is_control = false;
  }

let cvtx2w_rec rd =
  {
    inst = cvtx2w_real;
    write_locs = [ rd ];
    read_locs = [ rd ];
    is_control = false;
  }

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

let cset_rec rd c =
  {
    inst = cset_real;
    write_locs = [ rd ];
    read_locs = get_testcond_rlocs c;
    is_control = false;
  }

let csel_rec rd r1 r2 c =
  {
    inst = csel_real;
    write_locs = [ rd ];
    read_locs = [ r1; r2 ] @ get_testcond_rlocs c;
    is_control = false;
  }

let fmovi_rec fsz rd r1 =
  let rlocs = if is_XZR r1 then [] else [ r1 ] in
  {
    inst = fmovi_real;
    write_locs = [ rd ];
    read_locs = rlocs;
    is_control = false;
  }

let fnmul_rec fsz rd r1 r2 =
  {
    inst = fnmul_real;
    write_locs = [ rd ];
    read_locs = [ r1; r2 ];
    is_control = false;
  }

let allocframe_rec sz linkofs =
  {
    inst = allocframe_real;
    write_locs = [ Mem; regXSP; reg_of_ireg Asm.X16; reg_of_ireg Asm.X29 ];
    read_locs = [ regXSP; Mem ];
    is_control = false;
  }

let freeframe_rec sz linkofs =
  {
    inst = freeframe_real;
    write_locs = [ Mem; regXSP; reg_of_ireg Asm.X16 ];
    read_locs = [ regXSP; Mem ];
    is_control = false;
  }

let arith_rec i =
  match i with
  | PArithP (i', rd) -> arith_p_rec i' (reg_of_dreg rd)
  | PArithPP (i', rd, rs) -> arith_pp_rec i' (reg_of_dreg rd) (reg_of_dreg rs)
  | PArithPPP (i', rd, r1, r2) ->
      arith_ppp_rec i' (reg_of_dreg rd) (reg_of_dreg r1) (reg_of_dreg r2)
  | PArithRR0R (i', rd, r1, r2) ->
      arith_rr0r_rec i' (reg_of_ireg rd) (reg_of_ireg0 r1) (reg_of_ireg r2)
  | PArithRR0 (i', rd, r1) ->
      arith_rr0_rec i' (reg_of_ireg rd) (reg_of_ireg0 r1)
  | PArithARRRR0 (i', rd, r1, r2, r3) ->
      arith_arrrr0_rec i' (reg_of_ireg rd) (reg_of_ireg r1) (reg_of_ireg r2)
        (reg_of_ireg0 r3)
  | PArithComparisonPP (i', r1, r2) ->
      arith_comparison_pp_rec i' (reg_of_dreg r1) (reg_of_dreg r2)
  | PArithComparisonR0R (i', r1, r2) ->
      arith_comparison_r0r_rec i' (reg_of_ireg0 r1) (reg_of_ireg r2)
  | PArithComparisonP (i', r1) -> arith_comparison_p_rec i' (reg_of_dreg r1)
  | Pcset (rd, c) -> cset_rec (reg_of_ireg rd) c
  | Pfmovi (fsz, rd, r1) -> fmovi_rec fsz (reg_of_freg rd) (reg_of_ireg0 r1)
  | Pcsel (rd, r1, r2, c) ->
      csel_rec (reg_of_dreg rd) (reg_of_dreg r1) (reg_of_dreg r2) c
  | Pfnmul (fsz, rd, r1, r2) ->
      fnmul_rec fsz (reg_of_freg rd) (reg_of_freg r1) (reg_of_freg r2)

let basic_rec i =
  match i with
  | PArith i' -> arith_rec i'
  | PLoad (ld, rd, a) -> load_rec ld (reg_of_dreg rd) a
  | PStore (st, r, a) -> store_rec st (reg_of_dreg r) a
  | Pallocframe (sz, linkofs) -> allocframe_rec sz linkofs
  | Pfreeframe (sz, linkofs) -> freeframe_rec sz linkofs
  | Ploadsymbol (rd, id) -> loadsymbol_rec (reg_of_ireg rd) id
  | Pcvtsw2x (rd, r1) -> cvtsw2x_rec (reg_of_ireg rd) (reg_of_ireg r1)
  | Pcvtuw2x (rd, r1) -> cvtuw2x_rec (reg_of_ireg rd) (reg_of_ireg r1)
  | Pcvtx2w rd -> cvtx2w_rec (reg_of_ireg rd)

let builtin_rec ef args res =
  (* XXX verify this *)
  {
    inst = builtin_real;
    write_locs = [ Mem ];
    read_locs = [ Mem ];
    is_control = true;
  }

let ctl_flow_rec i =
  match i with
  | Pb lbl ->
      {
        inst = b_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_pc ];
        is_control = true;
      }
  | Pbc (c, lbl) ->
      {
        inst = bc_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_pc ];
        is_control = true;
      }
  | Pbl (id, sg) ->
      {
        inst = bl_real;
        write_locs = [ reg_of_ireg Asm.X30; reg_of_pc ];
        read_locs = [ reg_of_pc ];
        is_control = true;
      }
      (* XXX not sure about X30 *)
  | Pbs (id, sg) ->
      {
        inst = bs_real;
        write_locs = [ reg_of_pc ];
        read_locs = [];
        is_control = true;
      }
  | Pblr (r, sg) ->
      {
        inst = blr_real;
        write_locs = [ reg_of_ireg Asm.X30; reg_of_pc ];
        read_locs = [ reg_of_ireg r ];
        is_control = true;
      }
  | Pbr (r, sg) ->
      {
        inst = br_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r ];
        is_control = true;
      }
  | Pret r ->
      {
        inst = ret_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r ];
        is_control = true;
      }
  | Pcbnz (sz, r, lbl) ->
      {
        inst = cbnz_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r; reg_of_pc ];
        is_control = true;
      }
  | Pcbz (sz, r, lbl) ->
      {
        inst = cbz_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r; reg_of_pc ];
        is_control = true;
      }
  | Ptbnz (sz, r, n, lbl) ->
      {
        inst = tbnz_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r; reg_of_pc ];
        is_control = true;
      }
  | Ptbz (sz, r, n, lbl) ->
      {
        inst = tbz_real;
        write_locs = [ reg_of_pc ];
        read_locs = [ reg_of_ireg r; reg_of_pc ];
        is_control = true;
      }
  | Pbtbl (r1, tbl) ->
      {
        inst = btbl_real;
        write_locs = [ reg_of_ireg Asm.X16; reg_of_ireg Asm.X17; reg_of_pc ];
        read_locs = [ reg_of_ireg r1; reg_of_pc ];
        is_control = true;
      }

(* XXX Verify this (Pbtbl) *)

let control_rec i =
  match i with
  | Pbuiltin (ef, args, res) -> builtin_rec ef args res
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
  usage : int array;
  (* resources consumed by the instruction *)
  latency : int;
}
(** Abstraction providing all the necessary informations for solving the scheduling problem *)

(*(** Resources *)*)
(*type rname = Rissue | Rtiny | Rlite | Rfull | Rlsu | Rmau | Rbcu | Rtca | Rauxr | Rauxw | Rcrrp | Rcrwl | Rcrwh | Rnop*)

(*let resource_names = [Rissue; Rtiny; Rlite; Rfull; Rlsu; Rmau; Rbcu; Rtca; Rauxr; Rauxw; Rcrrp; Rcrwl; Rcrwh; Rnop]*)

(*let rec find_index elt l =*)
(*match l with*)
(*| [] -> raise Not_found*)
(*| e::l -> if (e == elt) then 0*)
(*else 1 + find_index elt l*)

(*let resource_id resource : int = find_index resource resource_names*)

(*let resource_bounds : int array = Array.of_list (List.map resource_bound resource_names)*)

(*let rec empty_inter la = function*)
(*| [] -> true*)
(*| b::lb -> if (List.mem b la) then false else empty_inter la lb*)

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

(*let instruction_infos bb = instruction_recs bb*)

let instruction_usages bb =
  let usages = List.map (fun info -> info.usage) (instruction_infos bb) in
  Array.of_list usages

(**
 * Latency constraints building
 *)

(*(* type access = { inst: int; loc: location } *)*)

(*let preg2int pr = Camlcoq.P.to_int @@ Asmblockdeps.ppos pr*)

(*let loc2int = function*)
(*| Mem -> 1*)
(*| Reg pr -> preg2int pr*)

(*(* module HashedLoc = struct*)
  (*type t = { loc: location; key: int }*)
  (*let equal l1 l2 = (l1.key = l2.key)*)
  (*let hash l = l.key*)
  (*let create (l:location) : t = { loc=l; key = loc2int l }*)
(*end *)*)

(*(* module LocHash = Hashtbl.Make(HashedLoc) *)*)
module LocHash = Hashtbl

(*(* Hash table : location => list of instruction ids *)*)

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

(*let dlat = inst_info_to_dlatency ito*)
(*in let lat = ifrom.latency + dlat*)
(*in assert (lat >= 0); if (lat == 0) then 1 else lat*)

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

(* TODO RESUME HERE *)

let opweights = OpWeightsAsm.get_opweights ()

let build_problem bb =
  {
    max_latency = -1;
    resource_bounds = opweights.pipelined_resource_bounds;
    instruction_usages = instruction_usages bb;
    latency_constraints = latency_constraints bb;
  }

(*let rec find_min_opt (l: int option list) =*)
(*match l with*)
(*| [] -> None *)
(*| e :: l ->*)
(*begin match find_min_opt l with*)
(*| None -> e*)
(*| Some m ->*)
(*begin match e with*)
(*| None -> Some m*)
(*| Some n -> if n < m then Some n else Some m*)
(*end*)
(*end*)

(*let rec filter_indexes predicate = function*)
(*| [] -> []*)
(*| e :: l -> if (predicate e) then e :: (filter_indexes predicate l) else filter_indexes predicate l*)

let get_from_indexes indexes l = List.map (List.nth l) indexes

(*let is_basic = function PBasic _ -> true | _ -> false*)
let is_control = function PControl _ -> true | _ -> false

(*let to_basic = function*)
(*| PBasic i -> i*)
(*| _ -> failwith "to_basic: control instruction found"*)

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

(*let extract_some o = match o with Some e -> e | None -> failwith "extract_some: None found"*)

(*let rec find_min = function*)
(*| [] -> None*)
(*| e :: l ->*)
(*match find_min l with*)
(*| None -> Some e*)
(*| Some m -> if (e < m) then Some e else Some m*)

(*let rec remove_all m = function*)
(*| [] -> []*)
(*| e :: l -> if m=e then remove_all m l*)
(*else e :: (remove_all m l)*)

(*let rec find_mins l = match find_min l with*)
(*| None -> []*)
(*| Some m -> m :: find_mins (remove_all m l)*)

(*let find_all_indices m l = *)
(*let rec find m off = function*)
(*| [] -> []*)
(*| e :: l -> if m=e then off :: find m (off+1) l*)
(*else find m (off+1) l*)
(*in find m 0 l*)

module TimeHash = Hashtbl

(*Hash table : time => list of instruction ids *)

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
        | Some m -> if e > m then Some e else Some m )
  in
  match f l with None -> raise Not_found | Some m -> m

(*(* [0, 2, 3, 1, 1, 2, 4, 5] -> [[0], [3, 4], [1, 5], [2], [6], [7]] *)*)
let minpack_list (l : int list) =
  let timehash = TimeHash.create (List.length l) in
  let rec f i = function
    | [] -> ()
    | t :: l ->
        ( match TimeHash.find_opt timehash t with
        | None -> TimeHash.add timehash t [ i ]
        | Some bund -> TimeHash.replace timehash t (bund @ [ i ]) );
        f (i + 1) l
  in
  f 0 l;
  hashtbl2flatarray timehash (find_max l)

(*let minpack_list l =*)
(*let mins = find_mins l*)
(*in List.map (fun m -> find_all_indices m l) mins*)

let bb_to_instrs bb =
  body_to_instrs bb.body
  @ match bb.exit with None -> [] | Some e -> [ PControl e ]

let build_solution bb sol =
  (* Remove last element - the total *)
  let tmp = Array.to_list @@ Array.sub sol 0 (Array.length sol - 1) in
  let pack = minpack_list tmp and instrs = bb_to_instrs bb in
  repack (get_from_indexes pack instrs) bb.header

(*in let rec bund hd = function*)
(*| [] -> []*)
(*| pack :: packs -> repack (get_from_indexes pack instrs) hd :: (bund [] packs)*)
(*in bund bb.header packs*)

(*let print_inst oc = function i -> TargetPrinter.Target.print_instructions oc i*)
(*| Asm.Pallocframe(sz, ofs) -> Printf.fprintf oc "	Pallocframe\n"*)
(*| Asm.Pfreeframe(sz, ofs) -> Printf.fprintf oc "	Pfreeframe\n"*)
(*| Asm.Pbuiltin(ef, args, res) -> Printf.fprintf oc "	Pbuiltin\n"*)

(*let print_bb oc bb =*)
(*match Asmgen.Asmblock_TRANSF.unfold_bblock bb with*)
(*| Errors.OK instructions -> List.iter (print_inst oc) instructions*)
(*| Errors.Error _ -> Printf.eprintf "Error in print_bb"*)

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
  | Some sol ->
      if debug then print_schedule sol;
      build_solution bb sol

(**
 * Dumb schedule if the above doesn't work
 *)

(* Pack result *)
let pack_result (bb : bblock) = (bb.body, bb.exit)

(**
 * Separates the opaque instructions such as Pfreeframe and Pallocframe
 *)

(*let is_opaque = function*)
(*| Pallocframe _ | Pfreeframe _ -> true*)
(*| _ -> false*)

(*(* Returns : (accumulated instructions, remaining instructions, opaque instruction if found) *)*)
(*let rec biggest_wo_opaque = function
  | [] -> ([], [], None)
  | i :: li -> if is_opaque i then ([], li, Some i)
               else let big, rem, opaque = biggest_wo_opaque li in (i :: big, rem, opaque);;

let separate_opaque bb =
  let instrs = bb_to_instrs bb
  in let rec f hd li =
    match li with
    | [] -> []
    | li -> let big, rem, opaque = biggest_wo_opaque li in
            match opaque with
            | Some i ->
                (match big with
                | [] -> (repack [i] hd) :: (f [] rem)
                | big -> (repack big hd) :: (bundlize [i] []) :: (f [] rem)
                )
            | None -> (bundlize big hd) :: (f [] rem)
  in f bb.header instrs*)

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
    Printf.eprintf "SCHEDULING\n" );
  if identity_mode then pack_result bb else smart_schedule bb

(** Called schedule function from Coq *)

(*let schedule_notime bb = let toto = bblock_schedule in toto*)
let schedule bb =
  Timing.time_coq
    [
      'P';
      'o';
      's';
      't';
      'p';
      'a';
      's';
      's';
      'S';
      'c';
      'h';
      'e';
      'd';
      'u';
      'l';
      'i';
      'n';
      'g';
      ' ';
      'o';
      'r';
      'a';
      'c';
      'l';
      'e';
    ]
    bblock_schedule bb
