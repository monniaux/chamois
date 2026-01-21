(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.  *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

open Asmblock
open Camlcoq

type instruction = PBasic of basic | PControl of control

type opweights = {
  pipelined_resource_bounds : int array;
  nr_non_pipelined_units : int;
  latency_of_op : instruction -> int -> int;
  resources_of_op : instruction -> int -> int array;
}

(* FIXME: this model does not take in account register interlocks *)
(* TODO: Cortex_R5F ? *)
module Cortex_R5 = struct
  let latency_of_op (i: instruction) (nargs: int) =
    match i with
    | PBasic (PArith (PArithP (i', _))) ->
        (match i' with
         | Pgetcanary -> 4
         | Pflis _
         | Pmovw _ -> 1)
    | PBasic (PArith (PArithPP (i', _, _))) ->
        (match i' with
         | Pubfx _ | Psbfx _ -> 1
         | Pfcpyd -> 1
         | Pfabsd | Pfnegd | Pfabss | Pfnegs -> 1
         | Pfcvtsd | Pfcvtds -> 7
         | Pfsitod | Pfuitod -> 8
         | Pfsitos | Pfuitos -> 3
         | Psingle_of_bits
         | Phibits_of_float
         | Pbits_of_single -> 1)
    | PBasic (PArith (PArithRO (i', _, _))) ->
        (match i' with Pmov | Pmvn -> 1)
    | PBasic (PArith (PArithAPP (i', _, _))) ->
        (match i' with
         | Pmovt i -> 1
         | Pbfc _ -> 1)
    | PBasic (PArith (PArithPPP (i', _, _, _))) ->
        (match i' with
         | Pasr | Plsl | Plsr -> 1
         | Pmul -> 2
         | Pfaddd | Pfmuld | Pfsubd -> 9
         | Pfdivd -> 96
         | Pfadds | Pfmuls | Pfsubs -> 2
         | Pfdivs -> 16
         | Pbfi _ -> 1)
    | PBasic (PArith (PArithRRO (i', _, _, _))) ->
        (match i' with Padd | Pand | Pbic | Peor | Porr | Prsb | Psub -> 1)
    | PBasic (PArith (PArithAFFF (i', _, _, _))) ->
        (match i' with
         | Pfmlad | Pfmlsd -> 19
         | Pfmlas | Pfmlss -> 5)
    | PBasic (PArith (PArithRRRR (i', _, _, _, _))) ->
        (match i' with Pmla | Pmls -> 3)
    | PBasic (PArith (PArithDRRRR (i', _, _, _, _))) ->
        (match i' with Psmull | Pumull -> 3)
    | PBasic (PArith (PArithComparisonF (i', _))) ->
        (match i' with Pfcmpzd -> 2 | Pfcmpzs -> 1)
    | PBasic (PArith (PArithComparisonFF (i', _, _))) ->
        (match i' with Pfcmpd -> 2 | Pfcmps -> 1)
    | PBasic (PArith (PArithComparisonRO (i', _, _))) ->
        (match i' with Pcmp | Pcmn -> 1)
    | PBasic (PArith (Pflid _)) -> 1
    | PBasic (PArith (Pftosizd _))
    | PBasic (PArith (Pftouizd _)) -> 8
    | PBasic (PArith (Pftosizs _))
    | PBasic (PArith (Pftouizs _)) -> 3
    | PBasic (PArith (Pmovite _)) -> 3
    | PBasic (PArith (Pfmovite _)) -> 3
    | PBasic (PLoad (Pcldi (i', _, _, _))) ->
        (match i' with Pldr | Pldr_a | Pldrb | Pldrh | Pldrsb | Pldrsh -> 1)
    | PBasic (PLoad (Pcldipi (i', _, _, _))) ->
        (match i' with Pldr_pi | Pldr_api | Pldrb_pi | Pldrh_pi | Pldrsb_pi | Pldrsh_pi -> 1)
    | PBasic (PLoad (Pcldf (i', _, _, _))) ->
        (match i' with
         | Pfldd | Pfldd_a -> 1
         | Pflds -> 1)
    | PBasic (PLoad (Pclddi _)) -> 1
    | PBasic (PStore (Pcsti (i', _, _, _))) ->
        (match i' with Pstr | Pstr_a | Pstrb | Pstrh -> 1)
    | PBasic (PStore (Pcstipi (i', _, _, _))) ->
        (match i' with Pstr_pi | Pstr_api | Pstrb_pi | Pstrh_pi -> 1)
    | PBasic (PStore (Pcstf (i', _, _, _))) ->
        (match i' with 
         | Pfstd | Pfstd_a -> 1
         | Pfsts -> 1)
    | PBasic (PStore (Pcstdi _)) -> 1
    | PBasic (PMemcpy _) -> 2
    | PBasic (Pmemcpyf64 _) -> 2
    | PBasic (Pallocframe _) -> 2
    | PBasic (Pfreeframe _) -> 1
    | PBasic (Ploadsymbol _) -> 2
    | PBasic (Psdiv _) -> 20
    | PBasic (Pudiv _) -> 19
    | PBasic (Pnop true) -> 1
    | PBasic ((Pnop false) | (Pcfi_rel_offset _)) -> 0
    | PControl _ -> 9

  let nr_non_pipelined_units = 1 (* Divider unit *)

  (* respecting Cortex_R5 dual issues possible combinations *)
  (* resource_bounds: [| instr; ALU; reg-shift ALU; LSU |] *)
  let resource_bounds = [| 2; 1; 1; 1 |]
  let res_nop = [| 1; 0; 0; 0 |]
  and res_alu = [| 1; 1; 0; 0 |]
  and res_reg_shift_alu = [| 1; 1; 1; 0 |]
  and res_lsu = [| 1; 0; 1; 1 |]
  and res_mov = [| 1; 0; 0; 0 |]

  and res_all = [| 1; 1; 1; 1 |]
  let resources_of_op (i: instruction) (nargs: int) =
    match i with
    | PBasic (PArith (PArithP (i', _))) ->
        (match i' with
         | Pgetcanary -> res_all
         | Pflis _ -> res_all
         | Pmovw _ -> res_mov)
    | PBasic (PArith (PArithPP (i', _, _))) ->
        (match i' with
         | Pubfx _ | Psbfx _ -> res_alu
         | Pfcpyd -> res_all
         | Pfabsd | Pfnegd | Pfabss | Pfnegs -> res_all
         | Pfcvtsd | Pfcvtds -> res_all
         | Pfsitod | Pfuitod -> res_all
         | Pfsitos | Pfuitos -> res_all
         | Psingle_of_bits
         | Phibits_of_float
         | Pbits_of_single -> res_all)
    | PBasic (PArith (PArithRO (i', _, o))) ->
        (match i' with Pmov | Pmvn ->
             (match o with
              | Asm.SOimm n -> if (Z.to_int n) < 4096 then res_mov else res_alu
              | Asm.SOreg _ -> res_mov
              | _ -> res_reg_shift_alu))
    | PBasic (PArith (PArithAPP (i', _, _))) ->
        (match i' with
         | Pmovt _ -> res_alu
         | Pbfc _ -> res_alu)
    | PBasic (PArith (PArithPPP (i', _, _, _))) ->
        (match i' with
         | Pasr | Plsl | Plsr -> res_alu
         | Pmul -> res_all
         | Pfaddd | Pfmuld | Pfsubd -> res_all
         | Pfdivd -> res_all
         | Pfadds | Pfmuls | Pfsubs -> res_all
         | Pfdivs -> res_all
         | Pbfi _ -> res_alu)
    | PBasic (PArith (PArithRRO (i', _, _, o))) ->
        (match i' with Padd | Pand | Pbic | Peor | Porr | Prsb | Psub ->
             (match o with
              | Asm.SOimm _ | Asm.SOreg _ -> res_alu
              | _ -> res_reg_shift_alu))
    | PBasic (PArith (PArithAFFF (i', _, _, _))) ->
        (match i' with Pfmlad | Pfmlsd | Pfmlas | Pfmlss -> res_all)
    | PBasic (PArith (PArithRRRR (i', _, _, _, _))) ->
        (match i' with Pmla | Pmls -> res_all)
    | PBasic (PArith (PArithDRRRR (i', _, _, _, _))) ->
        (match i' with Psmull | Pumull -> res_all)
    | PBasic (PArith (PArithComparisonF (i', _))) ->
        (match i' with Pfcmpzd | Pfcmpzs -> res_all)
    | PBasic (PArith (PArithComparisonFF (i', _, _))) ->
        (match i' with Pfcmpd | Pfcmps -> res_all)
    | PBasic (PArith (PArithComparisonRO (i', _, o))) ->
        (match i' with Pcmp | Pcmn ->
             (match o with
              | Asm.SOimm _ | Asm.SOreg _ -> res_alu
              | _ -> res_reg_shift_alu))
    | PBasic (PArith (Pflid _)) -> res_all
    | PBasic (PArith (Pftosizd _))
    | PBasic (PArith (Pftouizd _)) -> res_all
    | PBasic (PArith (Pftosizs _))
    | PBasic (PArith (Pftouizs _)) -> res_all
    | PBasic (PArith (Pmovite _)) -> res_all
    | PBasic (PArith (Pfmovite _)) -> res_all
    | PBasic (PLoad (Pcldi (i', _, _, o))) ->
        (match i' with Pldr | Pldr_a | Pldrb | Pldrh | Pldrsb | Pldrsh ->
             (match o with
              | Asm.SOimm _ | Asm.SOreg _ -> res_lsu
              | Asm.SOlsl (_, n) when (Z.to_int n) >= 0 && (Z.to_int n) <= 3 -> res_lsu
              | _ -> res_all))
    | PBasic (PLoad (Pcldipi (i', _, _, _))) ->
        (match i' with Pldr_pi | Pldr_api | Pldrb_pi | Pldrh_pi | Pldrsb_pi | Pldrsh_pi -> res_lsu)
    | PBasic (PLoad (Pclddi _)) -> res_lsu
    | PBasic (PLoad (Pcldf (i', _, _, _))) ->
        (match i' with
         | Pfldd | Pfldd_a -> res_all
         | Pflds -> res_all)
    | PBasic (PStore (Pcsti (i', _, _, o))) ->
        (match i' with Pstr | Pstr_a | Pstrb | Pstrh ->
             (match o with
              | Asm.SOimm _ | Asm.SOreg _ -> res_lsu
              | Asm.SOlsl (_, n) when (Z.to_int n) >= 0 && (Z.to_int n) <= 3 -> res_lsu
              | _ -> res_all))
    | PBasic (PStore (Pcstipi (i', _, _, _))) ->
        (match i' with Pstr_pi | Pstr_api | Pstrb_pi | Pstrh_pi -> res_lsu)
    | PBasic (PStore (Pcstf (i', _, _, _))) ->
        (match i' with 
         | Pfstd | Pfstd_a -> res_all
         | Pfsts -> res_all)
    | PBasic (PStore (Pcstdi _)) -> res_lsu
    | PBasic (PMemcpy _) -> res_lsu
    | PBasic (Pmemcpyf64 _) -> res_lsu
    | PBasic (Pallocframe _) -> res_all
    | PBasic (Pfreeframe _) -> res_all
    | PBasic (Ploadsymbol _) -> res_all
    | PBasic (Psdiv _) -> res_all
    | PBasic (Pudiv _) -> res_all
    | PBasic (Pnop true) -> res_nop
    | PBasic ((Pnop false) | (Pcfi_rel_offset _)) -> [| 0; 0; 0; 0 |]
    | PControl _ -> res_all

end

let get_opweights () : opweights =
  (*match !Clflags.option_mtune with*)
  (*| "cortex-a53" | "cortex-a35" | "" ->*)
  {
    pipelined_resource_bounds = Cortex_R5.resource_bounds;
    nr_non_pipelined_units = Cortex_R5.nr_non_pipelined_units;
    latency_of_op = Cortex_R5.latency_of_op;
    resources_of_op = Cortex_R5.resources_of_op
  }
  (*| xxx -> failwith (Printf.sprintf "unknown -mtune: %s" xxx)*);;
