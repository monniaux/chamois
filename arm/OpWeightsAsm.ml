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

type instruction = PBasic of Asmblock.basic | PControl of Asmblock.control

type opweights = {
  pipelined_resource_bounds : int array;
  nr_non_pipelined_units : int;
  latency_of_op : instruction -> int -> int;
  resources_of_op : instruction -> int -> int array;
}

(* FIXME: this model does not take in account register interlocks *)
module Cortex_R5 = struct
  let latency_of_op (i: instruction) (nargs: int) =
    match i with
    | PBasic (PArith (PArithPP (i', _, _))) ->
        (match i' with
         | Pmovt _ | Pmovw _ -> 1
         | Pbfc _ -> 1
         | _ -> -1)
    | PBasic (PArith (PArithRO (i', _, _))) -> 1
    | PBasic (PArith (PArithPPP (i', _, _, _))) ->
        (match i' with
         | Pasr | Plsl | Plsr -> 1
         | Pbfi _ -> 1
         | Pmul -> 2
         | _ -> -1)
    | PBasic (PArith (PArithRRO (i', _, _, _))) -> 1
    | PBasic (PArith (PArithARRRR (i', _, _, _, _))) -> 2
    | PBasic (PArith (PArithDRRRR (i', _, _, _, _))) -> 2
    | PBasic (Psdiv (_, _, _)) -> 19
    | PBasic (Pudiv (_, _, _)) -> 18
    | PBasic (Pnop true) -> 1 
    | PBasic ((Pnop false) | (Pcfi_rel_offset _)) -> 0 
    | PBasic (PLoad (PLdi (Pcldi (Pldr, _, _, o)))) -> -1
    | PControl _ -> 9
    | _ -> -1

  (* instr ; ALU ; load/store *)
  let resource_bounds = [| 2; 1; 1 |]

  let res_no_alu = [| 1; 0; 0 |]
  and res_alu = [| 1; 1; 0 |]
  and res_load_store = [| 1; 0; 1 |]

end
