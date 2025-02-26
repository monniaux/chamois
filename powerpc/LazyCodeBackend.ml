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

open Maps

let is_constant_op op = false

let get_const_from_reg r =
  failwith "get_const_from_reg: SR NYS"

let match_injuring_op op args dst cargs = None

let is_sr_candidate_op op args dst o_pc = None

let is_immediate_sr_op op = false

let extract_ckey_const ckey = failwith "extract_ckey_const: unsupported ckey"

let mk_sr_update_op l = failwith "sr_update_op: SR NYS"

let is_sr_update_op op = false

let is_affine_op op = false

let simplify_trivial_ops btl id2blk = (btl, PTree.empty)

let refold_ops btl id2blk lcandidates = (btl, PTree.empty)
 
