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

(** Common type definitions for BTL: oracles' types and shadow fields *)

open Registers

type inst_info_shadow = {
  mutable inumb : int;
  mutable opt_info : bool option;
  mutable visited : bool;
  mutable unfolded : int;
  mutable liveins : Regset.t;
}
(** This struct is a shadow field attached to each BTL instruction
 * inumb: int field used for remembering the original numbering of CFG
 * opt_info: option bool used for various tests:
 *  - On Bcond, stores the prediction information
 *  - On Bload, stores the trapping information (if Some false, the load was
 *    initially non-trapping, and the opposite if some true)
 * visited: boolean used to tag instructions
 * liveins: set of lives registers
 *)

type block_info = {
  mutable bnumb : int;
  mutable visited : bool;
  mutable input_regs : Regset.t;
  mutable s_output_regs : Regset.t;
  mutable successors: Camlcoq.P.t list;
  mutable predecessors: Camlcoq.P.t list;
}
(** Shadow field attached to each BTL iblock_info type
 * bnumb: int representing the block id in the BTL CFG
 * visited:  boolean used to tag blocks
 * input_regs: set of input (live) registers
 * s_output_regs: set of output (live) registers
 * successors and predecessors: list of them
 *)

type function_info = {
  typing : RTLtyping.regenv;
  bb_mode : bool;
}
(** Shadow field attached to each BTL function
 * typing: field transferring RTL typing information in BTL (used in regpres scheduling)
 *)

(** Notations for Ordered sets of integers *)
module OrdIS = Set.Make (Int)
let ($?) i is = OrdIS.mem i is
let ($+) i is = OrdIS.add i is
let ($-) i is = OrdIS.remove i is
let ($|$) is1 is2 = OrdIS.union is1 is2
let ($&$) is1 is2 = OrdIS.inter is1 is2
let (~$) i = OrdIS.singleton i
let (!$-) is = OrdIS.min_elt is
let (!$+) is = OrdIS.max_elt is

(** Type of invariants in oracles *)
type inv_t = Gluing | History

let undef_node = -1

(* TODO: remove the useless arg ? *)
let def_binfo () =
  {
    bnumb = undef_node;
    visited = false;
    input_regs = Regset.empty;
    s_output_regs = Regset.empty;
    successors = [];
    predecessors = [];
  }
