open BTL
open Registers
open BTL_BlockOptimizeraux
open RTLtyping

(* this function forwards all the simple MOV A B instructions
 * to Bmemcpy arguments, useful when we need to merge `Bmemcpy`s
 * N.B.: this needs ssa-like register renamed BB blocks *)
val forward_moves_bmemcpy: iblock -> Regset.t -> iblock

(** this function will give a new iblock list from a `seqa` array and some useful scheduling infos
 ** (e.g. live registers at entry, typing environment for `define_problem`...),
 ** with fused `Bmemcpy`s. the block will be rescheduled *)
val memcpy_fuse: (iblock * Regset.t) array -> Regset.t -> regenv -> bool ->
                 ((reg, register_info) Hashtbl.t) * (reg * mentions_element) list array ->
                 iblock list option
