open DebugPrint
open BTL
open Op
open Camlcoq
open Registers

module IS = Set.Make(Int)
module IM = Map.Make (Int)

type cpy_merge_addressing = CpyReg of int | CpyStk
type cpy_merge_info =
  { ids: int list; range_s: int * int; range_d: int * int;
    addr_s: cpy_merge_addressing; addr_d: cpy_merge_addressing;
    al: int; iinfo: inst_info }

(* this function forwards all the simple MOV A B instructions
 * to Bmemcpy arguments, useful when we need to merge `Bmemcpy`s
 * N.B.: this needs ssa-like register renamed BB blocks *)
let forward_moves_bmemcpy ib live_regs_exit =
  (* first pass consists in:
   * - keep track of simple MOV A B instructions in `regmap`
   * - keep track of `Bmemcpy` insts that use register B 
   *   for a further removal (see `second_pass`) in `to_remove` *)
  let rec first_pass (regmap, to_remove) = function
    | Bseq (ib1, ib2) -> first_pass (first_pass (regmap, to_remove) ib1) ib2
    | Bop (Omove, [rsrc], rdst, _) ->
        let rsrc' =
          match IM.find_opt (P.to_int rsrc) regmap with
          | Some rsrc' -> rsrc' | None -> (P.to_int rsrc) in
        IM.add (P.to_int rdst) rsrc' regmap, to_remove
    | Bmemcpy (_, args, _) ->
        let retr to_remove rdst =
          if Regset.mem (P.of_int rdst) live_regs_exit then to_remove else
          match IM.find_opt rdst regmap with
          | Some rsrc -> IS.add rdst to_remove
          | None -> to_remove in
        let process_barg to_remove = function
          | ABA rdst | ABA_indexed (rdst, _) ->
              retr to_remove (P.to_int rdst)
          | _ -> to_remove in
        regmap, List.fold_left process_barg to_remove args
    | _ -> regmap, to_remove in
  let regmap, to_remove = first_pass (IM.empty, IS.empty) ib in
  IM.iter (debug "regmap.(%d): %d\n") regmap;
  IS.iter (fun rdst -> debug "to_remove: %d\n" rdst) to_remove;
  (* the second pass consists in removing all occurences of
   * simpl MOVs found in `to_remove` and to map the corresponding
   * register to `Bmemcpy` arguments *)
  let rec second_pass = function
    | Bseq (Bop (Omove, [rsrc], rdst, iinfo), ib2)
      when IS.mem (P.to_int rdst) to_remove ->
        second_pass ib2
    | Bseq (ib1, ib2) -> Bseq (second_pass ib1, second_pass ib2)
    | Bmemcpy (chk, args, iinfo) ->
        let repl rdst =
          let rdst' = P.to_int rdst in
          if IS.mem rdst' to_remove
          then P.of_int (IM.find rdst' regmap) else rdst in
        let change_arg = function
          | ABA rdst -> ABA (repl rdst)
          | ABA_indexed (rdst, ofs) -> ABA_indexed (repl rdst, ofs)
          | e -> e in
        Bmemcpy (chk, List.map change_arg args, iinfo)
    | e -> e in
  second_pass ib

let set_memcpy_merge mrg iinfo =
  { addr_aval = iinfo.addr_aval; istore_num = iinfo.istore_num;
    inst_promotion = iinfo.inst_promotion; meminv_annot = iinfo.meminv_annot;
    memcpy_saval = iinfo.memcpy_saval; memcpy_merge = mrg;
    memcpy_balp = iinfo.memcpy_balp; iinfo_shadow = iinfo.iinfo_shadow }

let memcpy_fuse seqa live_regs_entry typing va refcount =
  None
