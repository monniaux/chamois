open DebugPrint
open BTL
open Op
open Registers

module IS = Set.Make(Int)
module IM = Map.Make (Int)

let p2int = Camlcoq.P.to_int
let int2p = Camlcoq.P.of_int

let forward_moves_bmemcpy ib live_regs_exit =
  (* first pass consists in:
   * - keep track of simple MOV A B instructions in `regmap`
   * - keep track of `Bmemcpy` insts that use register B 
   *   for a further removal (see `second_pass`) in `to_remove` *)
  let rec first_pass (regmap, to_remove) = function
    | Bseq (ib1, ib2) -> first_pass (first_pass (regmap, to_remove) ib1) ib2
    | Bop (Omove, [rsrc], rdst, _) ->
        let rsrc' =
          match IM.find_opt (p2int rsrc) regmap with
          | Some rsrc' -> rsrc' | None -> (p2int rsrc) in
        IM.add (p2int rdst) rsrc' regmap, to_remove
    | Bop (_, _, rd, _) | Bload (_, _, _, _, rd, _) ->
        let dsts =
            IM.fold (fun dst src dsts ->
              if src = (p2int rd) then IS.add dst dsts else dsts)
          regmap IS.empty in
        IM.filter (fun e _ -> not (IS.mem e dsts)) regmap, IS.diff to_remove dsts
    | Bmemcpy (_, args, _) ->
        let retr to_remove rdst =
          if Regset.mem (int2p rdst) live_regs_exit then to_remove else
          match IM.find_opt rdst regmap with
          | Some rsrc -> IS.add rdst to_remove
          | None -> to_remove in
        let process_barg to_remove = function
          | ABA rdst | ABA_indexed (rdst, _) ->
              retr to_remove (p2int rdst)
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
      when IS.mem (p2int rdst) to_remove ->
        second_pass ib2
    | Bseq (ib1, ib2) -> Bseq (second_pass ib1, second_pass ib2)
    | Bmemcpy (chk, args, iinfo) ->
        let repl rdst =
          let rdst' = p2int rdst in
          if IS.mem rdst' to_remove
          then int2p (IM.find rdst' regmap) else rdst in
        let change_arg = function
          | ABA rdst -> ABA (repl rdst)
          | ABA_indexed (rdst, ofs) -> ABA_indexed (repl rdst, ofs)
          | e -> e in
        Bmemcpy (chk, List.map change_arg args, iinfo)
    | e -> e in
  second_pass ib

let memcpy_fuse seqa live_regs_entry typing va refcount =
  None
