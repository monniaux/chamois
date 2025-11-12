open DebugPrint
open PrepassSchedulingOracle
open InstructionScheduler
open BTL
open Op
open AST
open Registers
open Datatypes

module IS = Set.Make(Int)
module IM = Map.Make (Int)

let p2int = Camlcoq.P.to_int
let int2p = Camlcoq.P.of_int
let z2int = Camlcoq.Z.to_int
let int2z = Camlcoq.Z.of_sint
let nat2int = Camlcoq.Nat.to_int
let int2nat = Camlcoq.Nat.of_int

type cpy_merge_addressing = CpyReg of int | CpyStk
type cpy_merge_info =
  { ids: int list; range_s: int * int; range_d: int * int;
    addr_s: cpy_merge_addressing; addr_d: cpy_merge_addressing;
    al: int; bal: (int * int) option; balp: int option; iinfo: inst_info }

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
        (* removing writes after read from regmap *)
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
  let change_arg rdst =
    let rdst' = p2int rdst in
    if IS.mem rdst' to_remove
    then int2p (IM.find rdst' regmap) else rdst in
  let change_abarg = function
    | ABA rdst -> ABA (change_arg rdst)
    | ABA_indexed (rdst, ofs) -> ABA_indexed (change_arg rdst, ofs)
    | e -> e in
  let change_fun = function Coq_inl r -> Coq_inl (change_arg r) | e -> e in
  (* the second pass consists in removing all occurences of
   * simpl MOVs found in `to_remove` and to map the corresponding
   * register to `Bmemcpy` arguments *)
  let rec second_pass = function
    | Bseq (Bop (Omove, _, rdst, _), ib2)
      when IS.mem (p2int rdst) to_remove ->
        second_pass ib2
    | Bop (o, l, d, i) -> Bop (o, List.map change_arg l, d, i)
    | Bload (t, c, a, l, r, i) -> Bload (t, c, a, List.map change_arg l, r, i)
    | Bstore (c, a, l, s, i) -> Bstore (c, a, List.map change_arg l, s, i)
    | Bseq (a, b) -> Bseq (second_pass a, second_pass b)
    | Bmemcpy (c, a, i) -> Bmemcpy (c, List.map change_abarg a, i)
    | Bcond (c, l, o, t, i) -> Bcond (c, List.map change_arg l, o, t, i)
    | BF (Bcall (s, f, l, r, c), i) -> BF (Bcall (s, change_fun f, List.map change_arg l, r, c), i)
    | BF (Btailcall (s, f, l), i) -> BF (Btailcall (s, change_fun f, List.map change_arg l), i)
    | e -> e in
  second_pass ib

let memcpy_fuse seqa live_regs_entry typing va refcount =
  let opweights = OpWeights.get_opweights () in
  let nr_instructions = Array.length seqa in
  if nr_instructions <= 1 then None else
  let problem = define_problem opweights live_regs_entry typing va (Some refcount) seqa Default in
  let predecessors = get_predecessors problem in
  let predecessors' = Array.copy predecessors in (* copy used later *)

  debug "\npredecessors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) ->
      debug " (%d, %d)" i l) l;
    debug "\n") predecessors;
  
  let ready = snd @@ Array.fold_left (fun (i, ready) preds ->
      i + 1, if i < nr_instructions && preds = []
        then IS.add i ready else ready)
    (0, IS.empty) predecessors in

  IS.iter (fun i -> debug "ready contains: %d\n" i) ready;

  let is_cpy_inst = function Bmemcpy _ -> true | _ -> false in

  (* this function updates predecessors as a side effect *)
  let schedule_instruction i ready predecessors =
    debug "scheduling %d\n" i;
    let new_r = snd @@ Array.fold_left (fun (j, s) l ->
        j + 1, if l = [] then s else
        (predecessors.(j) <- List.filter (fun (e, _) -> e <> i) l;
         if predecessors.(j) = [] then IS.add j s else s))
      (0, IS.empty) predecessors in
    IS.(remove i (union ready new_r)) in

  (* a greedy algorithm seems to works because of the dependency graph *)
  let merge_insts cpy_insts ready merge_hist =
    (* conversion functions *)
    let abarg_info = function
      | ABA r ->  (0, CpyReg (p2int r))
      | ABA_indexed (r, i) -> (z2int i, CpyReg (p2int r))
      | ABA_addrstack i -> (z2int i, CpyStk) in
    let info_abarg i = function
      | CpyReg r when i = 0 -> ABA (int2p r)
      | CpyReg r -> ABA_indexed (int2p r, int2z i)
      | CpyStk -> ABA_addrstack (int2z i) in
    let ib_to_info id = function
      | Bmemcpy (chk, dst :: src :: [], iinfo) ->
          let dst_info = abarg_info dst and src_info = abarg_info src in
          let addrd = addr_of_abarg dst and addrs = addr_of_abarg src in
          let iinfo' =
            (* if empty, we fill the memcpy_merge field here *)
            if iinfo.memcpy_merge = []
            then
              let margs =
                { mcpy_chk = chk; mcpy_daddr = fst addrd; mcpy_dargs = snd addrd;
                  mcpy_saddr = fst addrs; mcpy_sargs = snd addrs;
                  mcpy_info = memcpy_info_of_iinfo iinfo } in
              { iinfo with memcpy_merge = [ margs ] }
            else iinfo in
          let bal = Option.map (fun (a, b) -> (z2int a, z2int b)) chk.cpy_bal in
          { ids = [ id ];
            range_s = (fst src_info, fst src_info + (p2int chk.cpy_sz));
            range_d = (fst dst_info, fst dst_info + (p2int chk.cpy_sz));
            addr_s = snd src_info; addr_d = snd dst_info;
            al = z2int chk.cpy_al; bal = bal; balp = None; iinfo = iinfo' }
      | _ -> failwith "ib_to_info: given ib was not a Bmemcpy!" in
    let info_to_ib info =
      (* source and destination ranges must have the same length *)
      assert (snd info.range_s - fst info.range_s = snd info.range_d - fst info.range_d);
      (* range is not of length 0 *)
      assert (fst info.range_s <> snd info.range_s);
      (* TODO: compute bal and balp correctly *)
      let bal' = if List.length info.ids = 1 then info.bal else None in
      let bal' = Option.map (fun (a, b) -> int2z a, int2z b) bal' in
      let chk = { cpy_mode = None; cpy_sz = int2p (snd info.range_s - fst info.range_s);
                  cpy_al = int2z info.al; cpy_bal = bal' } in
      let dst = info_abarg (fst info.range_d) info.addr_d
      and src = info_abarg (fst info.range_s) info.addr_s in
      (* if no merge happened, do not give merge info *)
      let iinfo' =
        if List.length info.iinfo.memcpy_merge = 1 then
          { info.iinfo with memcpy_merge = [] }
        else info.iinfo in
      let iinfo' =
        match info.balp with
        | Some i -> { iinfo' with memcpy_balp = (int2nat i) }
        | _ -> iinfo' in
      Bmemcpy (chk, dst :: src :: [], iinfo') in

    (* overlapping & merge condition functions *)
    let aside_ranges r1 r2 a1 a2 =
      snd r1 = fst r2 && fst r1 < snd r2 && a1 = a2 in
    let can_merge_src_dst_forw i1 i2 =
      aside_ranges i1.range_s i2.range_s i1.addr_s i2.addr_s &&
      aside_ranges i1.range_d i2.range_d i1.addr_d i2.addr_d in
    let can_merge_src_dst i1 i2 =
      if can_merge_src_dst_forw i1 i2 then Some (i1, i2) else
      if can_merge_src_dst_forw i2 i1 then Some (i2, i1)
      else None in
    let merge_infos i1 i2 =
      match can_merge_src_dst i1 i2 with
      | Some (i1', i2') ->
        let merge' = i1'.iinfo.memcpy_merge @ i2'.iinfo.memcpy_merge in
        let ids' = i1'.ids @ i2'.ids in
        let sz' = snd i2'.range_s - fst i1'.range_s in
        let al' = Int.shift_left 1 (nat2int Integers.(al_Z (al_Z (int2nat 3) (int2z i1.al)) (int2z sz'))) in
        let bal', iinfo' = i1.bal, i1.iinfo in (* TODO: realignment *)
        let iinfo' =
          { iinfo' with memcpy_merge = merge' } |>
          BTL.set_memcpy_avals i1'.iinfo.addr_aval i1'.iinfo.memcpy_saval in
        Some { ids = ids';
          range_s = (fst i1'.range_s, snd i2'.range_s);
          range_d = (fst i1'.range_d, snd i2'.range_d);
          addr_s = i1.addr_s; addr_d = i1.addr_d;
          al = al'; bal = bal'; balp = i1.balp; iinfo = iinfo' }
      | _ -> None in
    let rec try_merge_inst = function
      | i1 :: i2 :: l ->
          (match merge_infos i1 i2 with
           | Some i' -> try_merge_inst (i' :: l)
           | None -> try_merge_inst (i1 :: l))
      | i :: [] -> i
      | _ -> failwith "try_merge_inst: empty list was given" in

    let cpy_list = List.map (fun i -> ib_to_info i (fst seqa.(i))) (IS.elements cpy_insts) in
    let rinst = try_merge_inst cpy_list in

    let ready = List.fold_left (fun s i ->
        IS.union (schedule_instruction i ready predecessors) s)
      ready rinst.ids in
    let cpy_insts' = IS.(diff cpy_insts (of_list rinst.ids)) in
    cpy_insts', ready, (info_to_ib rinst), IM.add (List.hd rinst.ids) rinst.ids merge_hist in

  let sched ready =
    let rec sched_loop ready cpy_insts merge_hist =
      if ready = IS.empty then
        if cpy_insts = IS.empty then ([], merge_hist)
        else 
          (IS.iter (debug "cpy_insts contains %d\n") cpy_insts;
           let cpy_insts', ready', ib', merge_hist' = merge_insts cpy_insts ready merge_hist in
           let bseq, merge_hist'' = sched_loop ready' cpy_insts' merge_hist' in
           ib' :: bseq, merge_hist'')
      else
      let i = IS.choose ready in
      if is_cpy_inst (fst seqa.(i)) then
        (debug "found cpy inst: placing in cpy_insts...\n";
         sched_loop (IS.remove i ready) (IS.add i cpy_insts) merge_hist)
      else
        let bseq, merge_hist' = sched_loop (schedule_instruction i ready predecessors) cpy_insts merge_hist in
        fst (seqa.(i)) :: bseq, merge_hist' in
    sched_loop ready IS.empty in

  let bseq_fused, merge_hist = sched ready IM.empty in

  let o_cpy = Array.fold_left (fun a (inst, _) -> if is_cpy_inst inst then a + 1 else a) 0 seqa in
  let m_cpy = List.fold_left (fun a inst -> if is_cpy_inst inst then a + 1 else a) 0 bseq_fused in
  debug "[FUSE] memcpy in original block: %d\n" o_cpy;
  debug "[FUSE] memcpy in transf.  block: %d\n" m_cpy;

  (* reschedule back to normal, Bnop None is a subtitute that must be removed later *)
  let seqa = Array.map (fun (i1, rs) ->
      ((match List.find_opt (fun i2 -> get_inum (i1, ()) = get_inum (i2, ())) bseq_fused with
        | Some i -> i
        | None -> Bnop None), rs)) seqa in

  (* adding dependencies from merge history *)
  IM.iter (fun i l ->
    let n_deps = List.fold_left (fun l j -> l @ predecessors'.(j)) [] l in
    predecessors'.(i) <- n_deps) merge_hist;

  let ready = snd @@ Array.fold_left (fun (i, ready) preds ->
      i + 1, if i < nr_instructions && preds = []
        then IS.add i ready else ready)
    (0, IS.empty) predecessors' in

  IS.iter (fun i -> debug "post-fusion ready contains: %d\n" i) ready;

  let rec sched ready =
    if ready = IS.empty then [] else
    let i = IS.choose ready in
    match fst seqa.(i) with
    | Bnop None -> sched (schedule_instruction i ready predecessors')
    | inst -> inst :: sched (schedule_instruction i ready predecessors') in

  Some (sched ready)
