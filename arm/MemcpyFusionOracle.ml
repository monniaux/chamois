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
    al: int; bal: (int * int) option; iinfo: inst_info }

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
    | Bseq (Bop (Omove, [rsrc], rdst, iinfo), ib2)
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

let set_memcpy_merge mrg iinfo =
  { addr_aval = iinfo.addr_aval; istore_num = iinfo.istore_num;
    inst_promotion = iinfo.inst_promotion; meminv_annot = iinfo.meminv_annot;
    memcpy_saval = iinfo.memcpy_saval; memcpy_merge = mrg;
    memcpy_balp = iinfo.memcpy_balp; iinfo_shadow = iinfo.iinfo_shadow }

let _set_memcpy_balp balp iinfo =
  { addr_aval = iinfo.addr_aval; istore_num = iinfo.istore_num;
    inst_promotion = iinfo.inst_promotion; meminv_annot = iinfo.meminv_annot;
    memcpy_saval = iinfo.memcpy_saval; memcpy_merge = iinfo.memcpy_merge;
    memcpy_balp = balp; iinfo_shadow = iinfo.iinfo_shadow }

let memcpy_fuse seqa live_regs_entry typing va refcount =
  let opweights = OpWeights.get_opweights () in
  let nr_instructions = Array.length seqa in
  if nr_instructions <= 1 then None else
  let problem = define_problem opweights live_regs_entry typing va (Some refcount) seqa Default in
  let predecessors = get_predecessors problem in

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
  let merge_insts cpy_insts ready bseq =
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
              set_memcpy_merge [ margs ] iinfo
            else iinfo in
          let bal = Option.map (fun (a, b) -> (z2int a, z2int b)) chk.cpy_bal in
          { ids = [ id ];
            range_s = (fst src_info, fst src_info + (p2int chk.cpy_sz));
            range_d = (fst dst_info, fst dst_info + (p2int chk.cpy_sz));
            addr_s = snd src_info; addr_d = snd dst_info;
            al = z2int chk.cpy_al; bal = bal; iinfo = iinfo' }
      | _ -> failwith "ib_to_info: given ib was not a Bmemcpy!" in
    let info_to_ib info =
      (* source and destination ranges must have the same length *)
      assert (snd info.range_s - fst info.range_s = snd info.range_d - fst info.range_d);
      (* range is not of length 0 *)
      assert (fst info.range_s <> snd info.range_s);
      let bal' = Option.map (fun (a, b) -> (int2z a, int2z b)) info.bal in
      let chk = { cpy_mode = None; cpy_sz = int2p (snd info.range_s - fst info.range_s);
                  cpy_al = int2z info.al; cpy_bal = bal' } in
      let dst = info_abarg (fst info.range_d) info.addr_d
      and src = info_abarg (fst info.range_s) info.addr_s in
      (* if no merge happened, do not give merge info *)
      let iinfo' =
        if List.length info.iinfo.memcpy_merge = 1 then
          set_memcpy_merge [] info.iinfo
        else info.iinfo in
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
        let sz' = snd i2'.range_s - fst i1'.range_s in
        let al' = Int.shift_left 1 (nat2int Integers.(al_Z (al_Z (int2nat 3) (int2z i1.al)) (int2z sz'))) in
        let bal', iinfo' = i1.bal, i1.iinfo in (* TODO: realignment *)
        let iinfo' =
          set_memcpy_merge merge' iinfo' |>
          BTL.set_memcpy_avals i1'.iinfo.addr_aval i1'.iinfo.memcpy_saval in
        Some { ids = i1'.ids @ i2'.ids;
          range_s = (fst i1'.range_s, snd i2'.range_s);
          range_d = (fst i1'.range_d, snd i2'.range_d);
          addr_s = i1.addr_s; addr_d = i1.addr_d;
          al = al'; bal = bal'; iinfo = iinfo' }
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
    cpy_insts', ready, (info_to_ib rinst) :: bseq in

  let sched ready =
    let rec sched_loop ready cpy_insts bseq =
      if ready = IS.empty then
        if cpy_insts = IS.empty then bseq
        else 
          (IS.iter (debug "cpy_insts contains %d\n") cpy_insts;
           let cpy_insts', ready, bseq = merge_insts cpy_insts ready bseq in
           sched_loop ready cpy_insts' bseq)
      else
      let i = IS.choose ready in
      if is_cpy_inst (fst seqa.(i)) then
        (debug "found cpy inst: placing in cpy_insts...\n";
         sched_loop (IS.remove i ready) (IS.add i cpy_insts) bseq)
      else
        sched_loop (schedule_instruction i ready predecessors) cpy_insts (fst (seqa.(i)) :: bseq) in
    List.rev (sched_loop ready IS.empty []) in

  (* reschedule back to normal *)
  let bseq_fused = sched ready in
  let seqa = Array.(map (fun (i1, rs) ->
      let lm = List.find_opt (fun i2 -> get_inum (i1, ()) = get_inum (i2, ())) bseq_fused in
      Option.map (fun e -> (e, rs)) lm)
    seqa |> to_list |> List.filter_map Fun.id |> of_list) in

  let nr_instructions = Array.length seqa in
  if nr_instructions <= 1 then None else
  let problem = define_problem opweights live_regs_entry typing va (Some refcount) seqa Default in
  let predecessors = get_predecessors problem in

  let ready = snd @@ Array.fold_left (fun (i, ready) preds ->
      i + 1, if i < nr_instructions && preds = []
        then IS.add i ready else ready)
    (0, IS.empty) predecessors in

  IS.iter (fun i -> debug "post-fusion ready contains: %d\n" i) ready;

  let sched ready =
    let rec sched_loop ready bseq =
      if ready = IS.empty then bseq else
      let i = IS.choose ready in
      sched_loop (schedule_instruction i ready predecessors) (fst (seqa.(i)) :: bseq) in
    List.rev (sched_loop ready []) in

  Some (sched ready)
