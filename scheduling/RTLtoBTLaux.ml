open Maps
open RTL
open BTL
open PrintBTL
open RTLcommonaux
open DebugPrint
open BTLtypes
open BTLcommonaux
open Registers
open Lattice
open Kildall

(* adapted from Linearizeaux.get_join_points *)
let get_join_points code entry =
  let len = List.length (PTree.elements code) in
  let reached = Bitv.create len false in
  let reached_twice = Bitv.create len false in
  let rec traverse pc =
    let ipc = p2id pc in
    if Bitv.get reached ipc then (
      if not (Bitv.get reached_twice ipc) then Bitv.set reached_twice ipc true)
    else (
      Bitv.set reached ipc true;
      traverse_succs (successors_instr @@ get_some @@ PTree.get pc code))
  and traverse_succs = function
    | [] -> ()
    | [ pc ] -> traverse pc
    | pc :: l ->
        traverse pc;
        traverse_succs l
  in
  traverse entry;
  reached_twice

let transfer (f : BTL.coq_function) pc after =
  let open Liveness in
  let ibf = pget pc f.BTL.fn_code in
  let rec transfer_iblock ib after =
    match ib with
    | Bnop _ | BF (Bgoto _, _) -> after
    | Bop (_, args, res, _) ->
        if Regset.mem res after then
          reg_list_live args (Regset.remove res after)
        else after
    | Bload (_, _, _, args, res, _) ->
        if Regset.mem res after then
          reg_list_live args (Regset.remove res after)
        else after
    | Bstore (_, _, args, src, _) -> reg_list_live args (Regset.add src after)
    | Bcond (_, args, ib1, ib2, _) ->
        reg_list_live args
          (Regset.union (transfer_iblock ib1 after) (transfer_iblock ib2 after))
    | Bseq (ib1, ib2) -> transfer_iblock ib2 after |> transfer_iblock ib1
    | BF (Bcall (_, ros, args, res, _), _) ->
        reg_list_live args (reg_sum_live ros (Regset.remove res after))
    | BF (Btailcall (_, ros, args), _) ->
        reg_list_live args (reg_sum_live ros Regset.empty)
    | BF (Bbuiltin (_, args, res, _), _) ->
        reg_list_live
          (AST.params_of_builtin_args args)
          (reg_list_dead (AST.params_of_builtin_res res) after)
    | BF (Bjumptable (arg, _), _) -> Regset.add arg after
    | BF (Breturn optarg, _) -> reg_option_live optarg Regset.empty
  in
  transfer_iblock ibf.entry after

module RegsetLat = LFSet (Regset)
module DS = Backward_Dataflow_Solver (RegsetLat) (NodeSetBackward)

let analyze_liveness_btl (f : BTL.coq_function) =
  let liveouts =
    get_some @@ DS.fixpoint f.BTL.fn_code successors_block (transfer f)
  in
  PTree.map
    (fun n _ ->
      let lo = PMap.get n liveouts in
      transfer f n lo)
    f.BTL.fn_code

let get_outputs liveness n succs =
  let list_input_regs =
    List.map (fun n -> get_some @@ PTree.get n liveness) succs
  in
  List.fold_left Regset.union Regset.empty list_input_regs

let encaps_final inst osucc =
  match inst with
  | BF _ -> inst
  | _ ->
      let s = get_some @@ osucc in
      Bseq (inst, BF (Bgoto s, def_iinfo ()))

let translate_inst (iinfo : BTL.inst_info) inst is_final =
  let osucc = ref None in
  let btli =
    match inst with
    | Inop s ->
        osucc := Some s;
        Bnop (Some iinfo)
    | Iop (op, lr, rd, s) ->
        osucc := Some s;
        Bop (op, lr, rd, iinfo)
    | Iload (trap, chk, addr, lr, rd, s) ->
        osucc := Some s;
        Bload (trap, chk, addr, lr, rd, iinfo)
    | Istore (chk, addr, lr, src, s) ->
        osucc := Some s;
        Bstore (chk, addr, lr, src, iinfo)
    | Icall (sign, fn, lr, rd, s) -> BF (Bcall (sign, fn, lr, rd, s), iinfo)
    | Itailcall (sign, fn, lr) -> BF (Btailcall (sign, fn, lr), iinfo)
    | Ibuiltin (ef, lr, rd, s) -> BF (Bbuiltin (ef, lr, rd, s), iinfo)
    | Icond (cond, lr, ifso, ifnot, info) ->
        osucc := Some ifnot;
        iinfo.opt_info <- info;
        Bcond (cond, lr, BF (Bgoto ifso, def_iinfo ()), Bnop None, iinfo)
    | Ijumptable (arg, tbl) -> BF (Bjumptable (arg, tbl), iinfo)
    | Ireturn oreg -> BF (Breturn oreg, iinfo)
  in
  if is_final then encaps_final btli !osucc else btli

let no_join_point_successor join_points = function
  | Some ps -> if Bitv.get join_points (p2id ps) then None else Some ps
  | None -> None

let translate_function code entry join_points liveness mk_basicblocks =
  let clen = List.length (PTree.elements code) in
  let reached = Bitv.create clen false
  and btl_code = ref PTree.empty
  and preds = ref PTree.empty in
  let rec build_btl_tree e =
    if Bitv.get reached (p2id e) then ()
    else (
      Bitv.set reached (p2id e) true;
      let next_nodes = ref [] in
      let last_succs = ref [] in
      let rec build_btl_block n =
        let add_pred_for inst succs =
          List.iter
            (fun s ->
              let lpreds =
                match PTree.get s !preds with
                | Some lpreds -> lpreds
                | None -> []
              in
              preds := PTree.set s (e :: lpreds) !preds)
            succs
        in
        let end_block inst iinfo succs =
          next_nodes := succs @ !next_nodes;
          if mk_basicblocks then add_pred_for inst succs;
          last_succs := succs;
          translate_inst iinfo inst true
        in
        let inst = get_some @@ PTree.get n code in
        let psucc = predicted_successor inst in
        let iinfo = mk_iinfo (p2i n) None in
        let succ = no_join_point_successor join_points psucc in
        match succ with
        | Some s -> (
            match inst with
            | Icond (cond, lr, ifso, ifnot, info) ->
                if mk_basicblocks then end_block inst iinfo [ ifso; ifnot ]
                else (
                  assert (s = ifnot);
                  next_nodes :=
                    !next_nodes @ non_predicted_successors inst psucc;
                  iinfo.opt_info <- info;
                  Bseq
                    ( Bcond
                        ( cond,
                          lr,
                          BF (Bgoto ifso, def_iinfo ()),
                          Bnop None,
                          iinfo ),
                      build_btl_block s ))
            | _ -> Bseq (translate_inst iinfo inst false, build_btl_block s))
        | None -> end_block inst iinfo (successors_instr inst)
      in
      let ib = build_btl_block e
      and inputs = if mk_basicblocks then Regset.empty else pget e liveness
      and soutput =
        if mk_basicblocks then Regset.empty
        else get_outputs liveness e !last_succs
      in
      let ibf = mk_binfo (p2i e) inputs soutput !last_succs |> mk_ibinfo ib in
      btl_code := PTree.set e ibf !btl_code;
      List.iter build_btl_tree !next_nodes)
  in
  build_btl_tree entry;
  (!btl_code, !preds)

let rtl2btl (f : RTL.coq_function) =
  (* Prefered execution order :
   * 1. RTLtoBTL in basicblocks mode
   * 2. Synthetic nodes insertion
   * 3. Liveness analysis
   * 4. Superblocks contruction *)
  let code = f.RTL.fn_code and entry = f.fn_entrypoint in
  let join_points = get_join_points code entry
  (*and liveness = analyze_liveness f*)
  and typing = get_ok @@ RTLtyping.type_function f in
  let btl, preds = translate_function code entry join_points PTree.empty true in
  let dm = PTree.map (fun n i -> n) btl in
  debug "Entry %d\n" (p2i entry);
  debug "RTL Code: ";
  print_code code;
  debug "BTL Code:\n";
  print_btl_code stderr btl;
  (*debug "Dupmap:\n";*)
  (*print_ptree print_pint dm;*)
  debug "\n";
  (*debug_flag := false;*)
  (((btl, entry), mk_finfo typing PTree.empty preds), dm)
