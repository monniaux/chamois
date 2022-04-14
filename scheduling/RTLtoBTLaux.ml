open Maps
open RTL
open BTL
open PrintBTL
open RTLcommonaux
open DebugPrint
open BTLtypes
open BTLcommonaux
open Registers
open BTL_Liveness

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
