(* TODO: predicted_successor_memcpy *)
open AST
open RTL
open BTL
open BTLtypes
open PrintBTL
open BTLcommonaux
open RTLcommonaux
open Maps
open Registers
open DebugPrint
open RTLtoBTLaux

let rec params_of_sbarg = function
  | SBA r -> [r]
  | SBA_addptr (sba1, sba2) -> List.append (params_of_sbarg sba1) (params_of_sbarg sba2)
  | _ -> []

let translate_inst code (iinfo : BTL.inst_info_shadow) inst is_final
    split_critical_edges join_points =
  let iinfo = BTL.make_def_inst_info iinfo in
  let osucc = ref None in
  let btli =
    match inst with
    | Inop s | Iassert (_, _, s) ->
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
    | Ibuiltin (ef, lr, rd, s) ->
        (match ef with
         | EF_memcpy (sz, al) ->
             osucc := Some s;
             Bmemcpy (sz, al, List.map (fun x -> Option.get (to_sbarg x)) lr, iinfo)
         | _ -> BF (Bbuiltin (ef, lr, rd, s), iinfo))
    | Icond (cond, lr, ifso, ifnot, info) ->
        osucc := Some ifnot;
        iinfo.iinfo_shadow.opt_info <- info;
        Bcond (cond, lr, BF (Bgoto ifso, def_iinfo ()), Bnop None, iinfo)
    | Ijumptable (arg, tbl) -> BF (Bjumptable (arg, tbl), iinfo)
    | Ireturn oreg -> BF (Breturn oreg, iinfo)
  in
  if is_final then
    encaps_final code btli !osucc split_critical_edges join_points
  else btli

let predicted_successor = function
  | Inop n | Iop (_, _, _, n) | Iload (_, _, _, _, _, n) | Istore (_, _, _, _, n) | Iassert (_, _, n)
  | Ibuiltin (EF_memcpy _, _, _, n)
    ->
      Some n
  | Icall (_, _, _, _, n) | Ibuiltin (_, _, _, n) -> None
  | Icond (_, _, n1, n2, p) -> (
      match p with Some true -> Some n1 | Some false -> Some n2 | None -> None)
  | Ijumptable _ | Itailcall _ | Ireturn _ -> None

let translate_function code entry join_points mk_basicblocks
    split_critical_edges =
  let clen = List.length (PTree.elements code) in
  let reached = Bitv.create clen false
  and btl_code = ref PTree.empty
  and dm = ref PTree.empty in
  let rec build_btl_tree e =
    if Bitv.get reached (p2id e) then ()
    else (
      Bitv.set reached (p2id e) true;
      let next_nodes = ref [] in
      let rec build_btl_block n =
        let end_block inst iinfo succs =
          next_nodes := succs @ !next_nodes;
          translate_inst btl_code iinfo inst true split_critical_edges
            join_points
        in
        let inst = get_some @@ PTree.get n code in
        let psucc = predicted_successor inst in
        let iinfo = mk_iinfo_shadow (p2i n) None in
        let succ = no_join_point_successor join_points psucc in
        match succ with
        | Some s -> (
            match inst with
            | Icond (cond, lr, ifso, ifnot, info) ->
                if mk_basicblocks
                then end_block inst iinfo [ ifso; ifnot ]
                else (
                  (* Some BTL superblocks passes expect all predicted
                     branches (-fpredict) to be oriented in the same direction;
                     such that the predicted branch is the else branch (fallthrough).
                     The below assertion ensures this constraint. *)
                  assert (s = ifnot);
                  next_nodes :=
                    !next_nodes @ non_predicted_successors inst psucc;
                  Bseq
                    ( translate_inst btl_code iinfo inst false
                        split_critical_edges join_points,
                      build_btl_block s ))
            | _ ->
                Bseq
                  ( translate_inst btl_code iinfo inst false
                      split_critical_edges join_points,
                    build_btl_block s ))
        | None -> end_block inst iinfo (successors_instr inst)
      in
      let ib = build_btl_block e and rempty = Regset.empty in
      let ibf = mk_binfo (p2i e) rempty rempty [] [] |> mk_ibinfo ib in
      btl_code := PTree.set e ibf !btl_code;
      dm := PTree.set e e !dm;
      List.iter build_btl_tree !next_nodes)
  in
  build_btl_tree entry;
  let new_entry =
    make_synth_node btl_code split_critical_edges join_points entry
  in
  (!btl_code, new_entry, !dm)

(** Main translation function, that can either build basic-blocks or
 superblocks, and that can optionnaly insert synthetic nodes *)
let rtl2btl (f : RTL.coq_function) =
  let rtl = f.RTL.fn_code and entry_rtl = f.fn_entrypoint in
  let join_points = get_join_points rtl entry_rtl
  and typing = get_ok "RTLtoBTLaux.rtl2btl" (RTLtyping.type_function f) in
  find_last_node (PTree.elements rtl);
  let btl_trans, entry_trans, dm_trans =
    translate_function rtl entry_rtl join_points true false
  in
  let (btl_ren, entry_ren), dm_ren =
    BTL_Renumber.renumber btl_trans entry_trans
  in
  (*debug_flag := true;*)
  debug "Entry trans %d\n" (p2i entry_trans);
  debug "Entry ren %d\n" (p2i entry_ren);
  debug "RTL Code: ";
  print_code rtl;
  debug "BTL Code:\n";
  print_btl_code stderr btl_ren;
  debug "Dupmap trans:\n";
  print_ptree print_pint dm_trans;
  debug "Dupmap ren:\n";
  print_ptree print_pint dm_ren;
  let dm_merge =
    PTree.fold
      (fun nm old_pos new_pos ->
        match PTree.get old_pos dm_trans with
        | Some n -> PTree.set new_pos n nm
        | None -> nm)
      dm_ren PTree.empty
  in
  debug "Dupmap merge:\n";
  print_ptree print_pint dm_ren;
  debug "\n";
  (*debug_flag := false;*)
  (((btl_ren, entry_ren), mk_finfo typing true), dm_merge)
