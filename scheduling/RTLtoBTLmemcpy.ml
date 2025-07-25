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
open Op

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
         | EF_memcpy Some chk ->
             osucc := Some s;
             Bmemcpy (chk, List.map (fun x -> Option.get (to_abarg x)) lr, iinfo)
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

let translate_function rtl entry join_points =
  let clen = List.length (PTree.elements rtl) in
  let reached = Bitv.create clen false in
  (* builds btl map & dup map *)
  let rec build_btl_tree btl pc =
    if Bitv.get reached (p2id pc) then btl
    else begin
      Bitv.set reached (p2id pc) true;
      let next_nodes = ref [] in
      let rec build_btl_block btl pci =
        let inst = get_some @@ PTree.get pci rtl in
        let iinfo = BTL.make_def_inst_info @@ mk_iinfo_shadow (p2i pci) None in
        let next_inst ib1 s =
          let (ib2, btl') = build_btl_block btl s in
          (Bseq (ib1, ib2), btl') in
        let end_block ib inst =
          next_nodes := successors_instr inst @ !next_nodes;
          (ib, btl) in
        (* translating instruction here *)
        match inst with
        | Inop s | Iassert (_, _, s) ->
            next_inst (Bnop (Some iinfo)) s
        | Iop (op, lr, rd, s) ->
            next_inst (Bop (op, lr, rd, iinfo)) s
        | Iload (trap, chk, addr, lr, rd, s) ->
            next_inst (Bload (trap, chk, addr, lr, rd, iinfo)) s
        | Istore (chk, addr, lr, src, s) ->
            next_inst (Bstore (chk, addr, lr, src, iinfo)) s
        | Icall (sign, fn, lr, rd, s) ->
            end_block (BF (Bcall (sign, fn, lr, rd, s), iinfo)) inst
        | Itailcall (sign, fn, lr) ->
            end_block (BF (Btailcall (sign, fn, lr), iinfo)) inst
        (* place memcpy inst. in a separate node *)
        | Ibuiltin (EF_memcpy Some chk, lr, rd, s) ->
            next_nodes := successors_instr inst @ !next_nodes;
            let nib = Bseq (Bmemcpy (chk, List.map (fun x -> Option.get (to_abarg x)) lr, iinfo),
                            BF (Bgoto s, def_iinfo ()))in
            let nibf = mk_binfo (p2i pci) Regset.empty Regset.empty [] [] |> mk_ibinfo nib in
            (BF (Bgoto pci, def_iinfo ()), PTree.set pci nibf btl)
        | Ibuiltin (ef, lr, rd, s) ->
            end_block (BF (Bbuiltin (ef, lr, rd, s), iinfo)) inst
        | Icond (cond, lr, ifso, ifnot, info) ->
            end_block (Bseq (Bcond (cond, lr, BF (Bgoto ifso, def_iinfo ()), Bnop None, iinfo),
                             BF (Bgoto ifnot, def_iinfo ()))) inst
        | Ijumptable (arg, tbl) ->
            end_block (BF (Bjumptable (arg, tbl), iinfo)) inst
        | Ireturn oreg ->
            end_block (BF (Breturn oreg, iinfo)) inst in
      let ib, btl' = build_btl_block btl pc in
      let ibf = mk_binfo (p2i pc) Regset.empty Regset.empty [] [] |> mk_ibinfo ib in
      let btl' = PTree.set pc ibf btl' in
      List.fold_left build_btl_tree btl' !next_nodes end in
  let btl' = build_btl_tree PTree.empty entry in
  (btl', List.fold_left (fun dm (pc, _) -> PTree.set pc pc dm) PTree.empty (PTree.elements btl'))

(** Main translation function, that can either build basic-blocks or
 superblocks, and that can optionnaly insert synthetic nodes *)
let rtl2btl (f : RTL.coq_function) =
  let rtl = f.RTL.fn_code and entry_rtl = f.fn_entrypoint in
  let join_points = get_join_points rtl entry_rtl
  and typing = get_ok "RTLtoBTLaux.rtl2btl" (RTLtyping.type_function f) in
  find_last_node (PTree.elements rtl);
  let btl_trans, dm_trans = translate_function rtl entry_rtl join_points
  in
  let (btl_ren, entry_ren), dm_ren =
    BTL_Renumber.renumber btl_trans entry_rtl
  in
  (*debug_flag := true;*)
  debug "Entry ren %d\n" (p2i entry_ren);
  debug "RTL Code: ";
  print_code rtl;
  debug "\nBTL Code:\n";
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
