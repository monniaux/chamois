(* TODO: predicted_successor_memcpy *)
open AST
open RTL
open BTL
open PrintBTL
open BTLcommonaux
open RTLcommonaux
open Maps
open Registers
open DebugPrint
open RTLtoBTLaux
open Op

(* This function selects BTL instructions differently from scheduling/RTLtoBTLaux.ml:translate_function.
 * It selects Bmemcpy instructions in such a way that all Bmemcpy instructions are placed alone in a block,
 * to simplify expansions through XP_Monad *)
let translate_function_separate rtl entry join_points =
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
        let end_block ib inst =
          next_nodes := successors_instr inst @ !next_nodes;
          (ib, btl) in
        let next_inst ib1 s =
          if Bitv.get join_points (p2id s) then
            (next_nodes := s :: !next_nodes;
             (Bseq (ib1, BF (Bgoto s, def_iinfo ())), btl))
          else
            let (ib2, btl') = build_btl_block btl s in
            (Bseq (ib1, ib2), btl') in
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
        | Ibuiltin (EF_memcpy Some chk, lr, _, s) ->
            next_nodes := successors_instr inst @ !next_nodes;
            let cpib = Bmemcpy (chk, List.map (fun x -> Option.get (to_abarg x)) lr, iinfo) in
            let nib =  Bseq (cpib, BF (Bgoto s, def_iinfo ())) in
            if pc <> pci then
              let nibf = mk_binfo (p2i pci) Regset.empty Regset.empty [] [] |> mk_ibinfo nib in
              (BF (Bgoto pci, def_iinfo ()), PTree.set pci nibf btl)
            else
              end_block nib inst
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

let translate_function_integrate rtl entry join_points =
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
        let end_block ib inst =
          next_nodes := successors_instr inst @ !next_nodes;
          (ib, btl) in
        let next_inst ib1 s =
          if Bitv.get join_points (p2id s) then
            (next_nodes := s :: !next_nodes;
             (Bseq (ib1, BF (Bgoto s, def_iinfo ())), btl))
          else
            let (ib2, btl') = build_btl_block btl s in
            (Bseq (ib1, ib2), btl') in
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
        | Ibuiltin (EF_memcpy Some chk, lr, _, s) ->
            next_inst (Bmemcpy (chk, List.map (fun x -> Option.get (to_abarg x)) lr, iinfo)) s
        | Icall (sign, fn, lr, rd, s) ->
            end_block (BF (Bcall (sign, fn, lr, rd, s), iinfo)) inst
        | Itailcall (sign, fn, lr) ->
            end_block (BF (Btailcall (sign, fn, lr), iinfo)) inst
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
let rtl2btl translate_function (f: RTL.coq_function) =
  let rtl = f.RTL.fn_code and entry_rtl = f.fn_entrypoint in
  let join_points = get_join_points rtl entry_rtl
  and typing = get_ok "RTLtoBTLaux.rtl2btl" (RTLtyping.type_function f) in
  find_last_node (PTree.elements rtl);
  let btl_trans, dm_trans = translate_function rtl entry_rtl join_points
  in
  let (btl_ren, entry_ren), dm_ren =
    BTL_Renumber.renumber (BTL_Renumber.regenerate_iinfos btl_trans) entry_rtl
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

let rtl2btl_separate = rtl2btl translate_function_separate

let rtl2btl_integrate = rtl2btl translate_function_integrate
