open Maps
open BTL
open RTL
open Camlcoq
open RTLcommonaux
open DebugPrint
open PrintBTL
open BTLcommonaux
open BTLtypes
open BTL_Renumber

let translate_function btl entry =
  let rtl_code = ref PTree.empty
  and get_inumb iinfo = P.of_int iinfo.inumb
  and get_inumb_follow_pos ib = P.of_int (get_inumb_follow btl ib)
  and get_inumb_follow_pos_succ s = P.of_int (get_inumb_follow_succ btl s) in
  let rec translate_btl_block ib k = (* il y a un cas particulier pour les gotos *)
    debug "Entering translate_btl_block...\n";
    print_btl_inst stderr ib;
    let rtli =
      match ib with
      | Bcond (cond, lr, BF (Bgoto s1, _), Bnop None, iinfo) ->
          Some
            ( Icond
                (cond, lr, s1, get_inumb_follow_pos (get_some k), iinfo.opt_info),
              get_inumb iinfo )
      | Bcond (_, _, _, _, _) ->
          failwith "translate_function: unsupported Bcond"
      | Bseq (ib1, ib2) ->
          translate_btl_block ib1 (Some ib2);
          translate_btl_block ib2 None;
          None
      | Bnop (Some iinfo) ->
          Some (Inop (get_inumb_follow_pos (get_some k)), get_inumb iinfo)
      | Bnop None ->
          failwith
            "translate_function: Bnop None can only be in the right child of \
             Bcond"
      | Bop (op, lr, rd, iinfo) ->
          Some
            ( Iop (op, lr, rd, get_inumb_follow_pos (get_some k)),
              get_inumb iinfo )
      | Bload (trap, chk, addr, lr, rd, iinfo) ->
          Some
            ( Iload (trap, chk, addr, lr, rd, get_inumb_follow_pos (get_some k)),
              get_inumb iinfo )
      | Bstore (chk, addr, lr, src, iinfo) ->
          Some
            ( Istore (chk, addr, lr, src, get_inumb_follow_pos (get_some k)),
              get_inumb iinfo )
      | BF (Bcall (sign, fn, lr, rd, s), iinfo) ->
          Some
            ( Icall (sign, fn, lr, rd, get_inumb_follow_pos_succ s),
              get_inumb iinfo )
      | BF (Btailcall (sign, fn, lr), iinfo) ->
          Some (Itailcall (sign, fn, lr), get_inumb iinfo)
      | BF (Bbuiltin (ef, lr, rd, s), iinfo) ->
          Some
            (Ibuiltin (ef, lr, rd, get_inumb_follow_pos_succ s), get_inumb iinfo)
      | BF (Bjumptable (arg, tbl), iinfo) ->
          let trtbl = List.map get_inumb_follow_pos_succ tbl in
          Some (Ijumptable (arg, trtbl), get_inumb iinfo)
      | BF (Breturn oreg, iinfo) -> Some (Ireturn oreg, get_inumb iinfo)
      | BF (Bgoto s, iinfo) -> None
    in
    match rtli with
    | Some (inst, inumb) -> rtl_code := PTree.set inumb inst !rtl_code
    | None -> ()
  in
  List.iter
    (fun (n, ibf) ->
      ibf.binfo.visited <- true;
      let ib = ibf.entry in
      translate_btl_block ib None)
    (PTree.elements btl);
  !rtl_code

let btl2rtl (f : BTL.coq_function) =
  let btl = f.fn_code in
  let entry = f.fn_entrypoint in
  (*debug_flag := true;*)
  debug "Original BTL Code:\n";
  print_btl_code stderr btl;
  let ((btl', new_entry), dm) = renumber btl entry in
  let rtl = translate_function btl' new_entry in
  (*debug "Entry %d\n" (p2i new_entry);*)
  debug "Ordered BTL Code:\n";
  print_btl_code stderr btl;
  debug "RTL Code: ";
  print_code rtl;
  debug "Dupmap:\n";
  print_ptree print_pint dm;
  debug "\n";
  (*debug_flag := false;*)
  ((rtl, entry), dm)
