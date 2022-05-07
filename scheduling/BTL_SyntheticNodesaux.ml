open Maps
open BTL
open BTLtypes
open RTLcommonaux
open BTLcommonaux

let compute_surrounding_blocks f =
  let btl = f.fn_code and preds = ref PTree.empty in
  preds := PTree.set f.fn_entrypoint [] !preds;
  List.iter
    (fun (n, ibf) ->
      let succs = successors_block ibf in
      ibf.binfo.successors <- succs;
      List.iter
        (fun s ->
          let ibf = pget s btl in
          ibf.binfo.predecessors <- n :: ibf.binfo.predecessors)
        succs)
    (PTree.elements btl)

let insert_synthetic_nodes f =
  let btl = f.fn_code and dm = ref PTree.empty in
  find_last_node (PTree.elements btl);
  List.iter
    (fun (n, ibf) ->
      let update is_synth_node =
        if is_synth_node then dm := PTree.set n (n, Some (n2pi ())) !dm
        else dm := PTree.set n (n, None) !dm
      in
      let nodepreds = ibf.binfo.predecessors in
      if List.length nodepreds > 1 then update true else update false)
    (PTree.elements btl);
  !dm

let btl_ren_synth_nodes f = compute_surrounding_blocks f; insert_synthetic_nodes f
