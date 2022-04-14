open Maps
open BTL
open BTLtypes
open RTLcommonaux

let insert_synthetic_nodes f =
  let btl = f.fn_code
  and preds = f.fn_info.predecessors
  and dm = ref PTree.empty in
  find_last_node (PTree.elements btl);
  let nodes = List.map fst (PTree.elements btl) in
  List.iter
    (fun n ->
      let have_to_insert =
        match PTree.get n preds with
        | Some nodepreds -> if List.length nodepreds > 1 then true else false
        | None -> false
      in
      if have_to_insert then dm := PTree.set n (n, Some (n2pi ())) !dm
      else dm := PTree.set n (n, None) !dm)
    nodes;
  !dm

let btl_ren_synth_nodes f =
  insert_synthetic_nodes f
