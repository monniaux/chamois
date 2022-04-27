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
      let update is_synth_node =
        if is_synth_node then (
          dm := PTree.set n (n, Some (n2pi ())) !dm;
          preds := PTree.set (n2p ()) [ n ] !preds)
        else dm := PTree.set n (n, None) !dm
      in

      match PTree.get n !preds with
      | Some nodepreds ->
          if List.length nodepreds > 1 then update true else update false
      | None -> update false)
    nodes;
  !dm

let btl_ren_synth_nodes f = insert_synthetic_nodes f
