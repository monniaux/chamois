open Maps
open BTL
open BTLcommonaux

let btl_ren_synth_nodes f =
  ((def_iinfo(), def_binfo()), PTree.fold (fun btl n ibf ->
      PTree.set n (n, None) btl
    ) f.fn_code PTree.empty)
