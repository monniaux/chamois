open Camlcoq
open Maps
open AST
open Integers
open Op
open BTL
open Registers
open BTLcommonaux
open RTLcommonaux

let cond_of_typ c = function
  | Tint -> Ccompu c
  | Tlong -> Ccomplu c
  | Tsingle -> Ccompfs c
  | Tfloat -> Ccompf c
  | _ -> failwith "SecuCMOracle: incorrect typ for secu_wd builtin"

let abort_blk has_abort_blk =
  match !has_abort_blk with
  | Some bnumb -> bnumb
  | None ->
      let bnumb = n2pi () in
      has_abort_blk := Some bnumb;
      bnumb

let insert_abort_blk has_abort_blk btl =
  match has_abort_blk with
  | Some bnumb ->
      let ib =
        BF
          ( Bbuiltin
              ( EF_cm_catch,
                [],
                BR_none,
                bnumb ),
            def_iinfo () )
      in
      let ibf = mk_ibinfo ib (mk_binfo (p2i bnumb) Regset.empty Regset.empty [] []) in
      PTree.set bnumb ibf btl
  | None -> btl

let protect_loads_blk has_abort_blk ibf =
  let open DebugPrint in
  let ld_set = ref PTree.empty in
  let rec protect_loads_blk_rec ib =
    match ib with
    | Bload (_, _, _, _, dst, _) ->
        debug "i saw a load with dst %d\n" (P.to_int dst);
        ld_set := PTree.set dst ib !ld_set;
        ib
    | Bop (Owelldef ty, [ r1 ], r2, iinfo) -> (
        debug "i see the wd with r1 %d\n" (P.to_int r1);
        match PTree.get r1 !ld_set with
        | Some (Bload (trap, chk, addr, args, r1, _)) ->
            debug "ifso!\n";
            let abort_blk_pc = abort_blk has_abort_blk in
            let cond = cond_of_typ Cne ty and dup_r1 = r2pi () and dup_r2 = r2pi () in
            let dup_ld = Bload (trap, chk, addr, args, dup_r1, def_iinfo ()) in
            let dup_wd = Bop (Owelldef ty, [ dup_r1 ], dup_r2, def_iinfo ()) in
            let br =
              Bcond
                ( cond,
                  [ r2; dup_r2 ],
                  BF (Bgoto abort_blk_pc, def_iinfo ()),
                  Bnop None,
                  def_iinfo () )
            in
            Bseq (ib, Bseq (dup_ld, Bseq (dup_wd, Bseq (br, Bnop (Some (def_iinfo ()))))))
        | _ -> ib)
    | Bseq (ib1, ib2) ->
        let ib1' = protect_loads_blk_rec ib1 in
        let ib2' = protect_loads_blk_rec ib2 in
        Bseq (ib1', ib2')
    | ib -> ib
  in
  { ibf with entry = protect_loads_blk_rec ibf.entry }

let cm_protect_loads btl =
  let has_abort_blk = ref None in
  PTree.map1 (protect_loads_blk has_abort_blk) btl |> insert_abort_blk !has_abort_blk
