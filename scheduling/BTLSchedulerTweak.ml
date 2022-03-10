open Maps
open BTL
open Registers
open RTLcommonaux
open Op
open Datatypes
(*open AST*)

module RM = Map.Make (Int)

let rec normSeqRec ib k =
  match ib with
  | BF (fin, iinfo) -> BF (fin, iinfo)
  | Bseq (ib1, ib2) -> normSeqRec ib1 (normSeqRec ib2 k)
  | _ -> Bseq (ib, k)

let normSeq ib =
  normSeqRec ib (Bnop None)

(* put fresh variables, replace them in code and restore before exits *)
let get_freg n ibf btl =
  let m = ref RM.empty in
  let reg = BTLcommonaux.reg in
  let get_reg r =
    match RM.find_opt r !m with
    | Some(r') -> r'
    | None -> r in
  let add_reg dest =
    if RM.mem dest !m then
      (reg := !reg + 1;
      m := RM.add dest !reg !m;
      !reg)
    else
      (m := RM.add dest dest !m;
      dest) in
  let rec change_args = function
    | r::next -> i2p (get_reg (p2i r))::(change_args next)
    | [] -> [] in
  (*let rec change_builtin_args = function
    | r::next ->
        (map_builtin_arg (function x -> (i2p (get_reg (p2i x)))) r)::(change_builtin_args next)
    | [] -> [] in*)
  let rec traverse_rec ib =
    (* restoring registers before exit *)
    let restore_block live_list ib =
      let rec traverse_live live_list =
        match live_list with
        | l::next ->
            let l' = i2p (get_reg (p2i l)) in
            if l' = l then
              traverse_live next
            else
              Bseq (Bop (Omove, l'::[], l, (BTLcommonaux.def_iinfo ())), (traverse_live next))
        | [] -> ib in
      traverse_live live_list in
    match ib with
    | Bseq (ib1, ib2) ->
        let ib1' = traverse_rec ib1 in
        let ib2' = traverse_rec ib2 in
        Bseq(ib1', ib2')
    | Bop (op, args, dest, iinfo) ->
        let args' = change_args args in
        let dest' = i2p (add_reg (p2i dest)) in
        Bop (op, args', dest', iinfo)
    | Bload (trap, chunk, addr, args, dest, iinfo) ->
        let args' = change_args args in
        let dest' = i2p (add_reg (p2i dest)) in
        Bload (trap, chunk, addr, args', dest', iinfo)
    | Bstore (chunk, addr, args, src, iinfo) ->
        let args' = change_args args in
        Bstore (chunk, addr, args', i2p (get_reg (p2i src)), iinfo)
    | Bcond (cond, args, ifso, ifnot, iinfo) ->
        let ifso_lives =
          match ifso with
          | BF (Bgoto succ, _) -> (get_some @@ PTree.get succ btl).input_regs
          | _ -> Regset.empty in
        let ifnot_lives =
          match ifnot with
          | BF (Bgoto succ, _) -> (get_some @@ PTree.get succ btl).input_regs
          | _ -> Regset.empty in
        let args' = change_args args in
        let lives = Regset.elements (Regset.union ifso_lives ifnot_lives) in
        let ib' = Bcond (cond, args', ifso, ifnot, iinfo) in
        restore_block lives ib'
    | BF (Bgoto succ, _) ->
        let ibf_go = get_some @@ PTree.get succ btl in
        restore_block (Regset.elements ibf_go.input_regs) ib
    | BF (Breturn res, _) ->
        (match res with
        | Some(reg) -> restore_block (reg::[]) ib
        | None -> ib)
    | BF (Bcall (si, fn, args, dest, succ), iinfo) ->
        let ibf_go = get_some @@ PTree.get succ btl in
        let args' = change_args args in
        let lives = Regset.elements (Regset.remove dest ibf_go.input_regs) in
        let fn' =
          match fn with
          | Coq_inl r -> Coq_inl (i2p (get_reg (p2i r)))
          | _ -> fn in
        let ib' = BF (Bcall (si, fn', args', dest, succ), iinfo) in
        restore_block lives ib'
    | BF (Btailcall (si, fn, args), iinfo) ->
        let args' = change_args args in
        let fn' =
          match fn with
          | Coq_inl r -> Coq_inl (i2p (get_reg (p2i r)))
          | _ -> fn in
        BF (Btailcall (si, fn', args'), iinfo)
    | BF (Bjumptable (arg, tbl), iinfo) ->
        let arg' = i2p (get_reg (p2i arg)) in
        let rec tbl_union tbl =
          match tbl with
          | succ::next ->
              let ibf_go = get_some @@ PTree.get succ btl in
              Regset.union ibf_go.input_regs (tbl_union next)
          | [] -> Regset.empty in
        let lives = Regset.elements (tbl_union tbl) in
        let ib' = BF (Bjumptable (arg', tbl), iinfo) in
        restore_block lives ib'
    | BF (Bbuiltin (ef, args, dest, succ), iinfo) ->
        let ibf_go = get_some @@ PTree.get succ btl in
        (*let args' = change_builtin_args args in*)
        (*let dest_list = params_of_builtin_res dest in*)
        (*let lives = List.filter
            (function x -> (List.exists (function y -> x = y) dest_list))
            (Regset.elements ibf_go.input_regs) in*)
        let lives = Regset.elements ibf_go.input_regs in
        let ib' = BF (Bbuiltin (ef, args, dest, succ), iinfo) in
        restore_block lives ib'
    | _ -> ib in
  let ib' = traverse_rec ibf.entry in
  let ibf' =
    { entry = (normSeq ib'); input_regs = ibf.input_regs; binfo = ibf.binfo }
  in
  PTree.set n ibf' btl
