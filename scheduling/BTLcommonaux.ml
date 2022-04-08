open Camlcoq
open Maps
open BTL
open Registers
open BTLtypes
open RTLcommonaux

let undef_node = -1

let mk_iinfo _inumb _opt_info =
  {
    inumb = _inumb;
    opt_info = _opt_info;
    visited = false;
    liveins = Regset.empty;
  }

let def_iinfo () =
  {
    inumb = undef_node;
    opt_info = None;
    visited = false;
    liveins = Regset.empty;
  }

let mk_binfo _bnumb _s_output_regs _bb_successors =
  {
    bnumb = _bnumb;
    visited = false;
    s_output_regs = _s_output_regs;
    bb_successors = _bb_successors;
  }

let mk_finfo _typing _liveness _fn_rtl_code _predecessors =
  { typing = _typing; liveness = _liveness; fn_rtl_code = _fn_rtl_code; predecessors = _predecessors }

let reset_visited_ibf btl =
  PTree.map
    (fun n ibf ->
      ibf.binfo.visited <- false;
      ibf)
    btl

let apply_over_function btl tf =
  List.iter
    (fun (n, ibf) ->
      let ib = ibf.entry in
      tf n ib)
    (PTree.elements btl)

let rec reset_visited_ib_rec pc = function
  | Bseq (ib1, ib2) ->
      reset_visited_ib_rec pc ib1;
      reset_visited_ib_rec pc ib2
  | Bcond (_, _, ib1, ib2, iinfo) ->
      reset_visited_ib_rec pc ib1;
      reset_visited_ib_rec pc ib2;
      iinfo.visited <- false
  | Bnop (Some iinfo)
  | Bop (_, _, _, iinfo)
  | Bload (_, _, _, _, _, iinfo)
  | Bstore (_, _, _, _, iinfo)
  | BF (_, iinfo) ->
      iinfo.visited <- false
  | _ -> ()

let jump_visit = function
  | Bcond (_, _, _, _, iinfo)
  | Bnop (Some iinfo)
  | Bop (_, _, _, iinfo)
  | Bload (_, _, _, _, _, iinfo)
  | Bstore (_, _, _, _, iinfo)
  | BF (_, iinfo) ->
      if iinfo.visited then true
      else (
        iinfo.visited <- true;
        false)
  | Bseq (_, _) -> false
  | Bnop None -> true

type inumb_or_succ = Inumb of int | Succ of P.t

let rec get_inumb_or_succ = function
  | BF (Bgoto s, _) -> Succ s (*get_inumb_or_succ btl ((get_some @@ PTree.get s btl).entry)*)
  | BF (_, iinfo)
  | Bnop (Some iinfo)
  | Bop (_, _, _, iinfo)
  | Bload (_, _, _, _, _, iinfo)
  | Bstore (_, _, _, _, iinfo)
  | Bcond (_, _, _, _, iinfo) ->
      Inumb iinfo.inumb
  | Bseq (ib1, _) -> get_inumb_or_succ ib1
  | _ -> failwith "get_inumb_or_succ: Bnop None"

let rec get_inumb_follow btl ib =
  let ios = get_inumb_or_succ ib in
  match ios with
  | Inumb i -> i
  | Succ s -> get_inumb_follow btl (get_some @@ PTree.get s btl).entry

let get_inumb_follow_succ btl s = get_inumb_follow btl (get_some @@ PTree.get s btl).entry

let get_liveins = function
  | BF (_, iinfo)
  | Bnop (Some iinfo)
  | Bop (_, _, _, iinfo)
  | Bload (_, _, _, _, _, iinfo)
  | Bstore (_, _, _, _, iinfo)
  | Bcond (_, _, _, _, iinfo) ->
      iinfo.liveins
  | _ -> failwith "get_liveins: invalid iblock"
