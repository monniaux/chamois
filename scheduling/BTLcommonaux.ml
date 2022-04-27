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

let mk_binfo _bnumb _input_regs _s_output_regs _successors _predecessors =
  {
    bnumb = _bnumb;
    visited = false;
    input_regs = _input_regs;
    s_output_regs = _s_output_regs;
    successors = _successors;
    predecessors = _predecessors;
  }

let def_binfo () =
  {
    bnumb = undef_node;
    visited = false;
    input_regs = Regset.empty;
    s_output_regs = Regset.empty;
    successors = [];
    predecessors = [];
  }

let mk_ibinfo _entry _binfo = { entry = _entry; binfo = _binfo }

let mk_finfo _typing _liveness =
  { typing = _typing; liveness = _liveness }

let mk_function _fn_info _fn_gm _fn_sig _fn_params _fn_stacksize _fn_code
    _fn_entrypoint =
  {
    fn_info = _fn_info;
    fn_gm = _fn_gm;
    fn_sig = _fn_sig;
    fn_params = _fn_params;
    fn_stacksize = _fn_stacksize;
    fn_code = _fn_code;
    fn_entrypoint = _fn_entrypoint;
  }

let pget p t = get_some @@ PTree.get p t

let reset_visited_ibf btl =
  PTree.map
    (fun n ibf ->
      ibf.binfo.visited <- false;
      ibf)
    btl

let apply_over_function btl tf =
  List.iter (fun (n, ibf) -> tf n ibf) (PTree.elements btl)

let tf_ibf_ib f n ibf = f n ibf.entry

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
  | BF (Bgoto s, _) -> Succ s
  | BF (_, iinfo)
  | Bnop (Some iinfo)
  | Bop (_, _, _, iinfo)
  | Bload (_, _, _, _, _, iinfo)
  | Bstore (_, _, _, _, iinfo)
  | Bcond (_, _, _, _, iinfo) ->
      Inumb iinfo.inumb
  | Bseq (ib1, _) -> get_inumb_or_succ ib1
  | _ -> failwith "get_inumb_or_succ: Bnop None, invalid iblock"

let rec get_inumb_follow btl ib =
  let ios = get_inumb_or_succ ib in
  match ios with
  | Inumb i -> i
  | Succ s -> get_inumb_follow btl (pget s btl).entry

let get_inumb_follow_succ btl s = get_inumb_follow btl (pget s btl).entry

let successors_block ibf =
  let ib = ibf.entry in
  let rec successors = function
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        successors ib1 @ successors ib2
    | BF (Bgoto s, _)
    | BF (Bcall (_, _, _, _, s), _)
    | BF (Bbuiltin (_, _, _, s), _) ->
        [ s ]
    | BF (Bjumptable (_, tbl), _) -> tbl
    | _ -> []
  in
  successors ib
