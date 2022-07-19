open Op
open AST
open BTLtypes
open RTLcommonaux
open BTLcommonaux
open Printf
open Camlcoq
open PrintOp
open DebugPrint

(** Types *)

module IM = Map.Make (Int)

type rid = P.t * bool
(** Type of register id, the snd argument is true when the register is a constant
 NB: not used for now but might be useful when upgrading to SR... *)

type lct_predicates = {
  mutable tp : Bitv.t option;
  mutable ncomp : Bitv.t option;
  mutable xcomp : Bitv.t option;
  mutable inj : Bitv.t option;
  mutable nupd : Bitv.t option;
  mutable xupd : Bitv.t option;
  mutable nds : Bitv.t option;
  mutable xds : Bitv.t option;
  mutable nus : Bitv.t option;
  mutable xus : Bitv.t option;
  mutable nearl : Bitv.t option;
  mutable xearl : Bitv.t option;
  mutable ndelay : Bitv.t option;
  mutable xdelay : Bitv.t option;
  mutable nlat : Bitv.t option;
  mutable xlat : Bitv.t option;
  mutable nisol : Bitv.t option;
  mutable xisol : Bitv.t option;
  mutable nins : Bitv.t option;
  mutable xins : Bitv.t option;
  mutable nrep : Bitv.t option;
  mutable xrep : Bitv.t option;
  mutable ncrit : Bitv.t option;
  mutable xcrit : Bitv.t option;
  mutable ncrins : Bitv.t option;
  mutable xcrins : Bitv.t option;
  mutable nscrit : Bitv.t option;
  mutable xscrit : Bitv.t option;
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type lct_predicate_t =
  | P_tp
  | P_ncomp
  | P_xcomp
  | P_inj
  | P_nupd
  | P_xupd
  | P_nds
  | P_xds
  | P_nus
  | P_xus
  | P_nearl
  | P_xearl
  | P_ndelay
  | P_xdelay
  | P_nlat
  | P_xlat
  | P_nisol
  | P_xisol
  | P_nins
  | P_xins
  | P_nrep
  | P_xrep
  | P_ncrit
  | P_xcrit
  | P_ncrins
  | P_xcrins
  | P_nscrit
  | P_xscrit

type cand_kind =
  | SR of operation * rid list
  | CMop of trapping_mode * operation * P.t list
  | CMload of trapping_mode * memory_chunk * addressing * P.t list

(** Kind of candidates for CM/SR
 - SR: not used yet
 - CMop: Code Motion candidate representing a RTL Op
 - CMload: Code Motion candidate representing a RTL Load *)

type cand_t = {
  mutable lhs_s : OrdIS.t;
  state : lct_predicates;
  mutable vaux : P.t option;
  memdep : bool;
}
(** A candidate is a struct with
 - a set of nodes where the operation occurs in [lhs_s]
 - the bitvector predicates in [state]
 - a dedicated auxialiary variable to insert and replace the instruction
 - a boolean indicating if the candidate depends on memory *)

(* TODO not used for now
   type extd_bb_predicates = { mutable entries : Bitv.t; mutable exits : Bitv.t }
   (** A type to represent predicates on extended basic blocks *)
*)

(** Tools for managing variables and predicates *)

(** Maps registers to immediate constant operation (if they are unchanged over the whole function) *)
let constants : (P.t, operation) Hashtbl.t = Hashtbl.create 100

(** Maps candidates kind to candidate type (cand_t) *)
let candidates : (cand_kind, cand_t) Hashtbl.t = Hashtbl.create 100

let is_SR = ref true
let ok_trap = ref false
let tlimit = ref 0
let nlimit = ref 0
let tstart = ref 0.
let tcounter = ref 0

exception TimeLimitReached

let has_timeout () =
  tcounter := !tcounter + 1;
  if !tcounter mod 1000 = 0 then
    let tcur = int_of_float (Unix.gettimeofday () -. !tstart) in
    tcur > !tlimit
  else false

let check_time () =
  if !tlimit != 0 && has_timeout () then raise TimeLimitReached

let candidate_op_filter = function Omove -> false | _ -> true
let is_sr_candidate = function SR (_, _) -> true | _ -> false
let is_constant_reg r = Option.is_some (Hashtbl.find_opt constants r)

let is_trapping_cand = function
  | CMload (_, _, _, _) | CMop (TRAP, _, _) -> true
  | _ -> false

(** Default predicate value *)
let default_predicate_value = function
  | P_ncomp | P_xcomp | P_inj | P_nearl | P_xearl | P_nlat | P_xlat | P_nins
  | P_xins | P_nrep | P_xrep ->
      false
  | _ -> true

(** Is the predicate requiring a forward analysis? *)
let is_fwd_predicate = function
  | P_nds | P_xds | P_nisol | P_xisol | P_ncrit | P_xcrit | P_nupd | P_xupd -> false
  | _ -> true

(* TODO not used
   (** Simply extract the id of a variable or constant *)
   let rec get_lrid_ids = function
     | rid :: lrid -> fst rid :: get_lrid_ids lrid
     | [] -> []
*)

(** At the beginning, every predicate option is set to None *)
let mk_def_df_predicates () =
  {
    tp = None;
    ncomp = None;
    xcomp = None;
    inj = None;
    nupd = None;
    xupd = None;
    nds = None;
    xds = None;
    nus = None;
    xus = None;
    nearl = None;
    xearl = None;
    ndelay = None;
    xdelay = None;
    nlat = None;
    xlat = None;
    nisol = None;
    xisol = None;
    nins = None;
    xins = None;
    nrep = None;
    xrep = None;
    ncrit = None;
    xcrit = None;
    ncrins = None;
    xcrins = None;
    nscrit = None;
    xscrit = None;
  }

(* TODO not used
   let mk_extd_bb_predicates card =
     { entries = Bitv.create card false; exits = Bitv.create card false }
*)

(** Initialize a new candidate appearing at node [pc] with default predicate
 values *)
let mk_cand pc _memdep =
  let pset = OrdIS.empty in
  {
    lhs_s = OrdIS.add pc pset;
    state = mk_def_df_predicates ();
    vaux = None;
    memdep = _memdep;
  }

(** This checks if node pc is in the candidate lhs set.
 It corresponds to the "Used" predicate in analysis. *)
let is_cand_node pc cand = Option.is_some (OrdIS.find_opt pc cand.lhs_s)

(** Read and write a selected predicate in [cand] *)
let get_predicate_cand cand pred =
  get_some @@
  match pred with
  | P_tp -> cand.state.tp
  | P_ncomp -> cand.state.ncomp
  | P_xcomp -> cand.state.xcomp
  | P_inj -> cand.state.inj
  | P_nupd -> cand.state.nupd
  | P_xupd -> cand.state.xupd
  | P_nds -> cand.state.nds
  | P_xds -> cand.state.xds
  | P_nus -> cand.state.nus
  | P_xus -> cand.state.xus
  | P_nearl -> cand.state.nearl
  | P_xearl -> cand.state.xearl
  | P_ndelay -> cand.state.ndelay
  | P_xdelay -> cand.state.xdelay
  | P_nlat -> cand.state.nlat
  | P_xlat -> cand.state.xlat
  | P_nisol -> cand.state.nisol
  | P_xisol -> cand.state.xisol
  | P_nins -> cand.state.nins
  | P_xins -> cand.state.xins
  | P_nrep -> cand.state.nrep
  | P_xrep -> cand.state.xrep
  | P_ncrit -> cand.state.ncrit
  | P_xcrit -> cand.state.xcrit
  | P_ncrins -> cand.state.ncrins
  | P_xcrins -> cand.state.xcrins
  | P_nscrit -> cand.state.nscrit
  | P_xscrit -> cand.state.xscrit

let get_predicate_value cand bitvi pred =
  let bv_pred = get_predicate_cand cand pred in
  Bitv.get bv_pred bitvi

let set_predicate_cand cand bv = function
  | P_tp -> cand.state.tp <- Some bv
  | P_ncomp -> cand.state.ncomp <- Some bv
  | P_xcomp -> cand.state.xcomp <- Some bv
  | P_inj -> cand.state.inj <- Some bv
  | P_nupd -> cand.state.nupd <- Some bv
  | P_xupd -> cand.state.xupd <- Some bv
  | P_nds -> cand.state.nds <- Some bv
  | P_xds -> cand.state.xds <- Some bv
  | P_nus -> cand.state.nus <- Some bv
  | P_xus -> cand.state.xus <- Some bv
  | P_nearl -> cand.state.nearl <- Some bv
  | P_xearl -> cand.state.xearl <- Some bv
  | P_ndelay -> cand.state.ndelay <- Some bv
  | P_xdelay -> cand.state.xdelay <- Some bv
  | P_nlat -> cand.state.nlat <- Some bv
  | P_xlat -> cand.state.xlat <- Some bv
  | P_nisol -> cand.state.nisol <- Some bv
  | P_xisol -> cand.state.xisol <- Some bv
  | P_nins -> cand.state.nins <- Some bv
  | P_xins -> cand.state.xins <- Some bv
  | P_nrep -> cand.state.nrep <- Some bv
  | P_xrep -> cand.state.xrep <- Some bv
  | P_ncrit -> cand.state.ncrit <- Some bv
  | P_xcrit -> cand.state.xcrit <- Some bv
  | P_ncrins -> cand.state.ncrins <- Some bv
  | P_xcrins -> cand.state.xcrins <- Some bv
  | P_nscrit -> cand.state.nscrit <- Some bv
  | P_xscrit -> cand.state.xscrit <- Some bv

let set_predicate_value cand bitvi pred b =
  Bitv.set (get_predicate_cand cand pred) bitvi b

(** Debugging functions*)

let log_lvl = 2
let save_stats = false
let stat_nb_cand_notrap = ref 0
let stat_nb_cand_trap = ref 0
let stat_nb_n_insert_notrap = ref 0
let stat_nb_x_insert_notrap = ref 0
let stat_nb_n_insert_trap = ref 0
let stat_nb_x_insert_trap = ref 0
let stat_nb_n_replace_notrap = ref 0
let stat_nb_x_replace_notrap = ref 0
let stat_nb_n_replace_trap = ref 0
let stat_nb_x_replace_trap = ref 0
let stat_lct_exec_time = ref 0.

let reset_stats () =
  stat_nb_cand_notrap := 0;
  stat_nb_cand_trap := 0;
  stat_nb_n_insert_notrap := 0;
  stat_nb_x_insert_notrap := 0;
  stat_nb_n_insert_trap := 0;
  stat_nb_x_insert_trap := 0;
  stat_nb_n_replace_notrap := 0;
  stat_nb_x_replace_notrap := 0;
  stat_nb_n_replace_trap := 0;
  stat_nb_x_replace_trap := 0;
  stat_lct_exec_time := 0.

let stat_incr i = i := !i + 1

let stat_entry_ckind is_entry ckind is_insert =
  if is_entry then
    if not (is_trapping_cand ckind) then
      if is_insert then stat_incr stat_nb_n_insert_notrap
      else stat_incr stat_nb_n_replace_notrap
    else if is_insert then stat_incr stat_nb_n_insert_trap
    else stat_incr stat_nb_n_replace_trap
  else if not (is_trapping_cand ckind) then
    if is_insert then stat_incr stat_nb_x_insert_notrap
    else stat_incr stat_nb_x_replace_notrap
  else if is_insert then stat_incr stat_nb_x_insert_trap
  else stat_incr stat_nb_x_replace_trap

let fprint_stats_header oc () =
  fprintf oc
    "nb_notrap, nb_trap, nb_ni_nt, nb_xi_nt, nb_ni_t, nb_xi_t, nb_nr_nt, \
     nb_xr_nt, nb_nr_t, nb_xr_t, etime\n"

let fprint_stats oc () =
  fprintf oc "%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %f\n" !stat_nb_cand_notrap
    !stat_nb_cand_trap !stat_nb_n_insert_notrap !stat_nb_x_insert_notrap
    !stat_nb_n_insert_trap !stat_nb_x_insert_trap !stat_nb_n_replace_notrap
    !stat_nb_x_replace_notrap !stat_nb_n_replace_trap !stat_nb_x_replace_trap
    !stat_lct_exec_time

let write_stats () =
  let oc =
    open_out_gen
      [ Open_append; Open_creat; Open_text ]
      0o666 "/tmp/lct_stats.csv"
  in
  fprint_stats oc ();
  close_out oc

let llog lvl =
  Format.kasprintf (fun str ->
      if lvl <= log_lvl then (
        flush stderr;
        Format.eprintf "[Level=%d] %s" lvl str;
        flush stderr))

let print_ordiset pp iset =
  if !debug_flag then OrdIS.iter (fun i -> fprintf pp "%d " i) iset

(*
let print_rid pp rid =
  let p = fst rid in
  if snd rid then fprintf pp "Const %d" (p2i p) else fprintf pp "Var %d" (p2i p)

let rec print_lrid pp = function
  | rid :: lrid ->
      print_rid pp rid;
      fprintf pp " * ";
      print_lrid pp lrid
  | [] -> ()
*)

let rec print_plist pp = function
  | p :: l ->
      fprintf pp "%d " (p2i p);
      print_plist pp l
  | [] -> ()

let print_ckind pp = function
  | SR (_, _) -> fprintf pp "SR"
  | CMop (_, _, _) -> fprintf pp "CMop"
  | CMload (_, _, _, _) -> fprintf pp "CMload"

let rec print_lrid_consts pp = function
  | (r, isc) :: lrid ->
      if isc then fprintf pp "%d " (p2i r);
      print_lrid_consts pp lrid
  | [] -> ()

let print_cand pp (ckind, cand) =
  match ckind with
  | CMop (trap, op, args) ->
      fprintf pp "[%a of (%a, %a)] (n=[%a], memdep=%b) / " print_ckind ckind
        PrintAST.print_trapping_mode trap
        (print_operation PrintRTL.reg)
        (op, args) print_ordiset cand.lhs_s cand.memdep
  | CMload (trap, chk, addr, args) ->
      fprintf pp "[%a of (%a, %s, %a)] (n=[%a], memdep=%b) / " print_ckind ckind
        PrintAST.print_trapping_mode trap
        (PrintAST.name_of_chunk chk)
        (PrintOp.print_addressing PrintRTL.reg)
        (addr, args) print_ordiset cand.lhs_s cand.memdep
  | SR (op, lrid) ->
      let args = List.map fst lrid in
      fprintf pp "[%a of (%a)] (consts=[%a], n=[%a]) / " print_ckind ckind
        (print_operation PrintRTL.reg)
        (op, args) print_lrid_consts lrid print_ordiset cand.lhs_s

let print_predicates wl blk2id =
  if log_lvl >= 2 then
    Hashtbl.iter
      (fun ckind cand ->
        let sr_cand = is_sr_candidate ckind in
        eprintf "%a\n" print_cand (ckind, cand);
        eprintf
          "\n\
           index;P_tp;P_inj;P_nupd;P_xupd;P_ncomp;P_xcomp;P_nds;P_xds;P_nus;P_xus;P_nearl;P_xearl;P_ndelay;P_xdelay;P_nlat;P_xlat;P_nisol;P_xisol;P_nins;P_xins;P_nrep;P_xrep;P_ncrit;P_xcrit;P_ncrins;P_xcrins;P_nscrit;P_xscrit\n";
        OrdIS.iter
          (fun n ->
            let index = pget (i2p n) blk2id in
            let tp = get_predicate_value cand index P_tp
            and inj =
              if sr_cand then get_predicate_value cand index P_inj
              else false
            and nupd =
              if sr_cand then get_predicate_value cand index P_nupd
              else false
            and xupd =
              if sr_cand then get_predicate_value cand index P_xupd
              else false
            and ncomp = get_predicate_value cand index P_ncomp
            and xcomp = get_predicate_value cand index P_xcomp
            and nds = get_predicate_value cand index P_nds
            and xds = get_predicate_value cand index P_xds
            and nus = get_predicate_value cand index P_nus
            and xus = get_predicate_value cand index P_xus
            and nearl = get_predicate_value cand index P_nearl
            and xearl = get_predicate_value cand index P_xearl
            and ndelay = get_predicate_value cand index P_ndelay
            and xdelay = get_predicate_value cand index P_xdelay
            and nlat = get_predicate_value cand index P_nlat
            and xlat = get_predicate_value cand index P_xlat
            and nisol = get_predicate_value cand index P_nisol
            and xisol = get_predicate_value cand index P_xisol
            and nins = get_predicate_value cand index P_nins
            and xins = get_predicate_value cand index P_xins
            and nrep = get_predicate_value cand index P_nrep
            and xrep = get_predicate_value cand index P_xrep
            and ncrit =
              if sr_cand then get_predicate_value cand index P_ncrit
              else false
            and xcrit =
              if sr_cand then get_predicate_value cand index P_xcrit
              else false
            and ncrins =
              if sr_cand then get_predicate_value cand index P_ncrins
              else false
            and xcrins =
              if sr_cand then get_predicate_value cand index P_xcrins
              else false
            and nscrit =
              if sr_cand then get_predicate_value cand index P_nscrit
              else false
            and xscrit =
              if sr_cand then get_predicate_value cand index P_xscrit
              else false
            in
            eprintf
              "%d;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b\n"
              n tp inj nupd xupd ncomp xcomp nds xds nus xus nearl xearl ndelay xdelay
              nlat xlat nisol xisol nins xins nrep xrep ncrit xcrit ncrins xcrins nscrit xscrit)
          wl)
      candidates

let print_constants () =
  Hashtbl.iter (fun dst _ -> eprintf "Constant dst=%d\n" (p2i dst)) constants

let print_candidates () =
  if !debug_flag then
    Hashtbl.iter
      (fun ckind cand -> eprintf "%a\n" print_cand (ckind, cand))
      candidates

(* TODO not used
   let print_extd_blocks_predicates ebb_predicates =
     if !debug_flag then (
       debug "Entries are [";
       Bitv.iteri_true (fun i -> debug "%d; " (i + 1)) ebb_predicates.entries;
       debug "]\nExits are [";
       Bitv.iteri_true (fun i -> debug "%d; " (i + 1)) ebb_predicates.exits;
       debug "]\n")
*)
