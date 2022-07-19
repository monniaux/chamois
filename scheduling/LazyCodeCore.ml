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
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type lct_predicate_t =
  | P_tp
  | P_ncomp
  | P_xcomp
  | P_inj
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
  | P_nds | P_xds | P_nisol | P_xisol | P_ncrit | P_xcrit -> false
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
let get_predicate_cand cand = function
  | P_tp -> get_some @@ cand.state.tp
  | P_ncomp -> get_some @@ cand.state.ncomp
  | P_xcomp -> get_some @@ cand.state.xcomp
  | P_inj -> get_some @@ cand.state.inj
  | P_nds -> get_some @@ cand.state.nds
  | P_xds -> get_some @@ cand.state.xds
  | P_nus -> get_some @@ cand.state.nus
  | P_xus -> get_some @@ cand.state.xus
  | P_nearl -> get_some @@ cand.state.nearl
  | P_xearl -> get_some @@ cand.state.xearl
  | P_ndelay -> get_some @@ cand.state.ndelay
  | P_xdelay -> get_some @@ cand.state.xdelay
  | P_nlat -> get_some @@ cand.state.nlat
  | P_xlat -> get_some @@ cand.state.xlat
  | P_nisol -> get_some @@ cand.state.nisol
  | P_xisol -> get_some @@ cand.state.xisol
  | P_nins -> get_some @@ cand.state.nins
  | P_xins -> get_some @@ cand.state.xins
  | P_nrep -> get_some @@ cand.state.nrep
  | P_xrep -> get_some @@ cand.state.xrep
  | P_ncrit -> get_some @@ cand.state.ncrit
  | P_xcrit -> get_some @@ cand.state.xcrit

let set_predicate_cand cand bv = function
  | P_tp -> cand.state.tp <- Some bv
  | P_ncomp -> cand.state.ncomp <- Some bv
  | P_xcomp -> cand.state.xcomp <- Some bv
  | P_inj -> cand.state.inj <- Some bv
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
           index;P_tp;P_inj;P_ncomp;P_xcomp;P_nds;P_xds;P_nus;P_xus;P_nearl;P_xearl;P_ndelay;P_xdelay;P_nlat;P_xlat;P_nisol;P_xisol;P_nins;P_xins;P_nrep;P_xrep;P_ncrit;P_xcrit\n";
        OrdIS.iter
          (fun n ->
            let index = pget (i2p n) blk2id in
            let tp = Bitv.get (get_predicate_cand cand P_tp) index
            and inj =
              if sr_cand then Bitv.get (get_predicate_cand cand P_inj) index
              else false
            and ncomp = Bitv.get (get_predicate_cand cand P_ncomp) index
            and xcomp = Bitv.get (get_predicate_cand cand P_xcomp) index
            and nds = Bitv.get (get_predicate_cand cand P_nds) index
            and xds = Bitv.get (get_predicate_cand cand P_xds) index
            and nus = Bitv.get (get_predicate_cand cand P_nus) index
            and xus = Bitv.get (get_predicate_cand cand P_xus) index
            and nearl = Bitv.get (get_predicate_cand cand P_nearl) index
            and xearl = Bitv.get (get_predicate_cand cand P_xearl) index
            and ndelay = Bitv.get (get_predicate_cand cand P_ndelay) index
            and xdelay = Bitv.get (get_predicate_cand cand P_xdelay) index
            and nlat = Bitv.get (get_predicate_cand cand P_nlat) index
            and xlat = Bitv.get (get_predicate_cand cand P_xlat) index
            and nisol = Bitv.get (get_predicate_cand cand P_nisol) index
            and xisol = Bitv.get (get_predicate_cand cand P_xisol) index
            and nins = Bitv.get (get_predicate_cand cand P_nins) index
            and xins = Bitv.get (get_predicate_cand cand P_xins) index
            and nrep = Bitv.get (get_predicate_cand cand P_nrep) index
            and xrep = Bitv.get (get_predicate_cand cand P_xrep) index
            and ncrit =
              if sr_cand then Bitv.get (get_predicate_cand cand P_ncrit) index
              else false
            and xcrit =
              if sr_cand then Bitv.get (get_predicate_cand cand P_xcrit) index
              else false
            in
            eprintf
              "%d;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b\n"
              n tp inj ncomp xcomp nds xds nus xus nearl xearl ndelay xdelay
              nlat xlat nisol xisol nins xins nrep xrep ncrit xcrit)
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
