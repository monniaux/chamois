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
  mutable transp : Bitv.t option;
  mutable ncomp : Bitv.t option;
  mutable xcomp : Bitv.t option;
  mutable injured : Bitv.t option;
  mutable nupdate : Bitv.t option;
  mutable xupdate : Bitv.t option;
  mutable ndsafe : Bitv.t option;
  mutable xdsafe : Bitv.t option;
  mutable nusafe : Bitv.t option;
  mutable xusafe : Bitv.t option;
  mutable nearliest : Bitv.t option;
  mutable xearliest : Bitv.t option;
  mutable ndelayed : Bitv.t option;
  mutable xdelayed : Bitv.t option;
  mutable nlatest : Bitv.t option;
  mutable xlatest : Bitv.t option;
  mutable nisolated : Bitv.t option;
  mutable xisolated : Bitv.t option;
  mutable ninsert : Bitv.t option;
  mutable xinsert : Bitv.t option;
  mutable nreplace : Bitv.t option;
  mutable xreplace : Bitv.t option;
  mutable ncritical : Bitv.t option;
  mutable xcritical : Bitv.t option;
  mutable ncritinsert : Bitv.t option;
  mutable xcritinsert : Bitv.t option;
  mutable nsubstcrit : Bitv.t option;
  mutable xsubstcrit : Bitv.t option;
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type lct_predicate_t =
  | P_transp
  | P_ncomp
  | P_xcomp
  | P_injured
  | P_nupdate
  | P_xupdate
  | P_ndsafe
  | P_xdsafe
  | P_nusafe
  | P_xusafe
  | P_nearliest
  | P_xearliest
  | P_ndelayed
  | P_xdelayed
  | P_nlatest
  | P_xlatest
  | P_nisolated
  | P_xisolated
  | P_ninsert
  | P_xinsert
  | P_nreplace
  | P_xreplace
  | P_ncritical
  | P_xcritical
  | P_ncritinsert
  | P_xcritinsert
  | P_nsubstcrit
  | P_xsubstcrit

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
  | P_ncomp | P_xcomp | P_injured | P_nearliest | P_xearliest | P_nlatest | P_xlatest | P_ninsert
  | P_xinsert | P_nreplace | P_xreplace ->
      false
  | _ -> true

(** Is the predicate requiring a forward analysis? *)
let is_fwd_predicate = function
  | P_ndsafe | P_xdsafe | P_nisolated | P_xisolated | P_ncritical | P_xcritical | P_nupdate | P_xupdate -> false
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
    transp = None;
    ncomp = None;
    xcomp = None;
    injured = None;
    nupdate = None;
    xupdate = None;
    ndsafe = None;
    xdsafe = None;
    nusafe = None;
    xusafe = None;
    nearliest = None;
    xearliest = None;
    ndelayed = None;
    xdelayed = None;
    nlatest = None;
    xlatest = None;
    nisolated = None;
    xisolated = None;
    ninsert = None;
    xinsert = None;
    nreplace = None;
    xreplace = None;
    ncritical = None;
    xcritical = None;
    ncritinsert = None;
    xcritinsert = None;
    nsubstcrit = None;
    xsubstcrit = None;
  }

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
  | P_transp -> cand.state.transp
  | P_ncomp -> cand.state.ncomp
  | P_xcomp -> cand.state.xcomp
  | P_injured -> cand.state.injured
  | P_nupdate -> cand.state.nupdate
  | P_xupdate -> cand.state.xupdate
  | P_ndsafe -> cand.state.ndsafe
  | P_xdsafe -> cand.state.xdsafe
  | P_nusafe -> cand.state.nusafe
  | P_xusafe -> cand.state.xusafe
  | P_nearliest -> cand.state.nearliest
  | P_xearliest -> cand.state.xearliest
  | P_ndelayed -> cand.state.ndelayed
  | P_xdelayed -> cand.state.xdelayed
  | P_nlatest -> cand.state.nlatest
  | P_xlatest -> cand.state.xlatest
  | P_nisolated -> cand.state.nisolated
  | P_xisolated -> cand.state.xisolated
  | P_ninsert -> cand.state.ninsert
  | P_xinsert -> cand.state.xinsert
  | P_nreplace -> cand.state.nreplace
  | P_xreplace -> cand.state.xreplace
  | P_ncritical -> cand.state.ncritical
  | P_xcritical -> cand.state.xcritical
  | P_ncritinsert -> cand.state.ncritinsert
  | P_xcritinsert -> cand.state.xcritinsert
  | P_nsubstcrit -> cand.state.nsubstcrit
  | P_xsubstcrit -> cand.state.xsubstcrit

let get_predicate_value cand bitvi pred =
  let bv_pred = get_predicate_cand cand pred in
  Bitv.get bv_pred bitvi

let set_predicate_cand cand bv = function
  | P_transp -> cand.state.transp <- Some bv
  | P_ncomp -> cand.state.ncomp <- Some bv
  | P_xcomp -> cand.state.xcomp <- Some bv
  | P_injured -> cand.state.injured <- Some bv
  | P_nupdate -> cand.state.nupdate <- Some bv
  | P_xupdate -> cand.state.xupdate <- Some bv
  | P_ndsafe -> cand.state.ndsafe <- Some bv
  | P_xdsafe -> cand.state.xdsafe <- Some bv
  | P_nusafe -> cand.state.nusafe <- Some bv
  | P_xusafe -> cand.state.xusafe <- Some bv
  | P_nearliest -> cand.state.nearliest <- Some bv
  | P_xearliest -> cand.state.xearliest <- Some bv
  | P_ndelayed -> cand.state.ndelayed <- Some bv
  | P_xdelayed -> cand.state.xdelayed <- Some bv
  | P_nlatest -> cand.state.nlatest <- Some bv
  | P_xlatest -> cand.state.xlatest <- Some bv
  | P_nisolated -> cand.state.nisolated <- Some bv
  | P_xisolated -> cand.state.xisolated <- Some bv
  | P_ninsert -> cand.state.ninsert <- Some bv
  | P_xinsert -> cand.state.xinsert <- Some bv
  | P_nreplace -> cand.state.nreplace <- Some bv
  | P_xreplace -> cand.state.xreplace <- Some bv
  | P_ncritical -> cand.state.ncritical <- Some bv
  | P_xcritical -> cand.state.xcritical <- Some bv
  | P_ncritinsert -> cand.state.ncritinsert <- Some bv
  | P_xcritinsert -> cand.state.xcritinsert <- Some bv
  | P_nsubstcrit -> cand.state.nsubstcrit <- Some bv
  | P_xsubstcrit -> cand.state.xsubstcrit <- Some bv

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
           index;P_transp;P_injured;P_nupdate;P_xupdate;P_ncomp;P_xcomp;P_ndsafe;P_xdsafe;P_nusafe;P_xusafe;P_nearliest;P_xearliest;P_ndelayed;P_xdelayed;P_nlatest;P_xlatest;P_nisolated;P_xisolated;P_ninsert;P_xinsert;P_nreplace;P_xreplace;P_ncritical;P_xcritical;P_ncritinsert;P_xcritinsert;P_nsubstcrit;P_xsubstcrit\n";
        OrdIS.iter
          (fun n ->
            let index = pget (i2p n) blk2id in
            let transp = get_predicate_value cand index P_transp
            and injured =
              if sr_cand then get_predicate_value cand index P_injured
              else false
            and nupdate =
              if sr_cand then get_predicate_value cand index P_nupdate
              else false
            and xupdate =
              (* TODO should we have a single update predicate? *)
              if false && sr_cand then get_predicate_value cand index P_xupdate
              else false
            and ncomp = get_predicate_value cand index P_ncomp
            and xcomp = get_predicate_value cand index P_xcomp
            and ndsafe = get_predicate_value cand index P_ndsafe
            and xdsafe = get_predicate_value cand index P_xdsafe
            and nusafe = get_predicate_value cand index P_nusafe
            and xusafe = get_predicate_value cand index P_xusafe
            and nearliest = get_predicate_value cand index P_nearliest
            and xearliest = get_predicate_value cand index P_xearliest
            and ndelayed = get_predicate_value cand index P_ndelayed
            and xdelayed = get_predicate_value cand index P_xdelayed
            and nlatest = get_predicate_value cand index P_nlatest
            and xlatest = get_predicate_value cand index P_xlatest
            and nisolated = get_predicate_value cand index P_nisolated
            and xisolated = get_predicate_value cand index P_xisolated
            and ninsert = get_predicate_value cand index P_ninsert
            and xinsert = get_predicate_value cand index P_xinsert
            and nreplace = get_predicate_value cand index P_nreplace
            and xreplace = get_predicate_value cand index P_xreplace
            and ncritical =
              if sr_cand then get_predicate_value cand index P_ncritical
              else false
            and xcritical =
              if sr_cand then get_predicate_value cand index P_xcritical
              else false
            and ncritinsert =
              if sr_cand then get_predicate_value cand index P_ncritinsert
              else false
            and xcritinsert =
              if sr_cand then get_predicate_value cand index P_xcritinsert
              else false
            and nsubstcrit =
              if sr_cand then get_predicate_value cand index P_nsubstcrit
              else false
            and xsubstcrit =
              if sr_cand then get_predicate_value cand index P_xsubstcrit
              else false
            in
            eprintf
              "%d;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b\n"
              n transp injured nupdate xupdate ncomp xcomp ndsafe xdsafe nusafe xusafe nearliest xearliest ndelayed xdelayed
              nlatest xlatest nisolated xisolated ninsert xinsert nreplace xreplace ncritical xcritical ncritinsert xcritinsert nsubstcrit xsubstcrit)
          wl)
      candidates

let print_constants () =
  Hashtbl.iter (fun dst _ -> eprintf "Constant dst=%d\n" (p2i dst)) constants

let print_candidates () =
  if !debug_flag then
    Hashtbl.iter
      (fun ckind cand -> eprintf "%a\n" print_cand (ckind, cand))
      candidates
