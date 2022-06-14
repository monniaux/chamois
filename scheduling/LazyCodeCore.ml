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

type lcm_predicates = {
  mutable transp : Bitv.t option;
  mutable n_comp : Bitv.t option;
  mutable x_comp : Bitv.t option;
  mutable n_d_safe : Bitv.t option;
  mutable x_d_safe : Bitv.t option;
  mutable n_u_safe : Bitv.t option;
  mutable x_u_safe : Bitv.t option;
  mutable n_earliest : Bitv.t option;
  mutable x_earliest : Bitv.t option;
  mutable n_delayed : Bitv.t option;
  mutable x_delayed : Bitv.t option;
  mutable n_latest : Bitv.t option;
  mutable x_latest : Bitv.t option;
  mutable n_isolated : Bitv.t option;
  mutable x_isolated : Bitv.t option;
  mutable n_insert : Bitv.t option;
  mutable x_insert : Bitv.t option;
  mutable n_replace : Bitv.t option;
  mutable x_replace : Bitv.t option;
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type lcm_predicate_t =
  | Transp
  | N_Comp
  | X_Comp
  | N_D_Safe
  | X_D_Safe
  | N_U_Safe
  | X_U_Safe
  | N_Earliest
  | X_Earliest
  | N_Delayed
  | X_Delayed
  | N_Latest
  | X_Latest
  | N_Isolated
  | X_Isolated
  | N_Insert
  | X_Insert
  | N_Replace
  | X_Replace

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
  state : lcm_predicates;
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

(** #Tools for managing variables and predicates *)

(* TODO not used for now
   (** Maps rid/Const type to immediate constant operation *)
   let constants : (P.t, operation) Hashtbl.t = Hashtbl.create 100
*)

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
  if !tcounter mod 1000 = 0 then (
    let tcur = int_of_float (Unix.gettimeofday () -. !tstart) in
    tcur > !tlimit)
  else false

let check_time () = if !tlimit != 0 && has_timeout () then raise TimeLimitReached

let candidate_op_filter = function Omove -> false | _ -> true
let is_SR_candidate = function SR (_, _) -> true | _ -> false

let is_trapping_cand = function
  | CMload (_, _, _, _) | CMop (TRAP, _, _) -> true
  | _ -> false

(** Default predicate value *)
let default_predicate_value = function
  | N_Comp | X_Comp | N_Earliest | X_Earliest | N_Latest | X_Latest | N_Insert
  | X_Insert | N_Replace | X_Replace ->
      false
  | _ -> true

(** Is the predicate requiring a forward analysis? *)
let is_fwd_predicate = function
  | N_D_Safe | X_D_Safe | N_Isolated | X_Isolated -> false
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
    n_comp = None;
    x_comp = None;
    n_d_safe = None;
    x_d_safe = None;
    n_u_safe = None;
    x_u_safe = None;
    n_earliest = None;
    x_earliest = None;
    n_delayed = None;
    x_delayed = None;
    n_latest = None;
    x_latest = None;
    n_isolated = None;
    x_isolated = None;
    n_insert = None;
    x_insert = None;
    n_replace = None;
    x_replace = None;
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
  | Transp -> get_some @@ cand.state.transp
  | N_Comp -> get_some @@ cand.state.n_comp
  | X_Comp -> get_some @@ cand.state.x_comp
  | N_D_Safe -> get_some @@ cand.state.n_d_safe
  | X_D_Safe -> get_some @@ cand.state.x_d_safe
  | N_U_Safe -> get_some @@ cand.state.n_u_safe
  | X_U_Safe -> get_some @@ cand.state.x_u_safe
  | N_Earliest -> get_some @@ cand.state.n_earliest
  | X_Earliest -> get_some @@ cand.state.x_earliest
  | N_Delayed -> get_some @@ cand.state.n_delayed
  | X_Delayed -> get_some @@ cand.state.x_delayed
  | N_Latest -> get_some @@ cand.state.n_latest
  | X_Latest -> get_some @@ cand.state.x_latest
  | N_Isolated -> get_some @@ cand.state.n_isolated
  | X_Isolated -> get_some @@ cand.state.x_isolated
  | N_Insert -> get_some @@ cand.state.n_insert
  | X_Insert -> get_some @@ cand.state.x_insert
  | N_Replace -> get_some @@ cand.state.n_replace
  | X_Replace -> get_some @@ cand.state.x_replace

let set_predicate_cand cand bv = function
  | Transp -> cand.state.transp <- Some bv
  | N_Comp -> cand.state.n_comp <- Some bv
  | X_Comp -> cand.state.x_comp <- Some bv
  | N_D_Safe -> cand.state.n_d_safe <- Some bv
  | X_D_Safe -> cand.state.x_d_safe <- Some bv
  | N_U_Safe -> cand.state.n_u_safe <- Some bv
  | X_U_Safe -> cand.state.x_u_safe <- Some bv
  | N_Earliest -> cand.state.n_earliest <- Some bv
  | X_Earliest -> cand.state.x_earliest <- Some bv
  | N_Delayed -> cand.state.n_delayed <- Some bv
  | X_Delayed -> cand.state.x_delayed <- Some bv
  | N_Latest -> cand.state.n_latest <- Some bv
  | X_Latest -> cand.state.x_latest <- Some bv
  | N_Isolated -> cand.state.n_isolated <- Some bv
  | X_Isolated -> cand.state.x_isolated <- Some bv
  | N_Insert -> cand.state.n_insert <- Some bv
  | X_Insert -> cand.state.x_insert <- Some bv
  | N_Replace -> cand.state.n_replace <- Some bv
  | X_Replace -> cand.state.x_replace <- Some bv

(** #Debugging functions*)

let log_lvl = 0
let save_stats = true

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
  fprintf oc "nb_notrap, nb_trap, nb_ni_nt, nb_xi_nt, nb_ni_t, nb_xi_t, nb_nr_nt, nb_xr_nt, nb_nr_t, nb_xr_t, etime\n"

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
      fprintf pp "%d * " (p2i p);
      print_plist pp l
  | [] -> ()

let print_ckind pp = function
  | SR (_, _) -> fprintf pp "SR"
  | CMop (_, _, _) -> fprintf pp "CMop"
  | CMload (_, _, _, _) -> fprintf pp "CMload"

let print_cand pp (ckind, cand) =
  match ckind with
  | CMop (trap, op, args) ->
      fprintf pp "[%a of (%a, %a)] (n=[%a], %a, memdep=%b) / " print_ckind ckind
        PrintAST.print_trapping_mode trap
        (print_operation PrintRTL.reg)
        (op, args) print_ordiset cand.lhs_s print_plist args cand.memdep
  | CMload (trap, chk, addr, args) ->
      fprintf pp "[%a of (%a, %s, %a)] (n=[%a], %a, memdep=%b) / " print_ckind
        ckind PrintAST.print_trapping_mode trap
        (PrintAST.name_of_chunk chk)
        (PrintOp.print_addressing PrintRTL.reg)
        (addr, args) print_ordiset cand.lhs_s print_plist args cand.memdep
  | _ -> failwith "print_cand: not supported yet"

let print_predicates wl blk2id =
  if !debug_flag then
    Hashtbl.iter
      (fun ckind cand ->
        eprintf "%a\n" print_cand (ckind, cand);
        if !is_SR && is_SR_candidate ckind then
          eprintf
            "\n\
             [DsafeCM;EarliestCM;InsertCM;DsafeSR;EarliestSR;InsertSR;Injured;Update;InsUpd;Critical;CritIns;SubstCrit;InsertR1;Delay;Latest;Isolated;InsertR2;Delete;Accumulating;AccumTerm]\n"
        else
          eprintf
            "\n\
             index;Transp;N_Comp;X_Comp;N_D_Safe;X_D_Safe;N_U_Safe;X_U_Safe;N_Earliest;X_Earliest;N_Delayed;X_Delayed;N_Latest;X_Latest;N_Isolated;X_Isolated;N_Insert;X_Insert;N_Replace;X_Replace\n";
        OrdIS.iter
          (fun n ->
            let index = pget (i2p n) blk2id in
            let transp = Bitv.get (get_predicate_cand cand Transp) index
            and n_comp = Bitv.get (get_predicate_cand cand N_Comp) index
            and x_comp = Bitv.get (get_predicate_cand cand X_Comp) index
            and n_d_safe = Bitv.get (get_predicate_cand cand N_D_Safe) index
            and x_d_safe = Bitv.get (get_predicate_cand cand X_D_Safe) index
            and n_u_safe = Bitv.get (get_predicate_cand cand N_U_Safe) index
            and x_u_safe = Bitv.get (get_predicate_cand cand X_U_Safe) index
            and n_earliest = Bitv.get (get_predicate_cand cand N_Earliest) index
            and x_earliest = Bitv.get (get_predicate_cand cand X_Earliest) index
            and n_delayed = Bitv.get (get_predicate_cand cand N_Delayed) index
            and x_delayed = Bitv.get (get_predicate_cand cand X_Delayed) index
            and n_latest = Bitv.get (get_predicate_cand cand N_Latest) index
            and x_latest = Bitv.get (get_predicate_cand cand X_Latest) index
            and n_isolated = Bitv.get (get_predicate_cand cand N_Isolated) index
            and x_isolated = Bitv.get (get_predicate_cand cand X_Isolated) index
            and n_insert = Bitv.get (get_predicate_cand cand N_Insert) index
            and x_insert = Bitv.get (get_predicate_cand cand X_Insert) index
            and n_replace = Bitv.get (get_predicate_cand cand N_Replace) index
            and x_replace =
              Bitv.get (get_predicate_cand cand X_Replace) index
            in
            eprintf
              "%d;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b\n"
              n transp n_comp x_comp n_d_safe x_d_safe n_u_safe x_u_safe
              n_earliest x_earliest n_delayed x_delayed n_latest x_latest
              n_isolated x_isolated n_insert x_insert n_replace x_replace)
          wl)
      candidates

(* TODO not used
   let print_constants () =
     if !debug_flag then
       Hashtbl.iter (fun dst _ -> debug "Constant dst=%d \n" (p2i dst)) constants
*)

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
