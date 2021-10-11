open Op
open HashedSet
open RTLcommonaux
open Printf
open DebugPrint
open Camlcoq
open Maps
open RTL
open AST
open PrintOp

(** #Types *)

type inj_size = InjInt | InjLong

type rid = Const of BinNums.positive | Var of BinNums.positive

(** Type of register id *)

type df_predicates = {
  mutable dsafe_CM : Bitv.t option;
  mutable earliest_CM : Bitv.t option;
  mutable insert_CM : Bitv.t option;
  mutable dsafe_SR : Bitv.t option;
  mutable earliest_SR : Bitv.t option;
  mutable insert_SR : Bitv.t option;
  mutable injured : Bitv.t option;
  mutable update : Bitv.t option;
  mutable insupd : Bitv.t option;
  mutable critical : Bitv.t option;
  mutable critins : Bitv.t option;
  mutable substcrit : Bitv.t option;
  mutable insertR1 : Bitv.t option;
  mutable insertR2 : Bitv.t option;
  mutable delay : Bitv.t option;
  mutable latest : Bitv.t option;
  mutable isolated : Bitv.t option;
  mutable delete : Bitv.t option;
  mutable accumulating : Bitv.t option;
  mutable accumterm : Bitv.t option;
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type df_predicate_t =
  | DsafeCM
  | DsafeSR
  | EarliestCM
  | EarliestSR
  | InsertCM
  | InsertSR
  | Injured
  | Update
  | InsUpd
  | Critical
  | CritIns
  | SubstCrit
  | InsertR1
  | InsertR2
  | Delay
  | Latest
  | Isolated
  | Delete
  | Accumulating
  | AccumTerm

type cand_kind =
  | Mult2 of operation * rid * rid
  | Any2 of operation * rid * rid
  | Any1 of operation * rid
  | Any0 of operation
  | Load of trapping_mode * memory_chunk * addressing * rid list

(** Kind of candidates for CM/SR (only multiplication with two operands for now) *)

type cand_t = { mutable lhs_s : PSet.t; state : df_predicates }
(** A candidate is a struct with
 * - the bitvector predicates in [state]
 * - a set of nodes where the operation occurs in [lhs_s] *)

type extd_bb_predicates = { mutable entries : Bitv.t; mutable exits : Bitv.t }
(** A type to represent predicates on extended basic blocks *)

(** #Tools for managing variables and predicates *)

(** Maps loop headers to positive sets of variables *)
let loop_vars : (P.t, PSet.t) Hashtbl.t = Hashtbl.create 100

(** Maps rid/Const type to immediate constant operation *)
let constants : (rid, operation) Hashtbl.t = Hashtbl.create 100

(** Maps candidates kind to candidate type (cand_t) *)
let candidates : (cand_kind, cand_t) Hashtbl.t = Hashtbl.create 100

let is_SR = ref true

let is_SR_candidate = function
  | Any2 (_, _, _) | Any1 (_, _) | Any0 _ -> false
  | Load (_, _, _, _) -> false
  | _ -> true

let is_memory_dependent_candidate = function
  | Load (_, _, _, _) -> true
  | _ -> false

(** Initialize loop_vars table with empty sets *)
let init_loop_tbls lil =
  List.iter (fun (h, _) -> Hashtbl.replace loop_vars h PSet.empty) lil

(** This helps in transfer functions to differenciate CM and SR predicates *)
let is_SR_predicate = function
  | DsafeCM | EarliestCM | InsertCM -> false
  | _ -> true

(** Default predicate value *)
let default_predicate_value = function
  | DsafeCM | DsafeSR | Delay | Isolated -> true
  | _ -> false

(** Is the predicate requiring a forward analysis? *)
let is_fwd_predicate = function
  | DsafeCM | DsafeSR | Update | Critical | Isolated -> false
  | _ -> true

(** At the beginning, every predicate option is set to None *)
let mk_def_df_predicates () =
  {
    dsafe_CM = None;
    earliest_CM = None;
    insert_CM = None;
    dsafe_SR = None;
    earliest_SR = None;
    insert_SR = None;
    injured = None;
    update = None;
    insupd = None;
    critical = None;
    critins = None;
    substcrit = None;
    insertR1 = None;
    insertR2 = None;
    delay = None;
    latest = None;
    isolated = None;
    delete = None;
    accumulating = None;
    accumterm = None;
  }

let mk_extd_bb_predicates card =
  { entries = Bitv.create card false; exits = Bitv.create card false }

(** Functions to shift node ids to bitvector indices:
 * In the RTL CFG, nodes are numbered starting from 1, but in the Bitv module,
 * we start counting from 0. *)
let p2i_m1 p = p2i p - 1

let i2p_p1 i = i2p (i + 1)

(** Initialize a new candidate appearing at node [pc] with default predicate
 * values *)
let mk_cand pc =
  let pset = PSet.empty in
  { lhs_s = PSet.add pc pset; state = mk_def_df_predicates () }

(** Simply extract the id of a variable or constant *)
let get_rid_id = function Var p | Const p -> p

(** Build a rid for a variable or constant *)
let cand_of_var p = function true -> Var p | false -> Const p

(** Extract positives list from rid list *)
let rec args_of_rids = function
  | [] -> []
  | rid :: rids -> get_rid_id rid :: args_of_rids rids

(** This checks if node pc is in the candidate lhs set.
 * It corresponds to the "Used" predicate in analysis. *)
let is_cand_node pc cand = PSet.contains cand.lhs_s pc

(** Read and write a selected predicate in [cand] *)
let get_predicate_cand cand = function
  | DsafeCM -> get_some @@ cand.state.dsafe_CM
  | DsafeSR -> get_some @@ cand.state.dsafe_SR
  | EarliestCM -> get_some @@ cand.state.earliest_CM
  | EarliestSR -> get_some @@ cand.state.earliest_SR
  | InsertCM -> get_some @@ cand.state.insert_CM
  | InsertSR -> get_some @@ cand.state.insert_SR
  | Injured -> get_some @@ cand.state.injured
  | Update -> get_some @@ cand.state.update
  | InsUpd -> get_some @@ cand.state.insupd
  | Critical -> get_some @@ cand.state.critical
  | CritIns -> get_some @@ cand.state.critins
  | SubstCrit -> get_some @@ cand.state.substcrit
  | InsertR1 -> get_some @@ cand.state.insertR1
  | InsertR2 -> get_some @@ cand.state.insertR2
  | Delay -> get_some @@ cand.state.delay
  | Latest -> get_some @@ cand.state.latest
  | Isolated -> get_some @@ cand.state.isolated
  | Delete -> get_some @@ cand.state.delete
  | Accumulating -> get_some @@ cand.state.accumulating
  | AccumTerm -> get_some @@ cand.state.accumterm

let set_predicate_cand cand bv = function
  | DsafeCM -> cand.state.dsafe_CM <- Some bv
  | DsafeSR -> cand.state.dsafe_SR <- Some bv
  | EarliestCM -> cand.state.earliest_CM <- Some bv
  | EarliestSR -> cand.state.earliest_SR <- Some bv
  | InsertCM -> cand.state.insert_CM <- Some bv
  | InsertSR -> cand.state.insert_SR <- Some bv
  | Injured -> cand.state.injured <- Some bv
  | Update -> cand.state.update <- Some bv
  | InsUpd -> cand.state.insupd <- Some bv
  | Critical -> cand.state.critical <- Some bv
  | CritIns -> cand.state.critins <- Some bv
  | SubstCrit -> cand.state.substcrit <- Some bv
  | InsertR1 -> cand.state.insertR1 <- Some bv
  | InsertR2 -> cand.state.insertR2 <- Some bv
  | Delay -> cand.state.delay <- Some bv
  | Latest -> cand.state.latest <- Some bv
  | Isolated -> cand.state.isolated <- Some bv
  | Delete -> cand.state.delete <- Some bv
  | Accumulating -> cand.state.accumulating <- Some bv
  | AccumTerm -> cand.state.accumterm <- Some bv

(** #Debugging functions*)

let print_pset pp ps =
  if !debug_flag then
    List.iter (fun p -> fprintf pp "%d " (p2i p)) (PSet.elements ps)

let print_rid pp = function
  | Const p -> fprintf pp "Const %d " (p2i p)
  | Var p -> fprintf pp "Var %d " (p2i p)

let print_cand ckind cand =
  if !debug_flag then
    match ckind with
    | Mult2 (op, c1, c2) ->
        debug "[Mult2] %a (n=[%a], %a * %a) / "
          (print_operation PrintRTL.reg)
          (op, [ get_rid_id c1; get_rid_id c2 ])
          print_pset cand.lhs_s print_rid c1 print_rid c2
    | Any2 (op, c1, c2) ->
        debug "[Any2] %a (n=[%a], %a * %a) / "
          (print_operation PrintRTL.reg)
          (op, [ get_rid_id c1; get_rid_id c2 ])
          print_pset cand.lhs_s print_rid c1 print_rid c2
    | Any1 (op, c) ->
        debug "[Any1] %a (n=[%a], %a) / "
          (print_operation PrintRTL.reg)
          (op, [ get_rid_id c ])
          print_pset cand.lhs_s print_rid c
    | Any0 op ->
        debug "[Any0] %a (n=[%a]) / "
          (print_operation PrintRTL.reg)
          (op, []) print_pset cand.lhs_s
    | Load (tm, chk, addr, rids) ->
        let args = args_of_rids rids in
        debug "[Load] (n=[%a], %s[%a]%a) / " print_pset cand.lhs_s
          (PrintAST.name_of_chunk chk)
          (PrintOp.print_addressing PrintRTL.reg)
          (addr, args) PrintAST.print_trapping_mode tm

let print_predicates f mtf check_res =
  if !debug_flag then
    Hashtbl.iter
      (fun ckind cand ->
        print_cand ckind cand;
        if !is_SR && is_SR_candidate ckind then
          debug
            "\n\
             [DsafeCM;EarliestCM;InsertCM;DsafeSR;EarliestSR;InsertSR;Injured;Update;InsUpd;Critical;CritIns;SubstCrit;InsertR1;Delay;Latest;Isolated;InsertR2;Delete;Accumulating;AccumTerm]\n"
        else
          debug
            "\n\
             [DsafeCM;EarliestCM;InsertCM;Delay;Latest;Isolated;InsertR2;Delete]\n";
        let indexes =
          ref
            (List.map
               (fun (n, _) ->
                 let index = p2i_m1 n in
                 (mtf (p2i n), index))
               (PTree.elements f.fn_code))
        in
        indexes := List.sort (fun (a, _) (b, _) -> compare a b) !indexes;
        List.iter
          (fun (n, index) ->
            let dsafeCM = Bitv.get (get_predicate_cand cand DsafeCM) index
            and earliestCM = Bitv.get (get_predicate_cand cand EarliestCM) index
            and insertCM = Bitv.get (get_predicate_cand cand InsertCM) index
            and delay = Bitv.get (get_predicate_cand cand Delay) index
            and latest = Bitv.get (get_predicate_cand cand Latest) index
            and isolated = Bitv.get (get_predicate_cand cand Isolated) index
            and insertR2 = Bitv.get (get_predicate_cand cand InsertR2) index
            and delete = Bitv.get (get_predicate_cand cand Delete) index in
            if !is_SR && is_SR_candidate ckind then
              let dsafeSR = Bitv.get (get_predicate_cand cand DsafeSR) index
              and earliestSR =
                Bitv.get (get_predicate_cand cand EarliestSR) index
              and insertSR = Bitv.get (get_predicate_cand cand InsertSR) index
              and injured = Bitv.get (get_predicate_cand cand Injured) index
              and update = Bitv.get (get_predicate_cand cand Update) index
              and insupd = Bitv.get (get_predicate_cand cand InsUpd) index
              and critical = Bitv.get (get_predicate_cand cand Critical) index
              and critins = Bitv.get (get_predicate_cand cand CritIns) index
              and substcrit = Bitv.get (get_predicate_cand cand SubstCrit) index
              and insertR1 = Bitv.get (get_predicate_cand cand InsertR1) index
              and accumulating =
                Bitv.get (get_predicate_cand cand Accumulating) index
              and accumterm =
                Bitv.get (get_predicate_cand cand AccumTerm) index
              in
              debug
                "%d -> \
                 [%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b]\n"
                n dsafeCM earliestCM insertCM dsafeSR earliestSR insertSR
                injured update insupd critical critins substcrit insertR1 delay
                latest isolated insertR2 delete accumulating accumterm
            else
              debug "%d -> [%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b]\n" n dsafeCM
                earliestCM insertCM delay latest isolated insertR2 delete)
          !indexes;
        check_res cand)
      candidates

let print_loop_vars () =
  if !debug_flag then
    Hashtbl.iter
      (fun k v ->
        debug "for loop %d: " (p2i k);
        List.iter (fun p -> debug "%d " (p2i p)) (PSet.elements v);
        debug "\n")
      loop_vars

let print_constants () =
  if !debug_flag then
    Hashtbl.iter
      (fun dst _ -> debug "Constant dst=%d \n" (p2i (get_rid_id dst)))
      constants

let print_candidates () =
  if !debug_flag then
    Hashtbl.iter
      (fun ckind cand ->
        print_cand ckind cand;
        debug "\n")
      candidates

let print_extd_blocks_predicates ebb_predicates =
  if !debug_flag then (
    debug "Entries are [";
    Bitv.iteri_true (fun i -> debug "%d; " (i + 1)) ebb_predicates.entries;
    debug "]\nExits are [";
    Bitv.iteri_true (fun i -> debug "%d; " (i + 1)) ebb_predicates.exits;
    debug "]\n")
