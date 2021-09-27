open Op
open HashedSet
open RTLcommonaux
open Printf
open DebugPrint
open Camlcoq

type rid = Const of BinNums.positive | Var of BinNums.positive

(** Type of register id *)

type predicates = {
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
  mutable deleteR2 : Bitv.t option;
}
(** Each candidate for CM/SR have a list of bitvector predicates *)

type predicate_t =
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
  | DeleteR2

type cand_kind = Mult2 of operation * rid * rid
(** Kind of candidates for CM/SR (only multiplication with two operands for now) *)

type cand_t = { mutable lhs_s : PSet.t; state : predicates }
(** A candidate is a struct with
 * - the bitvector predicates in [state]
 * - a set of nodes where the operation occurs in [lhs_s] *)

(** Maps loop headers to positive sets of variables *)
let loop_vars: (P.t, PSet.t) Hashtbl.t = Hashtbl.create 100

(** Maps rid/Const type to immediate constant operation *)
let constants: (rid,operation) Hashtbl.t = Hashtbl.create 100

(** Maps candidates kind to candidate type (cand_t) *)
let candidates: (cand_kind, cand_t) Hashtbl.t = Hashtbl.create 100

(** This helps in transfer functions to differenciate CM and SR predicates *)
let is_SR_predicate = function
  | DsafeCM | EarliestCM | InsertCM -> false
  | _ -> true

(** Default predicate value *)
let default_predicate_value = function DsafeCM | DsafeSR -> true | _ -> false

(** Is the predicate requiring a forward analysis? *)
let is_fwd_predicate = function
  | DsafeCM | DsafeSR | Update | Critical | Isolated -> false
  | _ -> true

(** Is the before/after parameter in dataflow analysis computed using a conjunction or a
 * disjunction of the neighborhood (predecessors or successors) nodes? *)
let is_neighborhood_conjunction_predicate = function
  | DsafeCM | DsafeSR | Delay | Isolated -> true
  | _ -> false

(** Simply extract the id of a variable or constant *)
let get_rid_id = function Var p | Const p -> p

(** At the beginning, every predicate option is set to None *)
let mk_def_predicates () =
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
    deleteR2 = None;
  }

(** Initialize a new candidate appearing at node [pc] with default predicate values *)
let mk_cand pc =
  let pset = PSet.empty in
  { lhs_s = PSet.add pc pset; state = mk_def_predicates () }

let print_pset pp ps =
  List.iter (fun p -> fprintf pp "%d " (p2i p)) (PSet.elements ps)

let print_rid pp = function
  | Const p -> fprintf pp "Const %d " (p2i p)
  | Var p -> fprintf pp "Var %d " (p2i p)

let print_cand ckind cand =
  match ckind with
  | Mult2 (_, c1, c2) ->
      debug "Mult2 (n=[%a], %a * %a) / " print_pset cand.lhs_s print_rid c1
        print_rid c2

(** Build a rid for a variable or constant *)
let cand_of_var p = function true -> Var p | false -> Const p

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
  | DeleteR2 -> get_some @@ cand.state.deleteR2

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
  | DeleteR2 -> cand.state.deleteR2 <- Some bv


