open RTLcommonaux
open Maps
open RTL
open Camlcoq
open Op
open HashedSet
open Printf
open DebugPrint
open Kildall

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

type cand_kind = Mult2 of operation * rid * rid

(** Kind of candidates for CM/SR (only multiplication with two operands for now) *)

type cand_t = { mutable lhs_s : PSet.t; state : predicates }
(** A candidate is a struct with
 * - the bitvector predicates in [state]
 * - a set of nodes where the operation occurs in [lhs_s] *)

(** Maps loop headers to positive sets of variables *)
let loop_vars = Hashtbl.create 100

(** Maps rid/Const type to immediate constant operation *)
let constants = Hashtbl.create 100

(** Maps candidates kind to candidate type (cand_t) *)
let candidates = Hashtbl.create 100

(** Recognized operators for now (depend on arch, TODO gourdinl move elsewhere) *)
let is_candidate_operator_rv = function Omul | Omull -> true | _ -> false

(** Detect constants *)
let is_constant_rv op =
  match op with
  | Ointconst _ | Olongconst _ -> true
  | Ofloatconst _ | Osingleconst _ -> false (* TODO Support this later! *)
  | _ -> false

let is_SR_predicate = function
  | DsafeCM | EarliestCM | InsertCM -> false
  | _ -> true

let is_fwd_predicate = function
  | DsafeCM | DsafeSR | Update | Critical -> false
  | _ -> true

let is_neighborhood_conjunction_predicate = function
  | DsafeCM | DsafeSR -> true
  | _ -> false

(** TODO
 * Pour le moment, pour tester rapidement le proto, on ne regarde que les variables
 * qui peuvent être maj avec une addition immédiate. A terme, il faudrait supporter plus:
 * si une variable est multipliée par un flottant, on pourrait faire un chargement
 * de constante flottante c * d puis une addition flottante sur le résultat, pour augmenter
 * la portée de l'algo... *)

(** TODO : for now we will only support injuring ops of the
 * form v + c where v is a variable and c a constant
 * In the future, we may support substractions and form where both
 * operands are variables, if it scales on large programs... *)
let is_injuring_operator_rv = function
  | Oaddimm _ | Oaddlimm _ -> true
  | _ -> false

let create_injuring_operator_rv const inj =
  let cop = get_some @@ Hashtbl.find_opt constants const in
  match (cop, inj) with
  | Ointconst n, Oaddimm d -> Some (Oaddimm (Z.( * ) n d))
  | Olongconst n, Oaddimm d | Ointconst n, Oaddlimm d | Olongconst n, Oaddlimm d
    ->
      Some (Oaddlimm (Z.( * ) n d))
  | _, _ -> None

let get_rid_id = function Var p | Const p -> p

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
  }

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

let cand_of_var p = function true -> Var p | false -> Const p

let is_cand_node pc cand = PSet.contains cand.lhs_s pc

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

(** [compute_bwand cand p q r] computes bitwise and from predicates [p] and [q] of cand, and stores the result in predicate [r] of cand. *)
let compute_bwand cand p q r =
  let p = get_predicate_cand cand p in
  let q = get_predicate_cand cand q in
  let r_bv = Bitv.bw_and p q in
  set_predicate_cand cand r_bv r

(** Functions to shift node ids to bitvector indices *)
let p2i_m1 p = p2i p - 1

let i2p_p1 i = i2p (i + 1)

(** Transp predicate *)
let transp_dst dst ckind =
  match ckind with
  | Mult2 (_, c1, c2) ->
      (not (P.( = ) (get_rid_id c1) dst)) && not (P.( = ) (get_rid_id c2) dst)

let rec transp_list args ck_set =
  match args with
  | [] -> true
  | p :: l -> transp_dst p ck_set && transp_list l ck_set

let transp_inst ckind = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Icond (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      true
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      transp_dst dst ckind
  | Ibuiltin (_, _, bdst, _) ->
      transp_list (AST.params_of_builtin_res bdst) ckind

(** SRTransp predicate *)
let transp ckind i p =
  let tp = transp_inst ckind i in
  if is_SR_predicate p && not tp then
    match i with
    | Iop (op, [ c ], dst, _) ->
        let inj = is_injuring_operator_rv op in
        (inj, inj)
    | _ -> (false, false)
  else (tp, false)

(** Dsafe transfer function *)
let dsafe_tf f ckind cand succs_list predicate pc after =
  (*debug "\nDsafe analyzing %d\n" (p2i pc);*)
  match PTree.get pc f.fn_code with
  | Some i ->
      let res =
        if is_cand_node pc cand then true
        else
          let tp, inj = transp ckind i predicate in
          if inj then Bitv.set (get_predicate_cand cand Injured) (p2i_m1 pc) inj;
          (*debug "\ttransp is %b; after is %b\n" tp after;*)
          tp && after
      in
      (*debug "\tconcluding %b" res;*)
      res
  | None -> false

(** Earliest transfer function *)
let earliest_tf f ckind cand preds_list predicate pc before =
  (*debug "\nEarl analyzing %d\n" (p2i pc);*)
  if pc = f.fn_entrypoint then (*debug "\tentrypoint\n";*)
    true
  else
    match PTree.get pc f.fn_code with
    | Some i ->
        let res =
          List.exists
            (fun pred ->
              let ipred = get_some @@ PTree.get pred f.fn_code in
              let dsafe =
                let dsafe_p =
                  if is_SR_predicate predicate then DsafeSR else DsafeCM
                in
                Bitv.get (get_predicate_cand cand dsafe_p) (p2i_m1 pred)
              in
              (*debug "\tdsafe is %b and before is %b\n" dsafe before;*)
              let tp, _ = transp ckind ipred predicate in
              (*debug "\ttransp is %b\n" tp;*)
              (not tp) || ((not dsafe) && before))
            preds_list
        in
        (*debug "\tconcluding %b" res;*)
        res
    | None -> false

(** Update transfer function *)
let update_tf f ckind cand succs_list predicate pc after =
  debug "\nUpdate analyzing %d\n" (p2i pc);
  match PTree.get pc f.fn_code with
  | Some i ->
      let res =
        if is_cand_node pc cand then true
        else
          List.exists
            (fun succ ->
              let insert =
                Bitv.get (get_predicate_cand cand InsertSR) (p2i_m1 succ)
              in
              debug "\t insert is %b and after is %b\n" insert after;
              (not insert) && after)
            succs_list
      in
      debug "\tconcluding %b" res;
      res
  | None -> false

let critical_tf f ckind cand succs_list predicate pc after =
  debug "\nCritical analyzing %d\n" (p2i pc);
  match PTree.get pc f.fn_code with
  | Some i ->
      let res =
        let ntp = not (fst (transp ckind i DsafeCM)) in
        let nused = not (is_cand_node pc cand) in
        nused && (ntp || after)
      in
      debug "\tconcluding %b" res;
      res
  | None -> false

let substcrit_tf f ckind cand preds_list predicate pc before =
  debug "\nCritical analyzing %d\n" (p2i pc);
  match PTree.get pc f.fn_code with
  | Some i ->
      let res =
        if Bitv.get (get_predicate_cand cand CritIns) (p2i_m1 pc) then true
        else
          List.exists (fun pred -> is_cand_node pred cand && before) preds_list
      in
      debug "\tconcluding %b" res;
      res
  | None -> false

(** Ordered set of positives for worklist efficiency *)
module OrdPS = Set.Make (struct
  let compare = P.compare

  type t = P.t
end)

(** Main dataflow function: a unidirectionnal round-robin worklist based dataflow algorithm
 * taking a transfer function as parameter, and working on a single candidate at a time *)
let round_robin f tf worklist card predicate ckind cand preds =
  (* The worklist is made from CFG nodes *)
  let wl = ref worklist in
  let visited = ref (PTree.map (fun _ _ -> false) f.fn_code) in
  (* The output will be a bitvector *)
  let is_fwd = is_fwd_predicate predicate in
  let def = not is_fwd in
  let sol = Bitv.create card def in
  (* Pick function depends on forward/backward analysis: on a renumbered code,
   * for forward analysis, we select the max elt first, and for backward, the min *)
  let pick = if is_fwd then OrdPS.max_elt_opt else OrdPS.min_elt_opt in
  (* Try to converge on a fixpoint *)
  let rec fixpoint () =
    match pick !wl with
    | None -> ()
    | Some pc ->
        wl := OrdPS.remove pc !wl;
        let inst = get_some @@ PTree.get pc f.fn_code in
        let succs_list = successors_instr inst in
        let preds_list =
          match PTree.get pc preds with Some l -> l | None -> []
        in
        (* Neighbor is either the predicate for the node before or after depending on the analysis direction *)
        let neighbor = ref false in
        if not (is_neighborhood_conjunction_predicate predicate) then
          (* List.exists computes a disjunction *)
          neighbor :=
            List.exists (fun pred -> Bitv.get sol (p2i_m1 pred)) preds_list
        else (
          neighbor := true;
          if List.length succs_list = 0 then neighbor := false
          else
            (* List.for_all computes a conjunction *)
            neighbor :=
              List.for_all (fun succ -> Bitv.get sol (p2i_m1 succ)) succs_list);
        (* Apply the transfer function here *)
        let old_out = Bitv.get sol (p2i_m1 pc) in
        let alist = if is_fwd then preds_list else succs_list in
        let out = tf f ckind cand alist predicate pc !neighbor in
        if old_out != out || not (get_some @@ PTree.get pc !visited) then (
          visited := PTree.set pc true !visited;
          let nlist = if is_fwd then succs_list else preds_list in
          Bitv.set sol (p2i_m1 pc) out;
          List.iter (fun n -> wl := OrdPS.union !wl (OrdPS.singleton n)) nlist);
        fixpoint ()
  in
  fixpoint ();
  sol

(** Finds loop's variables *)
let vars_body_node header pc = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Icond (_, _, _, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      ()
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      Hashtbl.replace loop_vars header
        (PSet.add dst (Hashtbl.find loop_vars header))
  | Ibuiltin (_, _, bdst, _) ->
      List.iter
        (fun dst ->
          Hashtbl.replace loop_vars header
            (PSet.add dst (Hashtbl.find loop_vars header)))
        (AST.params_of_builtin_res bdst)

(*
let is_loop_var r =
  Seq.fold_left
    (fun res nodes -> res || PSet.contains nodes r)
    false
    (Hashtbl.to_seq_values loop_vars)
*)

let detect_constants_aux dst oop =
  let const = Const dst in
  if Option.is_some (Hashtbl.find_opt constants const) then
    Hashtbl.remove constants const
  else
    match oop with
    | Some op -> if is_constant_rv op then Hashtbl.replace constants const op
    | None -> ()

let detect_constants pc = function
  | Iop (op, _, dst, _) -> detect_constants_aux dst (Some op)
  | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      detect_constants_aux dst None
  | Ibuiltin (_, _, bdst, _) ->
      List.iter
        (fun dst -> detect_constants_aux dst None)
        (AST.params_of_builtin_res bdst)
  | _ -> ()

let loop_vars_check r1 r2 =
  let is_lv_r1 = Option.is_none (Hashtbl.find_opt constants (Const r1)) in
  let is_lv_r2 = Option.is_none (Hashtbl.find_opt constants (Const r2)) in
  debug "r1=%d and r2=%d [%b; %b]\n" (p2i r1) (p2i r2) is_lv_r1 is_lv_r2;
  if is_lv_r1 && is_lv_r2 then None
  else Some (cand_of_var r1 is_lv_r1, cand_of_var r2 is_lv_r2)

let update_cands pc = function
  | Iop (op, [ r1; r2 ], _, _) -> (
      if is_candidate_operator_rv op then
        match loop_vars_check r1 r2 with
        | Some (c1, c2) -> (
            let mult2 = Mult2 (op, c1, c2) in
            match Hashtbl.find_opt candidates mult2 with
            | None -> Hashtbl.replace candidates mult2 (mk_cand pc)
            | Some old_cand -> old_cand.lhs_s <- PSet.add pc old_cand.lhs_s)
        | None -> ())
  | _ -> ()

(** Generic function taking a transfer function to apply on each loop node, for each detected inner loop *)
let rec analyse_inner_loops code f = function
  | [] -> ()
  | (header, nodes) :: l ->
      List.iter
        (fun pc ->
          let node = get_some @@ PTree.get pc code in
          f header pc node)
        (PSet.elements nodes);
      analyse_inner_loops code f l

(** Finding CM/SR candidates or constant based on tf *)
let analyse_whole_function f tf =
  let visited = ref (PTree.map (fun _ _ -> false) f.fn_code) in
  let rec traverse_rec code pc =
    if not (get_some @@ PTree.get pc !visited) then (
      visited := PTree.set pc true !visited;
      let node = get_some @@ PTree.get pc f.fn_code in
      tf pc node;
      let succs_list = successors_instr node in
      List.iter (fun pc' -> traverse_rec code pc') succs_list)
    else ()
  in
  traverse_rec f.fn_code f.fn_entrypoint

let print_loop_vars () =
  Hashtbl.iter
    (fun k v ->
      debug "for loop %d: " (p2i k);
      List.iter (fun p -> debug "%d " (p2i p)) (PSet.elements v);
      debug "\n")
    loop_vars

let print_constants () =
  Hashtbl.iter
    (fun dst _ -> debug "Constant dst=%d \n" (p2i (get_rid_id dst)))
    constants

let print_candidates () =
  Hashtbl.iter
    (fun ckind cand ->
      print_cand ckind cand;
      debug "\n")
    candidates

let init_loop_tbls lil =
  List.iter (fun (h, _) -> Hashtbl.replace loop_vars h PSet.empty) lil

(** Main dataflow analysis *)
let dataflow_analysis f =
  Hashtbl.iter
    (fun ckind cand ->
      let wl =
        OrdPS.of_list (List.map (fun t -> fst t) (PTree.elements f.fn_code))
      in
      let card = OrdPS.cardinal wl in
      let preds = make_predecessors f.fn_code successors_instr in

      let dsafeCM_bv =
        round_robin f dsafe_tf wl card DsafeCM ckind cand preds
      in
      set_predicate_cand cand dsafeCM_bv DsafeCM;
      let earliestCM_bv =
        round_robin f earliest_tf wl card EarliestCM ckind cand preds
      in
      set_predicate_cand cand earliestCM_bv EarliestCM;
      compute_bwand cand DsafeCM EarliestCM InsertCM;

      set_predicate_cand cand (Bitv.create card false) Injured;
      let dsafeSR_bv =
        round_robin f dsafe_tf wl card DsafeSR ckind cand preds
      in
      set_predicate_cand cand dsafeSR_bv DsafeSR;
      let earliestSR_bv =
        round_robin f earliest_tf wl card EarliestSR ckind cand preds
      in
      set_predicate_cand cand earliestSR_bv EarliestSR;
      compute_bwand cand DsafeSR EarliestSR InsertSR;

      let update_bv = round_robin f update_tf wl card Update ckind cand preds in
      set_predicate_cand cand update_bv Update;
      compute_bwand cand Injured Update InsUpd;

      let critical_bv =
        round_robin f critical_tf wl card Critical ckind cand preds
      in
      set_predicate_cand cand critical_bv Critical;
      compute_bwand cand InsertSR Critical CritIns;

      let substcrit_bv =
        round_robin f substcrit_tf wl card SubstCrit ckind cand preds
      in
      set_predicate_cand cand substcrit_bv SubstCrit)
    candidates

let print_predicates f =
  Hashtbl.iter
    (fun ckind cand ->
      print_cand ckind cand;
      debug
        "\n\
         [DsafeCM;EarliestCM;InsertCM;DsafeSR;EarliestSR;InsertSR;Injured;Update;InsUpd;Critical;CritIns;SubstCrit]\n";
      List.iter
        (fun (n, _) ->
          let index = p2i_m1 n in
          let dsafeCM = Bitv.get (get_predicate_cand cand DsafeCM) index
          and earliestCM = Bitv.get (get_predicate_cand cand EarliestCM) index
          and insertCM = Bitv.get (get_predicate_cand cand InsertCM) index
          and dsafeSR = Bitv.get (get_predicate_cand cand DsafeSR) index
          and earliestSR = Bitv.get (get_predicate_cand cand EarliestSR) index
          and insertSR = Bitv.get (get_predicate_cand cand InsertSR) index
          and injured = Bitv.get (get_predicate_cand cand Injured) index
          and update = Bitv.get (get_predicate_cand cand Update) index
          and insupd = Bitv.get (get_predicate_cand cand InsUpd) index
          and critical = Bitv.get (get_predicate_cand cand Critical) index
          and critins = Bitv.get (get_predicate_cand cand CritIns) index
          and substcrit = Bitv.get (get_predicate_cand cand SubstCrit) index in
          debug "%d -> [%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b;\t%b]\n" (p2i n)
            dsafeCM earliestCM insertCM dsafeSR earliestSR insertSR injured
            update insupd critical critins substcrit)
        (List.sort
           (fun (a, _) (b, _) -> compare (p2i a) (p2i b))
           (PTree.elements f.fn_code)))
    candidates

(** Insert a new node in the CFG *)
let insert_node code inst ins_target entry =
  let new_pos = n2pi () in
  (* Insert it *)
  let preds = make_predecessors !code successors_instr in
  code := PTree.set new_pos inst !code;
  (* Change predecessors of original node to point on the new variable *)
  match PTree.get ins_target preds with
  | Some preds_list ->
      debug "preds of %d are [" (p2i ins_target);
      List.iter
        (fun p ->
          debug "%d " (p2i p);
          let inst = get_some @@ PTree.get p !code in
          let new_inst = change_successor ins_target new_pos inst in
          code := PTree.set p new_inst !code)
        preds_list;
      debug "]\n"
  | None ->
      assert (!entry = ins_target);
      entry := new_pos

(* Replace original candidates by a move using the new auxiliary variable *)
let replace_original_occurences code cand dst =
  List.iter
    (fun cand_pos ->
      (* Replace every original occurence by vaux *)
      let orig_cand = get_some @@ PTree.get cand_pos !code in
      let succ = List.hd (successors_instr orig_cand) in
      let target_dst = List.hd (get_regs_inst orig_cand) in
      let repl_inst = Iop (Omove, [ dst ], target_dst, succ) in
      code := PTree.set cand_pos repl_inst !code)
    (PSet.elements cand.lhs_s)

let get_update_assignment inj_inst succ h c1 c2 =
  match (c1, c2) with
  | Var _, Const c | Const c, Var _ | Const c, Const _ -> (
      match inj_inst with
      | Iop (inj, [ r ], _, _) ->
          let op = get_some @@ create_injuring_operator_rv (Const c) inj in
          Iop (op, [ h ], h, succ)
      | _ -> failwith "get_update_assignment: unsupported injuring assignment")
  | _, _ -> failwith "get_update_assignment: can't have two variables"

(*
(** Apply the code motion transformation based on previous analysis *)
let code_motion_app code entrypoint =
  let code_cm = ref code in
  let new_entry = ref entrypoint in
  let count_rep = ref 0 in
  Hashtbl.iter
    (fun ckind cand ->
      match ckind with
      | Mult2 (op, c1, c2) ->
          let dst = r2pi () in
          let insert_CM_bv = get_insert_cand cand false in
          debug "applying for candidate\n";
          print_cand ckind cand;
          (* For each valid InsertCM node *)
          Bitv.iteri_true
            (fun i ->
              count_rep := !count_rep + 1;
              let ins_target = i2p_p1 i in
              debug "bitv ind is %d; ins_target is %d\n" i (p2i ins_target);
              (* Make an auxiliary variable holding the candidate *)
              let vaux =
                Iop (op, [ get_rid_id c1; get_rid_id c2 ], dst, ins_target)
              in
              insert_node code_cm vaux ins_target new_entry)
            insert_CM_bv;
          replace_original_occurences code_cm cand dst)
    candidates;
  debug "LCM %d\n" !count_rep;
  (!code_cm, !new_entry)
*)

(** Apply the strength_reduction transformation based on previous analysis *)
let strength_reduction_app code entrypoint =
  let code_cm = ref code in
  let new_entry = ref entrypoint in
  let count_rep = ref 0 in
  Hashtbl.iter
    (fun ckind cand ->
      match ckind with
      | Mult2 (op, c1, c2) ->
          let dst = r2pi () in
          let insert_SR_bv = get_predicate_cand cand InsertSR in
          let insupd_bv = get_predicate_cand cand InsUpd in
          debug "applying for candidate\n";
          print_cand ckind cand;
          (* For each node *)
          Bitv.iteri
            (fun i insupd ->
              count_rep := !count_rep + 1;
              if insupd then (
                let ins_target = i2p_p1 i in
                debug "UPDATE bitv ind is %d; ins_target is %d\n" i
                  (p2i ins_target);
                let inj_inst = get_some @@ PTree.get ins_target !code_cm in
                (* Make an update variable *)
                let updinst =
                  get_update_assignment inj_inst ins_target dst c1 c2
                in
                insert_node code_cm updinst ins_target new_entry);
              if Bitv.get insert_SR_bv i then (
                let ins_target = if insupd then n2p () else i2p_p1 i in
                debug "INSERT bitv ind is %d; ins_target is %d\n" i
                  (p2i ins_target);
                (* Make an auxiliary variable holding the candidate *)
                let vaux =
                  Iop (op, [ get_rid_id c1; get_rid_id c2 ], dst, ins_target)
                in
                insert_node code_cm vaux ins_target new_entry))
            insupd_bv;
          replace_original_occurences code_cm cand dst)
    candidates;
  debug "LSR %d\n" !count_rep;
  (!code_cm, !new_entry)

let proto_test_manual f =
  Hashtbl.clear loop_vars;
  Hashtbl.clear candidates;
  (* TODO gourdinl add a real CompCert pass here *)
  (*let open StrengthRedExamples in*)
  (*let f = Renumber.transf_function example_knoop in*)
  let open LICMaux in
  let lil =
    PTree.elements
      (let _, _, l = inner_loops f in
       l)
  in

  init_loop_tbls lil;
  analyse_inner_loops f.fn_code vars_body_node lil;
  (*debug_flag := true;*)
  debug "Start debug SRproto...\n";
  print_loop_vars ();
  analyse_whole_function f detect_constants;
  analyse_whole_function f update_cands;
  print_constants ();
  print_candidates ();
  dataflow_analysis f;
  print_predicates f;
  find_last_node_reg (PTree.elements f.fn_code);
  print_code f.fn_code;
  (*debug_flag := true;*)
  (*let code_cm, entry_cm = code_motion_app f.fn_code f.fn_entrypoint in*)
  let code_sr, entry_sr = strength_reduction_app f.fn_code f.fn_entrypoint in
  let f' =
    {
      fn_sig = f.fn_sig;
      fn_params = f.fn_params;
      fn_stacksize = f.fn_stacksize;
      fn_code = code_sr;
      fn_entrypoint = entry_sr;
    }
  in
  print_code code_sr;
  (*debug_flag := false;*)
  Renumber.transf_function f'
