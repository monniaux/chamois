(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Cyril Six          Kalray                         *)
(*                                                             *)
(*  Copyright Kalray. Copyright VERIMAG. All rights reserved.  *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

open DebugPrint
open Registers

let with_destructor dtor stuff f =
  try let ret = f stuff in
      dtor stuff;
      ret
  with exn -> dtor stuff;
              raise exn;;

let with_out_channel chan f = with_destructor close_out chan f;;
let with_in_channel chan f = with_destructor close_in chan f;;

(** Schedule instructions on a synchronized pipeline
@author David Monniaux, CNRS, VERIMAG *)

type latency_constraint = {
    instr_from : int;
    instr_to : int;
    latency : int };;

type problem = {
  max_latency : int;
  resource_bounds : int array;
  live_regs_entry : Registers.Regset.t;
  typing : RTLtyping.regenv;
  reference_counting : ((Registers.reg, int * int) Hashtbl.t
                       * ((Registers.reg * bool) list array)) option;
  instruction_usages : int array array;
  latency_constraints : latency_constraint list;
  };;

let print_problem channel problem =
  (if problem.max_latency >= 0
   then Printf.fprintf channel "max makespan: %d\n" problem.max_latency);
  output_string channel "resource bounds:";
  (Array.iter (fun b -> Printf.fprintf channel " %d" b) problem.resource_bounds);
  output_string channel ";\n";
  (Array.iteri (fun i v ->
       Printf.fprintf channel "instr%d:" i;
       (Array.iter (fun b -> Printf.fprintf channel " %d" b) v);
       output_string channel ";\n") problem.instruction_usages);
  List.iter (fun instr ->
      Printf.fprintf channel "t%d - t%d >= %d;\n"
        instr.instr_to instr.instr_from instr.latency)
    problem.latency_constraints;;

let get_nr_instructions problem = Array.length problem.instruction_usages;;
let get_nr_resources problem = Array.length problem.resource_bounds;;

type solution = int array
type scheduler = problem -> solution option

(* DISABLED				    
(** Schedule the problem optimally by constraint solving using the Gecode solver. *)
external gecode_scheduler : problem -> solution option =
  "caml_gecode_schedule_instr";;
 *)
				     
let maximum_slot_used times =
  let maxi = ref (-1) in
  for i=0 to (Array.length times)-2
  do
    maxi := max !maxi times.(i)
  done;
  !maxi;;

let check_schedule (problem : problem) (times : solution) =
  let nr_instructions = get_nr_instructions problem in
  (if Array.length times <> nr_instructions+1
   then failwith
          (Printf.sprintf "check_schedule: %d times expected, got %d"
            (nr_instructions+1) (Array.length times)));
  (if problem.max_latency >= 0 && times.(nr_instructions)> problem.max_latency
   then failwith "check_schedule: max_latency exceeded");
  (Array.iteri (fun i time ->
       (if time < 0
        then failwith (Printf.sprintf "time[%d] < 0" i))) times);
  let slot_resources = Array.init ((maximum_slot_used times)+1)
                         (fun _ -> Array.copy problem.resource_bounds) in
  for i=0 to nr_instructions -1
  do
    let remaining_resources = slot_resources.(times.(i))
    and used_resources = problem.instruction_usages.(i) in
    for resource=0 to (Array.length used_resources)-1
    do
      let after = remaining_resources.(resource) - used_resources.(resource) in
      (if after < 0
       then failwith (Printf.sprintf "check_schedule: instruction %d exceeds resource %d at slot %d" i resource times.(i)));
      remaining_resources.(resource) <- after
    done
  done;
  List.iter (fun ctr ->
      if times.(ctr.instr_to) - times.(ctr.instr_from) < ctr.latency
      then failwith (Printf.sprintf "check_schedule: time[%d]=%d - time[%d]=%d < %d"
                       ctr.instr_to times.(ctr.instr_to)
                       ctr.instr_from times.(ctr.instr_from)
                       ctr.latency)
    ) problem.latency_constraints;;

let bound_max_time problem =
  let total = ref(Array.length problem.instruction_usages) in
  List.iter (fun ctr -> total := !total + ctr.latency) problem.latency_constraints;
  !total;;

let vector_less_equal a b =
  try
    Array.iter2 (fun x y ->
        if x>y
        then raise Exit) a b;
    true
  with Exit -> false;;

(* let vector_add a b =
 *   assert ((Array.length a) = (Array.length b));
 *   for i=0 to (Array.length a)-1
 *   do
 *     b.(i) <- b.(i) + a.(i)
 *   done;; *)

let vector_subtract a b =
  assert ((Array.length a) = (Array.length b));
  for i=0 to (Array.length a)-1
  do
    b.(i) <- b.(i) - a.(i)
  done;;

(* The version with critical path ordering is much better! *)
type list_scheduler_order =
  | INSTRUCTION_ORDER
  | CRITICAL_PATH_ORDER;;

let int_max (x : int) (y : int) =
  if x > y then x else y;;

let int_min (x : int) (y : int) =
  if x < y then x else y;;

let get_predecessors problem =
  let nr_instructions = get_nr_instructions problem in
  let predecessors = Array.make (nr_instructions+1) [] in
  List.iter (fun ctr ->
      predecessors.(ctr.instr_to) <-
        (ctr.instr_from, ctr.latency)::predecessors.(ctr.instr_to))
    problem.latency_constraints;
  predecessors;;

let get_successors problem =
  let nr_instructions = get_nr_instructions problem in
  let successors = Array.make nr_instructions [] in
  List.iter (fun ctr ->
      successors.(ctr.instr_from) <-
             (ctr.instr_to, ctr.latency)::successors.(ctr.instr_from))
    problem.latency_constraints;
  successors;;

let critical_paths successors =
  let nr_instructions = Array.length successors in
  let path_lengths =  Array.make nr_instructions (-1) in
  let rec compute i =
    if i=nr_instructions then 0 else
      match path_lengths.(i) with
      | -2 -> failwith "InstructionScheduler: the dependency graph has cycles"
      | -1 -> path_lengths.(i) <- -2;
              let x = List.fold_left
                        (fun cur (j, latency)-> int_max cur (latency+(compute j)))
                        1 successors.(i)
              in path_lengths.(i) <- x; x
      | x -> x
  in for i = nr_instructions-1 downto 0
     do
       ignore (compute i)
     done;
     path_lengths;;

let maximum_critical_path problem =
  let paths = critical_paths (get_successors problem) in
  Array.fold_left int_max 0 paths;;

let get_earliest_dates predecessors =
  let nr_instructions = (Array.length predecessors)-1 in
  let path_lengths =  Array.make (nr_instructions+1) (-1) in
  let rec compute i =
    match path_lengths.(i) with
    | -2 -> failwith "InstructionScheduler: the dependency graph has cycles"
    | -1 -> path_lengths.(i) <- -2;
            let x = List.fold_left
                      (fun cur (j, latency)-> int_max cur (latency+(compute j)))
                      0 predecessors.(i)
            in path_lengths.(i) <- x; x
    | x -> x
  in for i = 0 to nr_instructions
     do
       ignore (compute i)
     done;
     for i = 0 to nr_instructions - 1
     do
       path_lengths.(nr_instructions) <- int_max
	 path_lengths.(nr_instructions) (1 + path_lengths.(i))
     done;
     path_lengths;;

exception Unschedulable
        
let get_latest_dates deadline successors =
  let nr_instructions = Array.length successors
  and path_lengths = critical_paths successors in
  Array.init (nr_instructions + 1)
	     (fun i ->
	      if i < nr_instructions then
		let path_length = path_lengths.(i) in
		assert (path_length >= 1);
		(if path_length > deadline
                 then raise Unschedulable);
		deadline - path_length
	      else deadline);;
  
let priority_list_scheduler (order : list_scheduler_order)
      (problem : problem) :
      solution option =
  let nr_instructions = get_nr_instructions problem in
  let successors = get_successors problem
  and predecessors = get_predecessors problem
  and times = Array.make (nr_instructions+1) (-1) in

  let priorities = match order with
    | INSTRUCTION_ORDER -> None
    | CRITICAL_PATH_ORDER -> Some (critical_paths successors) in
  
  let module InstrSet =
    Set.Make (struct type t=int
                     let compare = match priorities with
                       | None -> (fun x y -> x - y)
                       | Some p -> (fun x y ->
                         (match p.(y)-p.(x) with
                          | 0 -> x - y
                          | z -> z))
              end) in

  let max_time = bound_max_time problem in
  let ready = Array.make max_time InstrSet.empty in
  Array.iteri (fun i preds ->
      if i<nr_instructions && preds=[]
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;
  
  let current_time = ref 0
  and current_resources = Array.copy problem.resource_bounds
  and earliest_time i =
    try
      let time = ref (-1) in
      List.iter (fun (j, latency) ->
          if times.(j) < 0
          then raise Exit
          else let t = times.(j) + latency in
               if t > !time
               then time := t) predecessors.(i);
      assert(!time >= 0);
      !time
    with Exit -> -1
  in
  
  let advance_time() =
    begin
      (if !current_time < max_time-1
      then
        begin
          Array.blit problem.resource_bounds 0 current_resources 0
            (Array.length current_resources);
          ready.(!current_time + 1) <-
            InstrSet.union (ready.(!current_time))
              (ready.(!current_time + 1));
          ready.(!current_time) <- InstrSet.empty;
        end);
      incr current_time
    end in

  let attempt_scheduling ready usages =
    let result = ref (-1) in
    try
      InstrSet.iter (fun i ->
          (* Printf.printf "trying scheduling %d\n" i;
        pr   int_vector usages.(i);
        print           _vector current_resources; *)
          if vector_less_equal usages.(i) current_resources
          then
            begin
              vector_subtract usages.(i) current_resources;
              result := i;
              raise Exit
            end) ready;
      -1
    with Exit -> !result in
  
  while !current_time < max_time
  do
    if (InstrSet.is_empty ready.(!current_time))
     then advance_time()
    else
      match attempt_scheduling ready.(!current_time)
              problem.instruction_usages with
    | -1 -> advance_time()
    | i ->
       begin
         assert(times.(i) < 0);
         times.(i) <- !current_time;
         ready.(!current_time) <- InstrSet.remove i (ready.(!current_time));
         List.iter (fun (instr_to, _) ->
             if instr_to < nr_instructions then
               match earliest_time instr_to with
               | -1 -> ()
               | to_time ->
                  ready.(to_time) <- InstrSet.add instr_to ready.(to_time))
           successors.(i);
         successors.(i) <- []
       end
  done;
  try
    let final_time = ref (-1) in
    for i=0 to nr_instructions-1
    do
      (if times.(i) < 0 then raise Exit);
      (if !final_time < times.(i)+1 then final_time := times.(i)+1)
    done;
    List.iter (fun (i, latency) ->
        let target_time = latency + times.(i) in
        if target_time > !final_time
        then final_time := target_time
      ) predecessors.(nr_instructions);
    times.(nr_instructions) <- !final_time;
    Some times
  with Exit -> None;;

let list_scheduler = priority_list_scheduler CRITICAL_PATH_ORDER;;

(* dummy code for placating ocaml's warnings *)
let _ = fun x -> priority_list_scheduler INSTRUCTION_ORDER x;;

(* an algorithm that gives a sequence with near optimally minimal
 * register usage *)
module Lineage =
  struct
    type lineage = { list: int list; back: int option }
    let make list =
      match List.rev list with
      | [] -> { list; back = None }
      | x :: _ -> { list; back = Some x }
    let to_list x = x.list
    let front x = match x.list with | x::_ -> Some x | [] -> None
    let back x = x.back
    let concat l = List.concat (List.map to_list l) |> make
  end;;

let dedup_dependencies deps =
  Array.map (fun dep_list ->
    let lat_map = Hashtbl.create 42 in
    List.iter (fun (inst, lat) ->
      match Hashtbl.find_opt lat_map inst with
      | Some lat' -> Hashtbl.replace lat_map inst (max lat lat')
      | None -> Hashtbl.add lat_map inst lat) dep_list;
    Hashtbl.to_seq lat_map |> List.of_seq) deps

module IS = Set.Make (Int)

let mris_scheduler (problem : problem) : solution option =
  let nr_instructions = get_nr_instructions problem in
  let successors = get_successors problem
  and times = Array.make (nr_instructions + 1) None in

  debug_flag := true;

  let _, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false in

  let latency_of instr_from instr_to =
    match List.find_opt (fun (i, _) -> i = instr_to) successors.(instr_from) with
    | Some (i, lat) -> lat
    | None -> 1 in

  let build_pred desc =
    let pred = Array.make (Array.length desc + 1) [] in
    Array.iteri (fun instr_from dsc ->
      List.iter (fun (instr_to, lat) ->
        pred.(instr_to) <- (instr_from, lat) :: pred.(instr_to)) dsc) desc;
    pred in
  let build_ddgs mentions successors =
    let defs = Hashtbl.create 42
    and desc = Array.make nr_instructions [] in
    Array.iteri (fun instr_to l ->
      List.iter (fun (r, arg) ->
        if arg then (* arg *)
          (match Hashtbl.find_opt defs r with
          | Some instr_from when instr_from < instr_to ->
              desc.(instr_from) <-
                (instr_to, latency_of instr_from instr_to) :: desc.(instr_from)
          | _ -> ())
        else (* dest *)
          Hashtbl.replace defs r instr_to) (List.rev l)) mentions;
    dedup_dependencies desc in
  let desc = build_ddgs mentions successors in

  (* adding *source* node to desc *)
(*
  let pred = build_pred desc in
  let no_pred = Array.fold_left (fun (i, acc) l ->
    (i + 1, if l = [] && i < nr_instructions then i :: acc else acc)) (0, []) pred |> snd in
  let desc = Array.concat [
    [|List.map (fun i -> (i + 1, 1)) no_pred|];
    Array.map (List.map (fun (inst, lat) -> (inst + 1, lat))) desc] in
*)
  
  (* desc_height has all dependencies *)
  let desc_height = dedup_dependencies successors in
(*
  let desc_height = Array.concat [
    [|List.map (fun i -> (i + 1, 1)) no_pred|];
    Array.map (List.map (fun (inst, lat) -> (inst + 1, lat))) desc_height] in
*)

  (* used for lineage formation *)
  let desc_copy = Array.copy desc in

  debug "\nsuccessors:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") successors;
  debug "desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug "desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;

  let ht = ref (critical_paths desc_height) in

  (* lineage formation *)
  let lineage_formation () =
    let no_lin = ref (Seq.ints 0 |>
(*       Seq.take (nr_instructions + 1) |> IS.of_seq) *)
      Seq.take nr_instructions |> IS.of_seq)
    and lin = ref []
    and recomp = ref false in

    while not (IS.is_empty !no_lin) do
      (* highest node not in lineage *)
      let vi = IS.fold (fun i (i_max, max) ->
        (* !arbitrary choice *)
        if !ht.(i) > max then
          (i, !ht.(i))
        else
          (i_max, max)) !no_lin (-1, 0) |> fst in
      (* start building lineage *)
      let l = ref [vi]
      and vi = ref vi in
      while (desc_copy.(!vi) <> []) && (IS.mem !vi !no_lin) do
        (* remove vj from lineage *)
        no_lin := IS.remove !vi !no_lin;
        (* get lowest descendant of vi *)
        let vj = List.fold_left (fun (i_min, min) (i, _) ->
          (* !arbitrary choice *)
          if !ht.(i) < min then
            (i, !ht.(i))
          else
            (i_min, min)) (-1, max_int) desc_copy.(!vi) |> fst in
        List.iter (fun (vk, _) -> if vk <> vj then
          (recomp := true;
          (if not (List.exists (fun (v, _) -> vj = v) desc.(vk)) then
            desc.(vk) <- (vj, 1) :: desc.(vk));
          (if not (List.exists (fun (v, _) -> vj = v) desc_height.(vk)) then
            desc_height.(vk) <- (vj, 1) :: desc_height.(vk)))) desc_copy.(!vi);
        (* add vj in lineage *)
        l := vj :: !l;
        vi := vj
      done;
      (* remove last instr from lineage *)
      no_lin := IS.remove !vi !no_lin;
      l := List.rev !l;
      if !recomp then
        (recomp := false;
        ht := critical_paths desc_height);
      lin :=  (Lineage.make !l) :: !lin
    done;
  !lin in

  debug "\nbefore lineage_formation:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;

  let lineages = lineage_formation () in

  debug "\nafter lineage_formation:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;

  debug "\nlineages:\n";
  List.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;

  let reaches desc s e =
    let q = Queue.create () in
    Queue.add s q;
    let rec bfs_loop visited =
      match Queue.take_opt q with
      | None -> false
      | Some v when v = e -> true
      | Some v ->
        bfs_loop (List.fold_left (fun visited (n, _) ->
          if not (IS.mem n visited) then
            (Queue.add n q;
            IS.add n visited)
          else visited) visited desc.(v)) in
    bfs_loop (IS.singleton s) in

  let s_set, e_set = List.fold_left (fun (s1, s2) l ->
    match Lineage.front l, Lineage.back l with
    | Some x1, Some x2 ->
        (IS.add x1 s1, IS.add x2 s2)
    | _ -> (s1, s2)) (IS.empty, IS.empty) lineages in

  let reach = Hashtbl.create 42 in
  IS.iter (fun s -> IS.iter (fun e ->
    Hashtbl.add reach (s, e) (reaches desc s e)) e_set) s_set;

  let reach_height = Hashtbl.copy reach in
  Hashtbl.iter (fun (s, e) b -> 
    if b = false then 
      Hashtbl.replace reach_height (s, e) (reaches desc_height s e)) reach;

  let lineage_fusion lineages =
    let module ESS =
      Set.Make (struct type t=int
        let compare = (fun x y ->
          (match (!ht.(x))-(!ht.(y)) with
          | 0 -> x - y
          | z -> z))
      end) in
    let rec loop lineages =
      let s_set, e_set = List.fold_left (fun (s1, s2) l ->
        match Lineage.front l, Lineage.back l with 
        | Some x1, Some x2 -> (ESS.add x1 s1, ESS.add x2 s2)
        | _ -> (s1, s2)) (ESS.empty, ESS.empty) lineages in 
      match List.find_map (fun c ->
        List.find_map (fun g ->
          if not (Hashtbl.find reach_height (c, g)) then
            let f = List.find (fun l ->
              match Lineage.front l with 
              | Some n -> n = c
              | _ -> false) lineages |> Lineage.back |> Option.get in
            let ds = List.find_all (fun l ->
              match Lineage.back l with
              | Some n -> n = g
              | None -> false) lineages in
            match (List.(map Lineage.front ds |> filter_map (Fun.id) |> to_seq) |> ESS.of_seq |>
              ESS.find_first_opt (fun d -> (Hashtbl.find reach (d, f)))) with
            | Some d -> Some (c, g, d, f)
            | None -> None
          else None
        ) (List.of_seq (ESS.to_seq e_set))) (List.of_seq (ESS.to_seq s_set)) with
      | Some (c, g, d, f) ->
          (* found R(c, g) = 0 & R(d, f) = 1 *)
          debug "found that R(%d, %d) = 0 and R(%d, %d) = 1\n" c g d f;
          (* change DDG *)
          desc.(g) <- (c, 1) :: desc.(g);
          desc_height.(g) <- (c, 1) :: desc_height.(g);
          ht := critical_paths desc_height;
          (* R(x,y) = 1 for all x in S that verify R(x,g) = 1, y in E that verify R(c,y) = 1 *)
          let all_x = ESS.filter (fun x -> Hashtbl.find reach (x, g)) s_set in
          let all_y = ESS.filter (fun y -> Hashtbl.find reach (c, y)) e_set in
          ESS.iter (fun s -> ESS.iter (fun e ->
            Hashtbl.replace reach (s, e) true;
            Hashtbl.replace reach_height (s, e) true) all_y) all_x;
          (* fusing lineages [d, g) and [c, f) *)
          let find_lin x y = List.find (fun l ->
            match Lineage.front l, Lineage.back l with
            | Some x1, Some x2 -> (x1 = x && x2 = y)
            | _ -> false) lineages in
          debug "fusing lineage [%d, %d) with [%d, %d)\n" d g c f;
          let dg = find_lin d g in
          let cf = find_lin c f in
          loop ((Lineage.concat [dg; cf])::(List.filter (fun l ->
            match Lineage.front l, Lineage.back l with
            | Some x1, Some x2 -> not ((x1 = d && x2 = g) || (x1 = c && x2 = f))
            | _, _ -> assert false) lineages))
      | None -> lineages in
    let lineages = loop lineages in
    lineages in

  debug "\nperforming lineage_fusion...\n";
  let lineages = lineage_fusion lineages in

  debug "\nafter lineage_fusion:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug " desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;
  debug "\nlineages:\n";
  List.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;

  (* generating LIG *)
  let neighbors i_l lineages =
    List.filter (fun (_, l') ->
      let lf, l'f = Lineage.front lineages.(i_l), Lineage.front l'
      and lb, l'b = Lineage.back lineages.(i_l), Lineage.back l' in
      match lf, l'f, lb, l'b with
      | Some lf, Some l'f, Some lb, Some l'b ->
          (lf <> l'f || lb <> l'b) &&
          (Hashtbl.find reach (lf, l'b)) &&
          (Hashtbl.find reach (l'f, lb))
      | _, _, _, _ -> false) (Array.mapi (fun i x -> (i, x)) lineages |> Array.to_list)
      |> List.map fst in
  let degree n graph = List.length graph.(n) in

  (* transforming lineage to array for easier graph manipulation *)
  let lineages = Array.of_list lineages in
  let lig = Array.mapi (fun i l -> neighbors i lineages) lineages in

  debug "\nLIG:\n";
  Array.iteri (fun n neighbors ->
    debug " [%d; %d) ->" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)));
    List.iter (fun n ->
      debug " [%d; %d)" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))) neighbors;
    debug " degree: %d\n" (degree n lig);
  ) lig;

  (* maximum cardinality search (MCS) *)
  (* gives a good ordering for greedy graph coloring *)
  let mcs lig =
    let n = Array.length lig in
    let lig = Array.copy lig in
    let lambda = Hashtbl.create 42 in
    Hashtbl.add_seq lambda (Seq.ints 0 |> Seq.take n |> Seq.map (fun i -> (i, 0)));
    let lambda_max () =
      let start = 
        match Hashtbl.to_seq lambda |> Seq.find (fun (k, _) -> lig.(k) <> []) with
        | None -> Hashtbl.to_seq lambda |> Seq.uncons |> Option.get |> fst
        | Some (k, v) -> (k, v) in
      Hashtbl.fold (fun k v (max_k, max_v) ->
        if v > max_v && lig.(k) <> [] then (k, v) else (max_k, max_v)) lambda start |> fst in
    let delete_node v =
      lig.(v) <- [];
      Array.iteri (fun i l -> lig.(i) <- List.filter (fun u -> u <> v) l) lig; in
    Seq.fold_left (fun acc i ->
      let v = lambda_max () in
      Hashtbl.remove lambda v;
      List.iter (fun u -> 
        let k = Hashtbl.find lambda u in
        Hashtbl.replace lambda u (k + 1)) lig.(v);
      delete_node v;
      v::acc) [] (Seq.ints 0 |> Seq.take n) |> List.rev in

  let ordering = mcs lig in

  debug "\nMCS ordering for LIG:";
  List.iter (fun n -> 
    debug " [%d; %d)" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))) ordering;
  debug "\n";

  (* sometimes instructions don't be colored because they have no dependency (e.g. Nop) *)
  let color_lig_greedy lig ordering =
    let n = Array.length lig in
    let coloring = Array.make n None in
    List.iter (fun v ->
      let c_n = List.fold_left (fun s u -> 
        match coloring.(u) with
        | Some c -> IS.add c s
        | None -> s) IS.empty lig.(v) in
      let c = Seq.find (fun c -> not (IS.mem c c_n)) (Seq.ints 0) in 
      coloring.(v) <- c) ordering;
    coloring in

  (* coloring the LIG *)
  (* TODO: graph coloring should take in account the register classes *)
  let colors = color_lig_greedy lig ordering in
  debug "\ncoloring for LIG:\n";
  Array.iteri (fun n c ->
    debug " [%d; %d) -> %s\n" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))
    (match c with 
    | Some c -> Printf.sprintf "Some %d" c | None -> "None")) colors;

  (* format lineages *)
(*
  let lineages = Array.map (fun l ->
    Lineage.make (List.filter_map (fun i ->
      if i = 0 then None else Some (i - 1)) (Lineage.to_list l))) lineages in
*)

  let lineages_color = Array.combine lineages colors in
  let inst_color = Array.make nr_instructions None in
  let apply_color lineages_color inst_color =
    let lineages_color = Array.to_list lineages_color in
    let rec loop = function
      | [] -> ()
      | l ->
          let to_color = List.map (fun (l, c) -> (Lineage.to_list l |> List.hd, c)) l in
          List.iter (fun (i, c) ->
            if Option.is_none inst_color.(i) then
              inst_color.(i) <- c) to_color;
          let others = List.filter_map (fun (l, c) ->
            match Lineage.to_list l with | x :: y :: l -> Some (Lineage.make (y :: l), c) | _ -> None) l in
          loop others in
    loop lineages_color in
  apply_color lineages_color inst_color;

  debug "\nafter coloring:\n";
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug " desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;
  debug "\nlineages:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;
  debug "\nlineages_color:\n";
  Array.iteri (fun i (l, c) ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug ", color: %s\n"
      (match c with | None -> "None" | Some c -> Printf.sprintf "Some %d" c)) lineages_color;

  let s_set = Array.fold_left (fun s (l, _) ->
    match Lineage.front l with
    | Some x -> IS.add x s
    | None -> s) IS.empty lineages_color
  and e_set = Array.fold_left (fun s (l, _) ->
    match Lineage.back l with
    | Some x -> IS.add x s
    | None -> s) IS.empty lineages_color
  and e_colors = Hashtbl.create 42 in
  Array.iter (fun (l, c) ->
    match List.find_opt (fun x -> IS.mem x e_set) (Lineage.to_list l |> List.rev) with
    | None -> ()
    | Some e ->
    match c, Hashtbl.find_opt e_colors e with
    | Some c, Some c_s -> Hashtbl.replace e_colors e (IS.add c c_s)
    | Some c, None -> Hashtbl.add e_colors e (IS.singleton c)
    | _ -> ()) lineages_color;
    (* this is not very correct, sometimes end of lineage assigns registers *)
(*   let inst_color = Array.mapi (fun i c -> if IS.mem i e_set then None else c) inst_color in *)

  debug "\ns_set:";
  IS.iter (debug " %d") s_set;
  debug "\ne_set:";
  IS.iter (debug " %d") e_set;
  debug "\ne_colors:\n";
  Hashtbl.iter (fun k v ->
    debug " .(%d):" k;
    IS.iter (debug " %d") v;
    debug "\n") e_colors;
  debug "\ninst_color:\n";
  Array.iteri (fun i c ->
    debug "  .(%d): %s\n" i (match c with | None -> "None" | Some c -> Printf.sprintf "Some %d" c)) inst_color;
  debug "\n";

  (* restore scheduling variables *)
(*   Array.blit (Array.map (List.map (fun (i, l) -> (i - 1, l))) desc_height) 1 successors 0 nr_instructions; *)
  let successors = desc_height in
  let predecessors = build_pred successors in
  let priorities = critical_paths successors in
  let nr_colors = (List.fold_left max 0 (List.filter_map Fun.id (Array.to_list inst_color))) + 1 in
  let reg_available = ref IS.(empty |> add_seq (Seq.ints 0 |> Seq.take nr_colors)) in

  debug "successors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") successors;
  debug "predecessors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") predecessors;
  debug "priorities:\n";
  Array.iteri (fun i t ->
    debug " .(%d): %d\n" i t) priorities;

  let module InstrSet =
    Set.Make (struct type t=int
      let compare = (fun x y ->
        (match priorities.(y)-priorities.(x) with
        | 0 -> x - y
        | z -> z))
        end) in

  let max_time = bound_max_time problem in
  let ready = Array.make max_time InstrSet.empty in
  Array.iteri (fun i preds ->
      if i<nr_instructions && preds=[]
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;

  let current_time = ref 0
  and current_resources = Array.copy problem.resource_bounds in
  let earliest_time i =
    try List.fold_left (fun t (j, latency) ->
      match t, times.(j) with
      | _, None -> raise Exit
      | None, Some tj -> Some (tj + latency)
      | Some t, Some tj -> Some (max t (tj + latency))) None predecessors.(i)
    with Exit -> None
  and advance_time () =
    if !current_time < max_time - 1 then
      (Array.blit problem.resource_bounds 0 current_resources 0
        (Array.length current_resources);
      ready.(!current_time + 1) <-
        InstrSet.union (ready.(!current_time))
          (ready.(!current_time + 1));
      ready.(!current_time) <- InstrSet.empty);
    incr current_time
  (* use_i has been precomputed *)
  and update_resources i usages =
    (* update hardware resources *)
    vector_subtract usages.(i) current_resources in
  let attempt_scheduling ready usages =
    debug "\n\ntime: %d" !current_time;
    debug "\nready set: ";
    InstrSet.iter (fun i -> debug "%d " i) ready;
    let result = ref None in
    try
      (InstrSet.iter (fun i ->
        if vector_less_equal usages.(i) current_resources
        then let reg_i = inst_color.(i) in
        let _ = debug "\n\nrequested register: %s for instr: %d" (match reg_i with | Some r -> Printf.sprintf "Some %d" r | None -> "None") i in
        let _ = debug "\navailable registers:" in
        let _ = Seq.iter (debug " %d") (IS.to_seq !reg_available) in
        let _ = debug "\n" in
        if ((not (IS.mem i s_set)) ||
          (match reg_i with | Some reg_i -> IS.mem reg_i !reg_available | None -> true))
        then
          (update_resources i usages;
          (match reg_i with
          | Some reg_i ->
              debug "\nregister %d is now used" reg_i;
              reg_available := IS.remove reg_i !reg_available
          | None -> ());
          if IS.mem i e_set then
            (let freed_regs = Hashtbl.find e_colors i in
            debug "\nfreeing regs:";
            IS.iter (debug " %d") freed_regs;
            reg_available := IS.add_seq (IS.to_seq freed_regs) !reg_available);
          result := Some i;
          raise Exit)) ready;
      None)
    with Exit -> !result in

  while !current_time < max_time do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time ()
    else
      match attempt_scheduling ready.(!current_time)
        problem.instruction_usages
      with
      | None -> advance_time ()
      | Some i ->
        (debug "\nissuing instruction: %d" i;
        assert(times.(i) = None);
        times.(i) <- Some !current_time;
        ready.(!current_time) <- InstrSet.remove i ready.(!current_time);
        List.iter (fun (instr_to, _) ->
          if instr_to < nr_instructions then
            match earliest_time instr_to with
            | None -> ()
            | Some to_time ->
                (debug "\nforwarding instr %d to time %d" instr_to to_time;
                ready.(to_time) <- InstrSet.add instr_to ready.(to_time)))
          successors.(i);
          successors.(i) <- [])
  done;

  debug_flag := false;

  try
    let final_time = ref (-1) in
    for i=0 to nr_instructions-1
    do
      match times.(i) with
      | None -> raise Exit
      | Some itime ->
          if !final_time < itime + 1 then final_time := itime + 1;
    done;
    List.iter (fun (i, latency) ->
      let itime = Option.get times.(i) in
      let target_time = latency + itime in
      if target_time > !final_time
      then final_time := target_time) predecessors.(nr_instructions);
    times.(nr_instructions) <- Some !final_time;
    Some (Array.map (Option.get) times)
  with Exit -> None;;

(*
let mris_scheduler (problem : problem) : solution option =
  let nr_instructions = get_nr_instructions problem in
  let successors = get_successors problem
  and times = Array.make (nr_instructions + 1) None in
  let live_regs_entry = problem.live_regs_entry in

  debug_flag := true;

  (* TODO: try messing with the cost of dependencies:
           - 0 for added dependencies
           - 1 for added dependencies
           - max cost for added dependencies
           - only 1 for dependency cost (of any kind) *)

  (* NO: there are useless LOAD/STORE deps *)
  (* desc is like successors but with source and sink nodes added for live-ins/out *)
  (* and is deduped of successors *)
  (* ITS NOT COMPLETELY USELESS *)
(*
  let live_out_n = nr_instructions + 1 in
  let desc' = Array.mapi (fun i s ->
    match s with
    | [] -> []
    | l -> List.filter_map (fun (inst, lat) -> 
        if lat <> 0 then Some (inst + 1, lat + 1) else None) l) (dedup_dependencies successors) in
  let live_in_succ = Array.fold_left (fun (i, l) pred ->
    match pred with
    | [] -> (i + 1, (i + 1, 1) :: l)
    | _ -> (i + 1, l)) (0, []) (Array.sub (dedup_dependencies predecessors) 0 nr_instructions) |> snd in
  let source_node = [|live_in_succ|] in
  let sink_node = [|[]|] in
  let desc = Array.concat [source_node; desc'; sink_node] in
  let desc_copy = Array.copy desc in
  let ht = ref (critical_paths desc) in
*)
  let _, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false in

  debug "mentions:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (r, arg) ->
      debug " (%d, %s)" (RTLcommonaux.p2i r) (if arg then "arg" else "dest")) l;
    debug "\n") mentions;

  let latency_of instr_from instr_to =
    match List.find_opt (fun (i, _) -> i = instr_to) successors.(instr_from) with
    | Some (i, lat) -> lat
    | None -> 1 in

  (* TODO: remove the latencies in desc, as it only remains relevant in desc_height *)
  let build_ddgs mentions successors =
    let defs = Hashtbl.create 42
    and uses = Hashtbl.create 42
    and desc = Array.make (nr_instructions + 2) [] in
    Array.iteri (fun instr_to l ->
      List.iter (fun (r, arg) ->
        if arg then (* arg *)
          (Hashtbl.replace uses r (match Hashtbl.find_opt uses r with
          | Some instr_from_list -> instr_to :: instr_from_list
          | None -> [instr_to]);
          match Hashtbl.find_opt defs r with
          | Some instr_from when instr_from < instr_to ->
              desc.(instr_from + 1) <-
                (instr_to + 1, latency_of instr_from instr_to) :: desc.(instr_from + 1)
          | _ ->
              (if Regset.mem r live_regs_entry then
                desc.(0) <- (instr_to + 1, 1) :: desc.(0)))
        else (* dest *)
          (Hashtbl.remove uses r;
          Hashtbl.replace defs r instr_to)) (List.rev l)) mentions;
    let no_desc = IS.(diff
        (empty |> add_seq (Hashtbl.to_seq_keys defs |> Seq.map RTLcommonaux.p2i))
        (empty |> add_seq (Hashtbl.to_seq_keys uses |> Seq.map RTLcommonaux.p2i)) |>
      to_seq) |> Seq.filter_map (fun r -> Hashtbl.find_opt defs (RTLcommonaux.i2p r)) |> List.of_seq in
    let desc_height = Array.copy desc in
    Array.blit (Array.map (List.map (fun (i, l) -> (i + 1, l))) successors) 0 desc_height 1 nr_instructions;
    List.iter (fun instr ->
      desc.(instr + 1) <- (nr_instructions + 1, 1) :: desc.(instr + 1);
      desc_height.(instr + 1) <- (nr_instructions + 1, 1) :: desc_height.(instr + 1)) no_desc;
    let desc = dedup_dependencies desc in
    let desc_height = dedup_dependencies desc_height in
    desc, desc_height in
  let desc, desc_height = build_ddgs mentions successors in
  let desc_copy = Array.copy desc in

  debug "\nsuccessors:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") successors;
  debug "desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug "desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;

  let ht = ref (critical_paths desc_height) in

  (* lineage formation *)
  let lineage_formation () =
    let no_lin = ref (Seq.ints 0 |>
      Seq.take (nr_instructions + 1) |> IS.of_seq)
    and lin = ref []
    and recomp = ref false in

    while not (IS.is_empty !no_lin) do
      (* highest node not in lineage *)
      let vi = IS.fold (fun i (i_max, max) ->
        (* !arbitrary choice *)
        if !ht.(i) > max then
          (i, !ht.(i))
        else
          (i_max, max)) !no_lin (-1, 0) |> fst in
      (* start building lineage *)
      let l = ref [vi]
      and vi = ref vi in
      while (desc_copy.(!vi) <> []) && (IS.mem !vi !no_lin) do
        (* remove vj from lineage *)
        no_lin := IS.remove !vi !no_lin;
        (* get lowest descendant of vi *)
        let vj = List.fold_left (fun (i_min, min) (i, _) ->
          (* !arbitrary choice *)
          if !ht.(i) < min then
            (i, !ht.(i))
          else
            (i_min, min)) (-1, max_int) desc_copy.(!vi) |> fst in
        List.iter (fun (vk, _) -> if vk <> vj then
          (recomp := true;
          if vk <> (nr_instructions + 1) then
            ((if not (List.exists (fun (v, _) -> vj = v) desc.(vk)) then
              desc.(vk) <- (vj, 1) :: desc.(vk));
            (if not (List.exists (fun (v, _) -> vj = v) desc_height.(vk)) then
              desc_height.(vk) <- (vj, 1) :: desc_height.(vk))))) desc_copy.(!vi);
        (* add vj in lineage *)
        l := vj :: !l;
        vi := vj
      done;
      (* remove last instr from lineage *)
      no_lin := IS.remove !vi !no_lin;
      l := List.rev !l;
      if !recomp then
        (recomp := false;
        ht := critical_paths desc_height);
      lin :=  (Lineage.make !l) :: !lin
    done;
  !lin in

  debug "\nbefore lineage_formation:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;

  let lineages = lineage_formation () in

  debug "\nafter lineage_formation:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;

  debug "\nlineages:\n";
  List.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;

  let reaches desc s e =
    let q = Queue.create () in
    Queue.add s q;
    let rec bfs_loop visited =
      match Queue.take_opt q with
      | None -> false
      | Some v when v = e -> true
      | Some v ->
        bfs_loop (List.fold_left (fun visited (n, _) ->
          if not (IS.mem n visited) then
            (Queue.add n q;
            IS.add n visited)
          else visited) visited desc.(v)) in
    bfs_loop (IS.singleton s) in

  let s_set, e_set = List.fold_left (fun (s1, s2) l ->
    match Lineage.front l, Lineage.back l with
    | Some x1, Some x2 ->
        (IS.add x1 s1, IS.add x2 s2)
    | _ -> (s1, s2)) (IS.empty, IS.empty) lineages in

  let reach = Hashtbl.create 42 in
  IS.iter (fun s -> IS.iter (fun e ->
    Hashtbl.add reach (s, e) (reaches desc s e)) e_set) s_set;
(*
  debug "\nreach:\n";
  Hashtbl.iter (fun (f, t) b ->
    debug " (%d, %d) -> %b\n" f t b) reach;
*)

  let reach_height = Hashtbl.copy reach in
  Hashtbl.iter (fun (s, e) b -> 
    if b = false then 
      Hashtbl.replace reach_height (s, e) (reaches desc_height s e)) reach;
(*
  debug "\nreach_height:\n";
  Hashtbl.iter (fun (f, t) b ->
    debug " (%d, %d) -> %b\n" f t b) reach_height;
*)

(*
  let lineage_fusion_v2 lineages =
    () in
*)
(*
    let traverse_graph desc =
      let module NM = Set.Make (struct type t=int
        let compare = (fun x y ->
          (match (!ht.(y))-(!ht.(x)) with
          | 0 -> y - x
          | z -> z))
      end) in
      let build_pred desc =
        let pred = Array.make (Array.length desc + 1) [] in
        Array.iteri (fun instr_from dsc ->
          List.iter (fun (instr_to, lat) ->
            pred.(instr_to) <- (instr_from, lat) :: pred.(instr_to)) dsc) desc;
        pred in
      let pred = build_pred desc in
      let rec loop n visited =
        match desc.(n) with
        | _ when IS.mem n visited ->
            ([], visited)
        | [] ->
            let visited = IS.add n visited in
            ([n], visited)
        | l -> 
            let visited = IS.add n visited in
            let s = List.fold_left (fun s (e, _) -> NM.add e s) NM.empty l in
            NM.fold (fun n (acc, visited) ->
              let l, visited = loop n visited in
              (acc @ l), visited) s ([n], visited) in
      Array.fold_left (fun (i, acc) l -> (i + 1, if i < Array.length desc && l = [] then (i :: acc) else acc)) (0, []) pred |> snd |>
      List.fold_left (fun acc n -> (loop n IS.empty |> fst) :: acc) [] in
    traverse_graph desc in
*)


(*
    let module ESM = Map.Make (struct type t=int
        let compare = (fun x y ->
          (match (!ht.(x))-(!ht.(y)) with
          | 0 -> x - y
          | z -> z))
      end) in
    let s_map, e_map = List.fold_left (fun (m1, m2) l ->
      match Lineage.front l, Lineage.back l with 
      | Some x1, Some x2 ->
          (ESM.add x1 l m1, ESM.add x2 (match ESM.find_opt x2 m2 with 
          | Some ll -> (l :: ll)
          | None -> [l]) m2)
      | _ -> (m1, m2)) (ESM.empty, ESM.empty) lineages in 
    let reach = Hashtbl.create 42 in
    let reach_height = Hashtbl.create 42 in
    ESM.iter (fun s _ -> ESM.iter (fun e _ ->
      Hashtbl.add reach (s, e) (reaches desc s e);
      Hashtbl.add reach_height (s, e) (reaches desc_height s e)) e_map) s_map;
    let precomp_cgdf =
      ESM.fold (fun c lc acc ->
        let f = Lineage.back lc |> Option.get in
        ESM.fold (fun g lg acc ->
          let ds = List.map (fun n -> Lineage.front n |> Option.get) lg in
          List.fold_left (fun acc d ->
            if g <> (nr_instructions + 1) && (Hashtbl.find reach (d, f)) && not (Hashtbl.find reach_height (c, g)) then
              (c, g, d, f) :: acc
            else acc) acc ds) e_map acc) s_map [] in
    List.iter (fun (c, g, d, f) -> debug "precomp_cgdf: R(%d, %d) = 0 and R(%d,%d) = 1\n" c g d f) (List.rev precomp_cgdf);
    () in
*)

  let lineage_fusion lineages =
    let module ESS =
      Set.Make (struct type t=int
        let compare = (fun x y ->
          (match (!ht.(x))-(!ht.(y)) with
          | 0 -> x - y
          | z -> z))
      end) in
    let rec loop lineages =
      let s_set, e_set = List.fold_left (fun (s1, s2) l ->
        match Lineage.front l, Lineage.back l with 
        | Some x1, Some x2 -> (ESS.add x1 s1, ESS.add x2 s2)
        | _ -> (s1, s2)) (ESS.empty, ESS.empty) lineages in 
      match List.find_map (fun c ->
        List.find_map (fun g ->
          if g <> (nr_instructions + 1) && not (Hashtbl.find reach_height (c, g)) then
(*           if g <> (nr_instructions + 1) && not (reaches desc_height c g) then *)
            let f = List.find (fun l ->
              match Lineage.front l with 
              | Some n -> n = c
              | _ -> false) lineages |> Lineage.back |> Option.get in
            let ds = List.find_all (fun l ->
              match Lineage.back l with
              | Some n -> n = g
              | None -> false) lineages in
            match (List.(map Lineage.front ds |> filter_map (Fun.id) |> to_seq) |> ESS.of_seq |>
              ESS.find_first_opt (fun d -> (Hashtbl.find reach (d, f)))) with
(*               ESS.find_first_opt (fun d -> (reaches desc d f))) with *)
            | Some d -> Some (c, g, d, f)
            | None -> None
          else None
        ) (List.of_seq (ESS.to_seq e_set))) (List.of_seq (ESS.to_seq s_set)) with
      | Some (c, g, d, f) ->
          debug "found that R(%d, %d) = 0 and R(%d, %d) = 1\n" c g d f;
          (* change DDG *)
          desc.(g) <- (c, 1) :: desc.(g);
          desc_height.(g) <- (c, 1) :: desc_height.(g);
          ht := critical_paths desc_height;
          (* R(x,y) = 1 for all x in S that verify R(x,g) = 1, y in E that verify R(c,y) = 1 *)
          let all_x = ESS.filter (fun x -> Hashtbl.find reach (x, g)) s_set in
          let all_y = ESS.filter (fun y -> Hashtbl.find reach (c, y)) e_set in
          ESS.iter (fun s -> ESS.iter (fun e ->
            Hashtbl.replace reach (s, e) true;
            Hashtbl.replace reach_height (s, e) true) all_y) all_x;
          (* fusing lineages [d, g) and [c, f) *)
          let find_lin x y = List.find (fun l ->
            match Lineage.front l, Lineage.back l with
            | Some x1, Some x2 -> (x1 = x && x2 = y)
            | _ -> false) lineages in
          debug "fusing lineage [%d, %d) with [%d, %d)\n" d g c f;
          let dg = find_lin d g in
          let cf = find_lin c f in
          loop ((Lineage.concat [dg; cf])::(List.filter (fun l ->
            match Lineage.front l, Lineage.back l with
            | Some x1, Some x2 -> not ((x1 = d && x2 = g) || (x1 = c && x2 = f))
            | _, _ -> assert false) lineages))
      | None -> lineages in
    let lineages = loop lineages in
    lineages in

  (* lineage fusion *)
(*
  let lineage_fusion lineages =
    let rec loop lineages =
      let nr = Hashtbl.fold (fun e b l ->
        if not b then e :: l else l) reach [] in
      if nr = [] then lineages
      (* !arbitrary choice *)
      else (match List.find_map (fun (c, g) ->
        let f = Hashtbl.find se_map c in
        let ds = Hashtbl.find es_map g in
        match IS.find_first_opt (fun d ->
          Hashtbl.mem reach (d, f) && Hashtbl.find reach (d, f)) ds with
        | Some d -> Some (c, g, d, f)
        | None -> None) nr with
        | Some (c, g, d, f) when g <> (nr_instructions + 1) ->
            (* R(c,g) = 0 and R(d,f) = 1 *)
            assert (not (Hashtbl.find reach (c, g)) && Hashtbl.find reach (d, f));
            debug "found that R(%d, %d) = 0 and R(%d,%d) = 1\n" c g d f;
            (* remove unnecessary values, update DDG, heights and fuse lineage *)
            (* update lineage start/end maps *)
            Hashtbl.replace se_map d f;
            let es_entry = IS.add d (Hashtbl.find es_map f) in
            Hashtbl.replace es_map f es_entry;
            Hashtbl.remove se_map c;
            s_set := IS.remove c !s_set;
            let es_entry = IS.remove d (Hashtbl.find es_map g) in
            (if IS.is_empty es_entry then 
              (Hashtbl.remove es_map g;
              e_set := IS.remove g !e_set)
            else Hashtbl.replace es_map g es_entry);
            desc.(g) <- (c, 1) :: desc.(g);
            desc_height.(g) <- (c, 1) :: desc_height.(g);
            (* recompute reachability *)
            Hashtbl.reset reach;
            IS.iter (fun s -> IS.iter (fun e ->
              Hashtbl.add reach (s, e) (reaches desc s e)) !e_set) !s_set;
            (* fusing lineage *)
            let find_lin x y = List.find (fun l ->
              match Lineage.front l, Lineage.back l with
              | Some x1, Some x2 -> (x1 = x && x2 = y)
              | _ -> false) lineages in
            debug "fusing lineage [%d, %d) with [%d, %d)\n" d g c f;
            let dg = find_lin d g in
            let cf = find_lin c f in
            loop ((Lineage.concat [dg; cf])::(List.filter (fun l ->
              match Lineage.front l, Lineage.back l with
              | Some x1, Some x2 -> not ((x1 = d && x2 = g) || (x1 = c && x2 = f))
              | _, _ -> assert false) lineages))
        | _ ->
            debug "non-reachable nodes could not have a valid lineage to merge with\n";
            debug "reach:\n";
            Hashtbl.iter (fun (f, t) b ->
              debug " (%d, %d) -> %b\n" f t b) reach;
            lineages) in
    let r = loop lineages in
    (* recompute heights, because the augmented graph changed *)
    ht := critical_paths desc_height;
    r in
*)
  debug "\nperforming lineage_fusion...\n";

  let lineages = lineage_fusion lineages in

  debug "\nafter lineage_fusion:\n";
  debug " ht:\n";
  Array.iteri (debug "  .(%d): %d\n") !ht;
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug " desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;
  debug "\nlineages:\n";
  List.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;

  (* generating LIG *)
  let neighbors i_l lineages =
    List.filter (fun (_, l') ->
      let lf, l'f = Lineage.front lineages.(i_l), Lineage.front l'
      and lb, l'b = Lineage.back lineages.(i_l), Lineage.back l' in
      match lf, l'f, lb, l'b with
      | Some lf, Some l'f, Some lb, Some l'b ->
          (lf <> l'f || lb <> l'b) &&
(*
            (Hashtbl.find reach (lf, l'b)) &&
            (Hashtbl.find reach (l'f, lb))
*)
          reaches desc lf l'b &&
          reaches desc l'f lb
      | _, _, _, _ -> false) (Array.mapi (fun i x -> (i, x)) lineages |> Array.to_list)
      |> List.map fst in
  let degree n graph = List.length graph.(n) in

  (* transforming lineage to array for easier graph manipulation *)
  let lineages = Array.of_list lineages in
  let lig = Array.mapi (fun i l -> neighbors i lineages) lineages in

  debug "\nLIG:\n";
  Array.iteri (fun n neighbors ->
    debug " [%d; %d) ->" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)));
    List.iter (fun n ->
      debug " [%d; %d)" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))) neighbors;
    debug " degree: %d\n" (degree n lig);
  ) lig;

  (* maximum cardinality search (MCS) *)
  (* gives a good ordering for greedy graph coloring *)
  let mcs lig =
    let n = Array.length lig in
    let lig = Array.copy lig in
    let lambda = Hashtbl.create 42 in
    Hashtbl.add_seq lambda (Seq.ints 0 |> Seq.take n |> Seq.map (fun i -> (i, 0)));
    let lambda_max () =
      let start = 
        match Hashtbl.to_seq lambda |> Seq.find (fun (k, _) -> lig.(k) <> []) with
        | None -> Hashtbl.to_seq lambda |> Seq.uncons |> Option.get |> fst
        | Some (k, v) -> (k, v) in
      Hashtbl.fold (fun k v (max_k, max_v) ->
        if v > max_v && lig.(k) <> [] then (k, v) else (max_k, max_v)) lambda start |> fst in
    let delete_node v =
      lig.(v) <- [];
      Array.iteri (fun i l -> lig.(i) <- List.filter (fun u -> u <> v) l) lig; in
    Seq.fold_left (fun acc i ->
      let v = lambda_max () in
      Hashtbl.remove lambda v;
      List.iter (fun u -> 
        let k = Hashtbl.find lambda u in
        Hashtbl.replace lambda u (k + 1)) lig.(v);
      delete_node v;
      v::acc) [] (Seq.ints 0 |> Seq.take n) |> List.rev in

  let ordering = mcs lig in

  debug "\nMCS ordering for LIG:";
  List.iter (fun n -> 
    debug " [%d; %d)" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))) ordering;
  debug "\n";

  (* sometimes instructions don't be colored because they have no dependency (e.g. Nop) *)
  let color_lig_greedy lig ordering =
    let n = Array.length lig in
    let coloring = Array.make n None in
    List.iter (fun v ->
      let c_n = List.fold_left (fun s u -> 
        match coloring.(u) with
        | Some c -> IS.add c s
        | None -> s) IS.empty lig.(v) in
      let c = Seq.find (fun c -> not (IS.mem c c_n)) (Seq.ints 0) in 
      coloring.(v) <- c) ordering;
    coloring in

  (* coloring the LIG *)
  (* TODO: graph coloring should take in account the register classes *)
  let colors = color_lig_greedy lig ordering in
  debug "\ncoloring for LIG:\n";
  Array.iteri (fun n c ->
    debug " [%d; %d) -> %s\n" (Option.get (Lineage.front lineages.(n))) (Option.get (Lineage.back lineages.(n)))
    (match c with 
    | Some c -> Printf.sprintf "Some %d" c | None -> "None")) colors;

  let desc_height = Array.to_list (Array.map (List.filter_map (fun (inst, lat) -> 
    if inst > 0 && inst <= nr_instructions then
      Some (inst - 1, lat)
    else None)) desc_height) |>
    List.tl |> List.rev |> List.tl |> List.rev |> Array.of_list in
(*   let lineages = Array.map (fun l -> Lineage.make (List.map (fun n -> n - 1) (Lineage.to_list l))) lineages in *)
  let lineages = Array.map (fun l ->
    Lineage.make (List.filter_map (fun n ->
      if n > 0 && n <= nr_instructions 
      then Some (n - 1) else None) (Lineage.to_list l))) lineages in
  let lineages =
    let rec remove_firsts l =
      match l with
      | [] -> []
      | n :: l -> if not @@ List.for_all snd mentions.(n) then n :: l else remove_firsts l in
    Array.map (fun l ->
      Lineage.make (remove_firsts (Lineage.to_list l))) lineages in
  let lineages_color = Array.combine lineages colors in
  let lineages_color = Array.to_list lineages_color |> 
    List.filter (fun (l, _) -> List.length (Lineage.to_list l) >= 2) |> Array.of_list in
(*
  Array.sort (fun (a, _) (b, _) -> 
    (List.length @@ Lineage.to_list a) - (List.length @@ Lineage.to_list b)) lineages_color;
*)
  let inst_color = Array.make nr_instructions None in
  let apply_color lineages_color inst_color =
    let lineages_color = Array.to_list lineages_color in
    let rec loop = function
      | [] -> ()
      | l ->
          let to_color = List.map (fun (l, c) -> (Lineage.to_list l |> List.hd, c)) l in
          List.iter (fun (i, c) ->
            if i >= 0 && i < nr_instructions && Option.is_none inst_color.(i) &&
              not @@ List.for_all snd mentions.(i) then
              inst_color.(i) <- c) to_color;
          let others = List.filter_map (fun (l, c) ->
            match Lineage.to_list l with | x :: y :: l -> Some (Lineage.make (y :: l), c) | _ -> None) l in
          loop others in
    loop lineages_color in
  apply_color lineages_color inst_color;
(*
  Array.iter (fun (l, c) ->
    match c with
    | None -> ()
    | Some c ->
      List.iter (fun inst ->
        inst_color.(inst) <- Some c)
      (Lineage.to_list l |> List.filter (fun n -> not @@ List.for_all snd mentions.(n)))) lineages_color;
*)

  debug "\nafter coloring:\n";
  debug " desc:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc;
  debug " desc_height:\n";
  Array.iteri (fun i l ->
    debug "  .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") desc_height;
  debug "\nlineages:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug "\n") lineages;
  debug "\nlineages_color:\n";
  Array.iteri (fun i (l, c) ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug ", color: %s\n"
      (match c with | None -> "None" | Some c -> Printf.sprintf "Some %d" c)) lineages_color;

  let s_set = Array.fold_left (fun s (l, _) ->
    match List.find_opt (fun x -> Option.is_some inst_color.(x)) (Lineage.to_list l) with
    | Some x -> IS.add x s
    | None -> s) IS.empty lineages_color
(*
  let s_set = Array.fold_left (fun s (l, _) ->
    match Lineage.front l with
    | Some x -> IS.add x s
    | None -> s) IS.empty lineages_color
*)
  and e_set = Array.fold_left (fun s (l, _) ->
    match Lineage.back l with
    | Some x -> IS.add x s
    | None -> s) IS.empty lineages_color
  and e_colors = Hashtbl.create 42 in
  Array.iter (fun (l, c) ->
    match List.find_opt (fun x -> IS.mem x e_set) (Lineage.to_list l |> List.rev) with
    | None -> ()
    | Some e ->
    match c, Hashtbl.find_opt e_colors e with
    | Some c, Some c_s -> Hashtbl.replace e_colors e (IS.add c c_s)
    | Some c, None -> Hashtbl.add e_colors e (IS.singleton c)
    | _ -> ()) lineages_color;
(*   let inst_color = Array.mapi (fun i c -> if IS.mem i e_set then None else c) inst_color in *)

  debug "\ns_set:";
  IS.iter (debug " %d") s_set;
  debug "\ne_set:";
  IS.iter (debug " %d") e_set;
  debug "\ne_colors:\n";
  Hashtbl.iter (fun k v ->
    debug " .(%d):" k;
    IS.iter (debug " %d") v;
    debug "\n") e_colors;
  debug "\ninst_color:\n";
  Array.iteri (fun i c ->
    debug "  .(%d): %s\n" i (match c with | None -> "None" | Some c -> Printf.sprintf "Some %d" c)) inst_color;
  debug "\n";

  (* restore scheduling variables *)
  let build_pred desc =
    let pred = Array.make (Array.length desc + 1) [] in
    Array.iteri (fun instr_from dsc ->
      List.iter (fun (instr_to, lat) ->
        pred.(instr_to) <- (instr_from, lat) :: pred.(instr_to)) dsc) desc;
    pred in
(*
  let successors = Array.map (fun (l_desc, l_successors) ->
    let to_add =
      List.filter (fun (inst, _) ->
        Option.is_none (List.assoc_opt inst l_desc)) l_successors in 
    l_desc @ to_add) (Array.combine desc_height successors) in
*)
  let successors = desc_height in
  let predecessors = build_pred successors in
  let priorities = critical_paths successors in
  let nr_colors = (List.fold_left max 0 (List.filter_map Fun.id (Array.to_list inst_color))) + 1 in
  let reg_available = ref IS.(empty |> add_seq (Seq.ints 0 |> Seq.take nr_colors)) in
(*
  reg_available :=
    (let mem_s = IS.mem (-1) s_set and mem_e = IS.mem (-1) e_set in
    if (mem_s && mem_e) || (not (mem_s || mem_e)) then
      !reg_available 
    else
      IS.diff !reg_available (IS.singleton ((Array.find_opt (fun (l, c) -> 
        Lineage.front l = Some (-1)) lineages_color) |> Option.get |> snd |> Option.get)));
*)

  debug "successors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") successors;
  debug "predecessors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") predecessors;
  debug "priorities:\n";
  Array.iteri (fun i t ->
    debug " .(%d): %d\n" i t) priorities;

  let module InstrSet =
    Set.Make (struct type t=int
      let compare = (fun x y ->
        (match priorities.(y)-priorities.(x) with
        | 0 -> x - y
        | z -> z))
        end) in

  let max_time = bound_max_time problem in
  let ready = Array.make max_time InstrSet.empty in
  Array.iteri (fun i preds ->
      if i<nr_instructions && preds=[]
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;

  let current_time = ref 0
  and current_resources = Array.copy problem.resource_bounds in
  let earliest_time i =
    try List.fold_left (fun t (j, latency) ->
      match t, times.(j) with
      | _, None -> raise Exit
      | None, Some tj -> Some (tj + latency)
      | Some t, Some tj -> Some (max t (tj + latency))) None predecessors.(i)
    with Exit -> None
  and advance_time () =
    if !current_time < max_time - 1 then
      (Array.blit problem.resource_bounds 0 current_resources 0
        (Array.length current_resources);
      ready.(!current_time + 1) <-
        InstrSet.union (ready.(!current_time))
          (ready.(!current_time + 1));
      ready.(!current_time) <- InstrSet.empty);
    incr current_time
  (* use_i has been precomputed *)
  and update_resources i usages =
    (* update hardware resources *)
    vector_subtract usages.(i) current_resources in
  let attempt_scheduling ready usages =
    debug "\n\ntime: %d" !current_time;
    debug "\nready set: ";
    InstrSet.iter (fun i -> debug "%d " i) ready;
    let result = ref None in
    try
      (InstrSet.iter (fun i ->
        if vector_less_equal usages.(i) current_resources
        then let reg_i = inst_color.(i) in
        let _ = debug "\n\nrequested register: %s for instr: %d" (match reg_i with | Some r -> Printf.sprintf "Some %d" r | None -> "None") i in
        let _ = debug "\navailable registers:" in
        let _ = Seq.iter (debug " %d") (IS.to_seq !reg_available) in
        let _ = debug "\n" in
        if ((not (IS.mem i s_set)) ||
          (match reg_i with | Some reg_i -> IS.mem reg_i !reg_available | None -> true))
        then
          (update_resources i usages;
          (match reg_i with
          | Some reg_i -> reg_available := IS.remove reg_i !reg_available
          | None -> ());
          (if IS.mem i e_set then
            let freed_regs = Hashtbl.find e_colors i in
            reg_available := IS.add_seq (IS.to_seq freed_regs) !reg_available);
          result := Some i;
          raise Exit)) ready;
      None)
    with Exit -> !result in

  while !current_time < max_time do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time ()
    else
      match attempt_scheduling ready.(!current_time)
        problem.instruction_usages
      with
      | None -> advance_time ()
      | Some i ->
        (debug "\nissuing instruction: %d" i;
        assert(times.(i) = None);
        times.(i) <- Some !current_time;
        ready.(!current_time) <- InstrSet.remove i ready.(!current_time);
        List.iter (fun (instr_to, _) ->
          if instr_to < nr_instructions then
            match earliest_time instr_to with
            | None -> ()
            | Some to_time ->
                (debug "\nforwarding instr %d to time %d" instr_to to_time;
                ready.(to_time) <- InstrSet.add instr_to ready.(to_time)))
          successors.(i);
          successors.(i) <- [])
  done;

  debug_flag := false;

  try
    let final_time = ref (-1) in
    for i=0 to nr_instructions-1
    do
      match times.(i) with
      | None -> raise Exit
      | Some itime ->
          if !final_time < itime + 1 then final_time := itime + 1;
    done;
    List.iter (fun (i, latency) ->
      let itime = Option.get times.(i) in
      let target_time = latency + itime in
      if target_time > !final_time
      then final_time := target_time) predecessors.(nr_instructions);
    times.(nr_instructions) <- Some !final_time;
    Some (Array.map (Option.get) times)
  with Exit -> None;;
*)

(* create a mapping of the form (int -> reg) where a value is
 * attached to a register, in a way that a new value is assigned
 * when a register is (re)defined *)
let value_numbering counts mentions live_regs_entry =
  let cval = ref 0 in
  let rv_map = Hashtbl.create 42 in
  let counts' = Hashtbl.create 42 in
  List.iter (fun r -> Hashtbl.add rv_map r !cval; cval := !cval + 1)
    (Regset.elements live_regs_entry);
  let rec apply_mapping l =
    match l with
    | (r, b) :: l ->
        if b then
          let v = (Hashtbl.find rv_map r) in
          match Hashtbl.find_opt counts' v with
          | None -> Hashtbl.add counts' v 1
          | Some i -> Hashtbl.replace counts' v (i + 1)
        else (Hashtbl.add rv_map r !cval; cval := !cval + 1);
        (Hashtbl.find rv_map r, b) :: (apply_mapping l)
    | [] -> []
  in
  let mentions' = (Array.map apply_mapping mentions) in
  let vr_arr = Array.make !cval None in
  Hashtbl.iter (fun r i ->
    vr_arr.(i) <- Some r) rv_map;
  (Array.map Option.get vr_arr, counts', mentions')

(* list scheduling that is register pressure aware *)
(* register liveness computed through value numbering *)
let regpres_scheduler (problem : problem) : solution option =
(*   debug_flag := true; *)
  let nr_instructions = get_nr_instructions problem in
  let successors = get_successors problem
  and predecessors = get_predecessors problem
  and times = Array.make (nr_instructions + 1) None in
  let priorities = critical_paths successors in

  let module InstrSet =
    Set.Make (struct type t=int
      let compare =  (fun x y ->
        (match priorities.(y)-priorities.(x) with
        | 0 -> x - y
        | z -> z))
        end) in

  let max_time = bound_max_time problem in
  let ready = Array.make max_time InstrSet.empty in
  Array.iteri (fun i preds ->
      if i<nr_instructions && preds=[]
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;

  (* regpres specific variables *)
  let live_regs_entry = problem.live_regs_entry in
  let available_regs = Array.copy Machregsaux.nr_regs in
  let nr_types_regs = Array.length available_regs
  and thres = Array.fold_left (min)
    (max !(Clflags.option_regpres_threshold) 0)
    Machregsaux.nr_regs in
  let regs_thresholds = Array.make nr_types_regs thres
  and class_r r =
    Machregsaux.class_of_type (problem.typing r)
  and reg_mult r =
    RTLcommonaux.multiplicity_of_type (problem.typing r) in
  List.iter (fun r ->
    let c = class_r r in
    let n = reg_mult r in
    available_regs.(c) <- available_regs.(c) - n)
    (Registers.Regset.elements live_regs_entry);

  let counts, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false in
  debug "\n\ncounts:";
  Hashtbl.iter (fun r (t, n) ->
    debug "\n %d -> %d, %d" (RTLcommonaux.p2i r) t n) counts;
  debug "\n\nmentions:";
  Array.iteri (fun i l -> debug "\n %d -" i;
    List.iter (fun (r, b) -> debug " (%d, %b)" (RTLcommonaux.p2i r) b) l) mentions;
  let vr_arr, counts, mentions = value_numbering counts mentions live_regs_entry in
  debug "\n\ncounts':";
  Hashtbl.iter (fun v n ->
    debug "\n %d -> %d" v n) counts;
  debug "\n\nmentions':";
  Array.iteri (fun i l -> debug "\n %d -" i;
    List.iter (fun (v, b) -> debug " (%d, %b)" v b) l) mentions;

  let vals_to_free = ref (Hashtbl.fold
    (fun v n is -> if n = 1 then IS.add v is else is)
    counts IS.empty) in
  let def_of_inst i =
    List.fold_left
      (fun is (v, b) -> if not b then IS.add v is else is)
      IS.empty mentions.(i) in
  let use_of_inst i =
    List.fold_left
      (fun is (v, b) -> if b then IS.add v is else is)
      IS.empty mentions.(i)

  and current_time = ref 0
  and current_resources = Array.copy problem.resource_bounds in
  let earliest_time i =
    try List.fold_left (fun t (j, latency) ->
      match t, times.(j) with
      | _, None -> raise Exit
      | None, Some tj -> Some (tj + latency)
      | Some t, Some tj -> Some (max t (tj + latency))) None predecessors.(i)
    with Exit -> None
  and advance_time () =
    if !current_time < max_time - 1 then
      (Array.blit problem.resource_bounds 0 current_resources 0
        (Array.length current_resources);
      ready.(!current_time + 1) <-
        InstrSet.union (ready.(!current_time))
          (ready.(!current_time + 1));
      ready.(!current_time) <- InstrSet.empty);
    incr current_time
  (* use_i has been precomputed *)
  and update_resources i use_i regs_free usages =
    (* free regs in class *)
    IS.iter (fun v ->
      let r = vr_arr.(v) in
      let rc = class_r r in
      available_regs.(rc) <- available_regs.(rc) + (reg_mult r))
      regs_free;
    (* add defs to used regs *)
    IS.iter (fun v ->
      let r = vr_arr.(v) in
      let rc = class_r r in
      available_regs.(rc) <- available_regs.(rc) - (reg_mult r))
      (def_of_inst i);
    (* update register count *)
    IS.iter (fun v ->
      let n = Hashtbl.find counts v in
      if n - 1 = 1 then
        vals_to_free := IS.add v !vals_to_free;
      Hashtbl.replace counts v (n - 1))
      use_i;
    (* update hardware resources *)
    vector_subtract usages.(i) current_resources in
  let attempt_scheduling ready usages =
    debug "\n\ntime: %d" !current_time;
    debug "\nready set: ";
    InstrSet.iter (fun i -> debug "%d " i) ready;
    let critical_reg_class =
      Array.fold_left (fun s e ->
        match e with
        | Some rc -> IS.add rc s
        | None -> s) IS.empty
        (Array.mapi (fun rc nr ->
          debug "\nreg_class: %d, %d available" rc nr;
          if nr <= regs_thresholds.(rc)
          then (debug " [!]"; Some rc)
          else None) available_regs) in
    let result = ref None in
    try
      (* first, try to free registers *)
      (* here we get the instruction that frees the maximum amount of registers *)
      let instr_to_free = InstrSet.fold (fun i a ->
        (* if instruction is schedulable *)
        if vector_less_equal usages.(i) current_resources then
          let use_i = use_of_inst i in
          let vals_free = IS.inter use_i !vals_to_free in
          (* filters values to free that are critical regs *)
          let n_free_crit = IS.cardinal (IS.filter (fun v ->
              IS.mem (class_r vr_arr.(v)) critical_reg_class) vals_free) in
          let ret = (Some i, n_free_crit, Some use_i, Some vals_free) in
          match a with
          | (None, _, _, _) -> ret
          | (Some _, max_free_crit, _, _) ->
            if max_free_crit < n_free_crit then ret else a
        else a)
      ready (None, 0, None, None) in
      match instr_to_free with
      | (Some i, _, Some use_i, Some vals_free) ->
          (update_resources i use_i vals_free usages;
          result := Some i;
          debug "\nstrategy: free registers:";
          IS.iter (debug " %d") vals_free;
          raise Exit)
      | _ -> ();
      if IS.cardinal critical_reg_class > 0 then debug "\nfailed to free registers";
      (* second, issue the most interesting instruction *)
      match (InstrSet.fold (fun i a ->
        match a with
        | Some (ia, na) -> 
            let use_i = use_of_inst i in
            let vals_free = IS.inter use_i !vals_to_free in
            let n_free = IS.cardinal vals_free in
            if priorities.(ia) - priorities.(i) == 0 && n_free > na then
              Some (i, n_free)
            else
              a
        | None ->
            if vector_less_equal usages.(i) current_resources then
              let use_i = use_of_inst i in
              let vals_free = IS.inter use_i !vals_to_free in
              Some (i, IS.cardinal vals_free)
            else
              None
      ) ready None) with
      | Some (i, _) ->
          let use_i = use_of_inst i in
          let vals_free = IS.inter use_i !vals_to_free in
          (update_resources i use_i vals_free usages;
          debug "\nstrategy: issue longest critical path instruction";
          result := Some i;
          raise Exit)
      | None -> ();
      None
    with Exit -> !result in

  while !current_time < max_time do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time ()
    else
      match attempt_scheduling ready.(!current_time)
        problem.instruction_usages
      with
      | None -> advance_time ()
      | Some i ->
        (debug "\nissuing instruction: %d" i;
        assert(times.(i) = None);
        times.(i) <- Some !current_time;
        ready.(!current_time) <- InstrSet.remove i ready.(!current_time);
        List.iter (fun (instr_to, _) ->
          if instr_to < nr_instructions then
            match earliest_time instr_to with
            | None -> ()
            | Some to_time ->
              ready.(to_time) <- InstrSet.add instr_to ready.(to_time))
          successors.(i);
          successors.(i) <- [])
  done;
  (* debug_flag := false; *)

  try
    let final_time = ref (-1) in
    for i=0 to nr_instructions-1
    do
      match times.(i) with
      | None -> raise Exit
      | Some itime ->
          if !final_time < itime + 1 then final_time := itime + 1;
    done;
    List.iter (fun (i, latency) ->
      let itime = Option.get times.(i) in
      let target_time = latency + itime in
      if target_time > !final_time
      then final_time := target_time) predecessors.(nr_instructions);
    times.(nr_instructions) <- Some !final_time;
    Some (Array.map (Option.get) times)
  with Exit -> None;;

(* A scheduler sensitive to register pressure *)
let reg_pres_scheduler_old (problem : problem) : solution option =
  (* DebugPrint.debug_flag := true; *)
  let nr_instructions = get_nr_instructions problem in

  if !Clflags.option_debug_compcert > 6 then
    (Printf.eprintf "\nSCHEDULING_SUPERBLOCK %d\n" nr_instructions;
     flush stderr);
  
  let successors = get_successors problem
  and predecessors = get_predecessors problem
  and times = Array.make (nr_instructions+1) (-1) in
  let live_regs_entry = problem.live_regs_entry in

  let available_regs = Array.copy Machregsaux.nr_regs in

  let nr_types_regs = Array.length available_regs in

  let thres = Array.fold_left (min)
                (max !(Clflags.option_regpres_threshold) 0)
                Machregsaux.nr_regs
  in
  

  let regs_thresholds = Array.make nr_types_regs thres in
  (* placeholder value *)
  
  let class_r r =
    Machregsaux.class_of_type (problem.typing r) in
  
  let live_regs = Hashtbl.create 42 in
  
  List.iter (fun r ->
      let ty = problem.typing r in
      let classe = Machregsaux.class_of_type ty in
      
      available_regs.(classe) <- available_regs.(classe) - (RTLcommonaux.multiplicity_of_type ty);
      Hashtbl.add live_regs r classe)
    (Registers.Regset.elements live_regs_entry);

  let csr_b = ref false in

  let counts, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false
  in
  
  let fold_delta i  = (fun a (r, b) ->
    a +
      if class_r r <> i then 0 else
        (if b then
           if (Hashtbl.find counts r = (i, 1))
           then 1 else 0
         else
           match Hashtbl.find_opt live_regs r with
           | None -> -1
           | Some t -> 0
  )) in
  
  let priorities = critical_paths successors in
  
  let current_resources = Array.copy problem.resource_bounds in

  let module InstrSet =
    struct 
      module MSet = 
        Set.Make (struct
            type t=int
            let compare x y =
              match priorities.(y) - priorities.(x) with
              | 0 -> x - y
              | z -> z
          end)

      let empty = MSet.empty
      let is_empty = MSet.is_empty
      let add = MSet.add
      let remove = MSet.remove
      let union = MSet.union
      let iter = MSet.iter

      let compare_regs i x y =
        let pyi = List.fold_left (fold_delta i) 0 mentions.(y) in
        (* print_int y;
         * print_string " ";
         * print_int pyi;
         * print_newline ();
         * flush stdout; *)
        let pxi = List.fold_left (fold_delta i) 0 mentions.(x) in
        match pyi - pxi with
        | 0 -> (match priorities.(y) - priorities.(x) with
               | 0 -> x - y
               | z -> z)
        | z -> z

      (** t is the register class *)
      let sched_CSR t ready usages =
        (* print_string "looking for max delta";
         * print_newline ();
         * flush stdout; *)
        let result = ref (-1) in
        iter (fun i ->
            if vector_less_equal usages.(i) current_resources
            then if !result = -1 || (compare_regs t !result i > 0)
                 then result := i) ready;
        !result
    end
  in

  let max_time = bound_max_time problem + 5*nr_instructions in
  let ready = Array.make max_time InstrSet.empty in

  Array.iteri (fun i preds ->
      if i < nr_instructions && preds = []
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;

  let current_time = ref 0
  and earliest_time i =
    try
      let time = ref (-1) in
      List.iter (fun (j, latency) ->
          if times.(j) < 0
          then raise Exit
          else let t = times.(j) + latency in
               if t > !time
               then time := t) predecessors.(i);
      assert (!time >= 0);
      !time
    with Exit -> -1
  in

  let advance_time () =
    (if !current_time < max_time-1
     then (
       Array.blit problem.resource_bounds 0 current_resources 0
         (Array.length current_resources);
       ready.(!current_time + 1) <-
         InstrSet.union (ready.(!current_time))
           (ready.(!current_time +1));
       ready.(!current_time) <- InstrSet.empty));
    incr current_time
  in

  (* ALL MENTIONS TO cnt ARE PLACEHOLDERS *)
  let cnt = ref 0 in

  let attempt_scheduling ready usages =
    let result = ref (-1) in
    DebugPrint.debug "\n\nREADY: ";
    InstrSet.iter (fun i -> DebugPrint.debug "%d " i) ready;
    DebugPrint.debug "\n\ntime: %d" !current_time;
    DebugPrint.debug "\n\n";
    try
      Array.iteri (fun i avlregs ->
          DebugPrint.debug "avlregs: %d %d\nlive regs: %d\n"
            i avlregs (Hashtbl.length live_regs); 
          if !cnt < 5 && avlregs <= regs_thresholds.(i)
          then (
            csr_b := true;
            let maybe = InstrSet.sched_CSR i ready usages in
            DebugPrint.debug "maybe %d\n" maybe;
            (if maybe >= 0 &&
                  let delta = 
                    List.fold_left (fold_delta i) 0 mentions.(maybe) in
                  DebugPrint.debug "delta %d\n" delta;
                  delta > 0
             then
               (vector_subtract usages.(maybe) current_resources;
                result := maybe)
             else
               if not !Clflags.option_regpres_wait_window
               then
                 (InstrSet.iter (fun ins ->
                      if vector_less_equal usages.(ins) current_resources 
                         && List.fold_left (fold_delta i) 0 mentions.(maybe) >= 0
                      then (result := ins;
                            vector_subtract usages.(!result) current_resources;
                            raise Exit)
                    ) ready;
                  if !result <> -1 then
                    vector_subtract usages.(!result) current_resources
                  else incr cnt)
               else
                 (incr cnt)
            );
            raise Exit)) available_regs;
      InstrSet.iter (fun i ->
          if vector_less_equal usages.(i) current_resources
          then (
            vector_subtract usages.(i) current_resources;
            result := i;
            raise Exit)) ready;
      -1
    with Exit ->
      !result in
  
  (* debug_flag := true; *)
  while !current_time < max_time
  do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time ()
    else
      match attempt_scheduling ready.(!current_time)
              problem.instruction_usages with
      | -1 -> advance_time()
      | i -> (assert(times.(i) < 0);
             (DebugPrint.debug "INSTR ISSUED: %d\n" i;
              if !csr_b && !Clflags.option_debug_compcert > 6 then
                (Printf.eprintf "REGPRES: high pres class %d\n" i;
                 flush stderr);
              csr_b := false;
              (* if !Clflags.option_regpres_wait_window then *)
              cnt := 0;
              List.iter (fun (r,b) ->
                  if b then
                    (match Hashtbl.find_opt counts r with
                     | None -> assert false
                     | Some (t, n) ->
                        Hashtbl.remove counts r;
                        if n = 1 then
                          (Hashtbl.remove live_regs r;
                           available_regs.(t)
                           <- available_regs.(t) + 1))
                  else
                    let t = class_r r in
                    match Hashtbl.find_opt live_regs r with
                    | None -> (Hashtbl.add live_regs r t;
                              available_regs.(t)
                              <- available_regs.(t) - 1)
                    | Some i -> ()
                ) mentions.(i));
             times.(i) <- !current_time;
             ready.(!current_time)
             <- InstrSet.remove i (ready.(!current_time));
             List.iter (fun (instr_to, latency) ->
                 if instr_to < nr_instructions then
                   match earliest_time instr_to with
                   | -1 -> ()
                   | to_time ->
                      ((* DebugPrint.debug "TO TIME %d : %d\n" to_time
                        *   (Array.length ready); *)
                       ready.(to_time)
                       <- InstrSet.add instr_to ready.(to_time))
               ) successors.(i);
             successors.(i) <- []
            )
  done;
  (* debug_flag := false; *)

  (*debug_flag := true;*)
  try
    let final_time = ref (-1) in
    debug "\n\nreg_pres schedule:\n";
    for i = 0 to nr_instructions - 1 do
      debug "%d: %d\n" i times.(i);
      (if times.(i) < 0 then raise Exit);
      (if !final_time < times.(i) + 1 then final_time := times.(i) + 1)
    done;
    List.iter (fun (i, latency) ->
        let target_time = latency + times.(i) in
        if target_time > !final_time then
          final_time := target_time) predecessors.(nr_instructions);
    times.(nr_instructions) <- !final_time;
    (*debug_flag := false;*)
    Some times
  with Exit ->
    debug "reg_pres_sched failed\n";
    (*debug_flag := false;*)
    None;;

(********************************************************************)

let reg_pres_scheduler_bis (problem : problem) : solution option =
  (* DebugPrint.debug_flag := true; *)
  DebugPrint.debug "\nNEW\n\n";
  let nr_instructions = get_nr_instructions problem in
  let successors = get_successors problem
  and predecessors = get_predecessors problem
  and times = Array.make (nr_instructions+1) (-1) in
  let live_regs_entry = problem.live_regs_entry in

  (* let available_regs = Array.copy Machregsaux.nr_regs in *)

  let class_r r =
    Machregsaux.class_of_type (problem.typing r) in
  
  let live_regs = Hashtbl.create 42 in

  List.iter (fun r -> let classe = Machregsaux.class_of_type
                                  (problem.typing r) in
                   (* available_regs.(classe)
                    * <- available_regs.(classe) - 1; *)
                   Hashtbl.add live_regs r classe)
    (Registers.Regset.elements live_regs_entry);


  let counts, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false
  in
  
  let fold_delta a (r, b) =
    a + (if b then
           match Hashtbl.find_opt counts r with
           | Some (_, 1) -> 1
           | _ -> 0
         else
           match Hashtbl.find_opt live_regs r with
           | None -> -1
           | Some t -> 0
        ) in
  
  let priorities = critical_paths successors in
  
  let current_resources = Array.copy problem.resource_bounds in

  let compare_pres x y =
    let pdy = List.fold_left (fold_delta) 0 mentions.(y) in
    let pdx = List.fold_left (fold_delta) 0 mentions.(x) in
    match pdy - pdx with
    | 0 -> x - y
    | z -> z
  in
  
  let module InstrSet =
    Set.Make (struct
        type t = int
        let compare x y =
          match priorities.(y) - priorities.(x) with
          | 0 -> x - y
          | z -> z
      end) in

  let max_time = bound_max_time problem (* + 5*nr_instructions *) in
  let ready = Array.make max_time InstrSet.empty in

  Array.iteri (fun i preds ->
      if i < nr_instructions && preds = []
      then ready.(0) <- InstrSet.add i ready.(0)) predecessors;

  let current_time = ref 0
  and earliest_time i =
    try
      let time = ref (-1) in
      List.iter (fun (j, latency) ->
          if times.(j) < 0
          then raise Exit
          else let t = times.(j) + latency in
               if t > !time
               then time := t) predecessors.(i);
      assert (!time >= 0);
      !time
    with Exit -> -1
  in

  let advance_time () =
    (* Printf.printf "ADV\n"; 
     * flush stdout; *)
    (if !current_time < max_time-1
     then (
       Array.blit problem.resource_bounds 0 current_resources 0
         (Array.length current_resources);
       ready.(!current_time + 1) <-
         InstrSet.union (ready.(!current_time))
           (ready.(!current_time +1));
       ready.(!current_time) <- InstrSet.empty));
    incr current_time
  in

  
  let attempt_scheduling ready usages =
    let result = ref [] in
    try
      InstrSet.iter (fun i ->
          if vector_less_equal usages.(i) current_resources
          then
            if !result = [] || priorities.(i) = priorities.(List.hd (!result))
            then
              result := i::(!result)
            else raise Exit
        ) ready;
      if !result <> [] then raise Exit;
      -1
    with
      Exit ->
      let mini =  List.fold_left (fun a b ->
                      if a = -1 || compare_pres a b > 0
                      then b else a
                    ) (-1) !result in
      vector_subtract usages.(mini) current_resources;
      mini
  in
  
  while !current_time < max_time
  do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time ()
    else
      match attempt_scheduling ready.(!current_time)
              problem.instruction_usages with
      | -1 -> advance_time()
      | i -> (
        DebugPrint.debug "ISSUED: %d\nREADY: " i;
        InstrSet.iter (fun i -> DebugPrint.debug "%d " i)
          ready.(!current_time);
        DebugPrint.debug "\nSUCC: ";
        List.iter (fun (i, l) -> DebugPrint.debug "%d " i)
          successors.(i);
        DebugPrint.debug "\n\n";
        assert(times.(i) < 0);
        times.(i) <- !current_time;
        ready.(!current_time)
        <- InstrSet.remove i (ready.(!current_time));
        (List.iter (fun (r,b) ->
             if b then
               (match Hashtbl.find_opt counts r with
                | None -> assert false
                | Some (t, n) ->
                   Hashtbl.remove counts r;
                   if n = 1 then
                     (Hashtbl.remove live_regs r;
               (* available_regs.(t)
                * <- available_regs.(t) + 1 *)))
             else
               let t = class_r r in
               match Hashtbl.find_opt live_regs r with
               | None -> (Hashtbl.add live_regs r t;
                        (* available_regs.(t)
                         * <- available_regs.(t) - 1 *))
               | Some i -> ()
           ) mentions.(i));
        List.iter (fun (instr_to, latency) ->
            if instr_to < nr_instructions then
              match earliest_time instr_to with
              | -1 -> ()
              | to_time ->
                 ((* DebugPrint.debug "TO TIME %d : %d\n" to_time
                   *   (Array.length ready); *)
                  ready.(to_time)
                  <- InstrSet.add instr_to ready.(to_time))
          ) successors.(i);
        successors.(i) <- []
      )
  done;

  try
    let final_time = ref (-1) in
    for i = 0 to nr_instructions - 1 do
      (* print_int i;
       * flush stdout; *)
      (if times.(i) < 0 then raise Exit);
      (if !final_time < times.(i) + 1 then final_time := times.(i) + 1)
    done;
    List.iter (fun (i, latency) ->
        let target_time = latency + times.(i) in
        if target_time > !final_time then
          final_time := target_time) predecessors.(nr_instructions);
    times.(nr_instructions) <- !final_time;
    (* DebugPrint.debug_flag := false; *)
    Some times
  with Exit ->
    DebugPrint.debug "reg_pres_sched failed\n";
    (* DebugPrint.debug_flag := false; *)
    None
              
;;

(********************************************************************)

type bundle = int list;;

let rec extract_deps_to index = function
  | [] -> []
  | dep :: deps -> let extracts = extract_deps_to index deps in
      if (dep.instr_to == index) then 
        dep :: extracts
      else
        extracts

exception InvalidBundle;;

let dependency_check problem bundle index =
  let index_deps = extract_deps_to index problem.latency_constraints in
  List.iter (fun i -> 
    List.iter (fun dep ->
      if (dep.instr_from == i) then raise InvalidBundle
    ) index_deps
  ) bundle;;

let rec make_bundle problem resources bundle index =
  let resources_copy = Array.copy resources in
  let nr_instructions = get_nr_instructions problem in
  if (index >= nr_instructions) then (bundle, index+1) else
  let inst_usage = problem.instruction_usages.(index) in
  try match vector_less_equal inst_usage resources with
  | false -> raise InvalidBundle
  | true -> (
      dependency_check problem bundle index;
      vector_subtract problem.instruction_usages.(index) resources_copy;
      make_bundle problem resources_copy (index::bundle) (index+1)
      )
  with InvalidBundle -> (bundle, index);;

let rec make_bundles problem index : bundle list =
  if index >= get_nr_instructions problem then
    []
  else
    let (bundle, new_index) = make_bundle problem problem.resource_bounds [] index in
    bundle :: (make_bundles problem new_index);;

let bundles_to_schedule problem bundles : solution =
  let nr_instructions = get_nr_instructions problem in
  let schedule = Array.make (nr_instructions+1) (nr_instructions+4) in
  let time = ref 0 in
  List.iter (fun bundle ->
    begin
    List.iter (fun i ->
      schedule.(i) <- !time
    ) bundle;
    time := !time + 1
    end
  ) bundles; schedule;;

let greedy_scheduler (problem : problem) : solution option =
  let bundles = make_bundles problem 0 in
  Some (bundles_to_schedule problem bundles);;
  
(* alternate implementation
let swap_array_elements a i j =
  let x = a.(i) in
  a.(i) <- a.(j);
  a.(j) <- x;;

let array_reverse_slice a first last =
  let i = ref first and j = ref last in
  while i < j
  do
    swap_array_elements a !i !j;
    incr i;
    decr j
  done;;

let array_reverse a =
  let a' = Array.copy a in
  array_reverse_slice a' 0 ((Array.length a)-1);
  a';;
 *)

(* unneeded
let array_reverse a =
  let n=Array.length a in
  Array.init n (fun i -> a.(n-1-i));;
 *)

let reverse_constraint nr_instructions ctr =
  { instr_to = nr_instructions -ctr.instr_from;
    instr_from =  nr_instructions - ctr.instr_to;
    latency = ctr.latency };;

(* unneeded
let rec list_map_filter f = function
  | [] ->  []                                      
  | h::t ->
     (match f h with
      | None ->  list_map_filter f t
      | Some x -> x :: (list_map_filter f t));;
 *)

let reverse_problem problem =
  let nr_instructions = get_nr_instructions problem in
  {
    max_latency = problem.max_latency;
    resource_bounds = problem.resource_bounds;
    live_regs_entry = Registers.Regset.empty; (* PLACEHOLDER *)
    (* Not needed for the revlist sched, and for now we wont bother
       with creating a reverse scheduler aware of reg press *)
    
    typing = problem.typing;
    reference_counting = problem.reference_counting;
    instruction_usages = Array.init (nr_instructions + 1)
      (fun i ->
        if i=0
        then Array.map (fun _ -> 0) problem.resource_bounds                             else problem.instruction_usages.(nr_instructions - i));
    latency_constraints = List.map (reverse_constraint nr_instructions)
                            problem.latency_constraints
  };;

let max_scheduled_time solution =
  let time = ref (-1) in
  for i = 0 to ((Array.length solution) - 2)
  do
    time := max !time solution.(i)
  done;
  !time;;

(* dubious
let recompute_makespan problem solution =
  let n = (Array.length solution) - 1 and ms = ref 0 in
  List.iter (fun cstr ->
      if cstr.instr_to = n
      then ms := max !ms (solution.(cstr.instr_from) + cstr.latency) 
    ) problem.latency_constraints;
  !ms;;
 *)

let recompute_makespan problem solution =
  let predecessors = get_predecessors problem
  and nr_instructions = Array.length solution - 1 in
  try
    let final_time = ref (-1) in
    for i=0 to nr_instructions-1
    do
      (if solution.(i) < 0 then raise Exit);
      (if !final_time < solution.(i)+1 then final_time := solution.(i)+1)
    done;
    List.iter (fun (i, latency) ->
        let target_time = latency + solution.(i) in
        if target_time > !final_time
        then final_time := target_time
      ) predecessors.(nr_instructions);
    Some !final_time
  with Exit -> None

let schedule_reversed (scheduler : problem -> solution option)
    (problem : problem) =
  match scheduler (reverse_problem problem) with
  | None -> None
  | Some solution ->
     let nr_instructions = get_nr_instructions problem in
     let makespan = max_scheduled_time solution in
     let ret = Array.init (nr_instructions + 1)
                 (fun i -> makespan-solution.(nr_instructions-i)) in
     ret.(nr_instructions) <- max ((max_scheduled_time ret) + 1)
                                (ret.(nr_instructions));
     Some ret;;

(** Schedule the problem using a greedy list scheduling algorithm, from the end. *)
let reverse_list_scheduler = schedule_reversed list_scheduler;;

let check_problem problem =
  (if (Array.length problem.instruction_usages) < 1
   then failwith "length(problem.instruction_usages) < 1");;

let validated_scheduler (scheduler : problem -> solution option)
      (problem : problem) =
  check_problem problem;
  match scheduler problem with
  | None -> None
  | (Some solution) as ret -> check_schedule problem solution; ret;;

let get_max_latency solution =
  solution.((Array.length solution)-1);;
  
let show_date_ranges problem =
  let deadline = problem.max_latency in
  assert(deadline >= 0);
  let successors = get_successors problem
  and predecessors = get_predecessors problem in
  let earliest_dates : int array = get_earliest_dates predecessors
  and latest_dates : int array = get_latest_dates deadline successors in
  assert ((Array.length earliest_dates) =
            (Array.length latest_dates));
  Array.iteri (fun i early ->
      let late = latest_dates.(i) in
      Printf.printf "t[%d] in %d..%d\n" i early late)
    earliest_dates;;

type pseudo_boolean_problem_type =
  | SATISFIABILITY
  | OPTIMIZATION;;

type pseudo_boolean_mapper = {
  mapper_pb_type : pseudo_boolean_problem_type;
  mapper_nr_instructions : int;
  mapper_nr_pb_variables : int;
  mapper_earliest_dates : int array;
  mapper_latest_dates : int array;
  mapper_var_offsets : int array;
  mapper_final_predecessors : (int * int) list
};;

(* Latency constraints are:
  presence of instr-to at each t <= sum of presences of instr-from at compatible times
  
  if reverse_encoding
  presence of instr-from at each t <= sum of presences of instr-to at compatible times *)

(* Experiments show reverse_encoding=true multiplies time by 2 in sat4j
   without making hard instances easier *)
let direct_encoding = false
and reverse_encoding = false
and delta_encoding = true
                   
let pseudo_boolean_print_problem channel problem pb_type =
  let deadline = problem.max_latency in
  assert (deadline > 0);
  let nr_instructions = get_nr_instructions problem
  and nr_resources = get_nr_resources problem
  and successors = get_successors problem
  and predecessors = get_predecessors problem in
  let earliest_dates = get_earliest_dates predecessors
  and latest_dates = get_latest_dates deadline successors in
  let var_offsets = Array.make
                      (match pb_type with
                       | OPTIMIZATION -> nr_instructions+1
                       | SATISFIABILITY -> nr_instructions) 0 in
  let nr_pb_variables =
    (let nr = ref 0 in
     for i=0 to (match pb_type with
                 | OPTIMIZATION -> nr_instructions
                 | SATISFIABILITY -> nr_instructions-1)
     do
        var_offsets.(i) <- !nr;
        nr := !nr + latest_dates.(i) - earliest_dates.(i) + 1
     done;
     !nr)
  and nr_pb_constraints =
    (match pb_type with
     | OPTIMIZATION -> nr_instructions+1
     | SATISFIABILITY -> nr_instructions) +

    (let count = ref 0 in
     for t=0 to deadline-1
     do
       for j=0 to nr_resources-1
       do
         try
           for i=0 to nr_instructions-1
           do
             let usage = problem.instruction_usages.(i).(j) in
             if t >= earliest_dates.(i) && t <= latest_dates.(i)
                && usage > 0 then raise Exit
           done
         with Exit -> incr count
       done
     done;
     !count) +
      
     (let count=ref 0 in
      List.iter
        (fun ctr ->
          if ctr.instr_to < nr_instructions
          then count := !count + 1 + latest_dates.(ctr.instr_to)
                                   - earliest_dates.(ctr.instr_to)
                    + (if reverse_encoding
                       then 1 + latest_dates.(ctr.instr_from)
                -      earliest_dates.(ctr.instr_from)
                       else 0)
        )
        problem.latency_constraints;
      !count) +
      
      (match pb_type with
       | OPTIMIZATION -> (1 + deadline - earliest_dates.(nr_instructions)) * nr_instructions
       | SATISFIABILITY -> 0)
  and measured_nr_constraints = ref 0 in

  let pb_var i t =
    assert(t >= earliest_dates.(i));
    assert(t <= latest_dates.(i));
    let v = 1+var_offsets.(i)+t-earliest_dates.(i) in
    assert(v <= nr_pb_variables);
    Printf.sprintf "x%d" v in
  
  let end_constraint () =
    begin
      output_string channel ";\n";
      incr measured_nr_constraints
    end in

  let gen_latency_constraint i_to i_from latency t_to =
    Printf.fprintf channel "* t[%d] - t[%d] >= %d when t[%d]=%d\n"
		   i_to i_from latency i_to t_to;
        for t_from=earliest_dates.(i_from) to
              int_min latest_dates.(i_from) (t_to - latency)
        do
          Printf.fprintf channel "+1 %s " (pb_var i_from t_from)
        done;
        Printf.fprintf channel "-1 %s " (pb_var i_to t_to);
        Printf.fprintf channel ">= 0";
        end_constraint()

  and gen_dual_latency_constraint i_to i_from latency t_from =
    Printf.fprintf channel "* t[%d] - t[%d] >= %d when t[%d]=%d\n"
		   i_to i_from latency i_to t_from;
        for t_to=int_max earliest_dates.(i_to) (t_from + latency)
            to latest_dates.(i_to)
        do
          Printf.fprintf channel "+1 %s " (pb_var i_to t_to)
        done;
        Printf.fprintf channel "-1 %s " (pb_var i_from t_from);
        Printf.fprintf channel ">= 0";
        end_constraint()
  in
  
  Printf.fprintf channel "* #variable= %d #constraint= %d\n" nr_pb_variables nr_pb_constraints;
  Printf.fprintf channel "* nr_instructions=%d deadline=%d\n" nr_instructions deadline;
  begin
    match pb_type with
    | SATISFIABILITY -> ()
    | OPTIMIZATION ->
       output_string channel "min:";
       for t=earliest_dates.(nr_instructions) to deadline
       do
         Printf.fprintf channel " %+d %s" t (pb_var nr_instructions t)
       done;
       output_string channel ";\n";
  end;
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    let early = earliest_dates.(i) and late= latest_dates.(i) in
    Printf.fprintf channel "* t[%d] in %d..%d\n" i early late;
    for t=early to late
    do
      Printf.fprintf channel "+1 %s " (pb_var i t)
    done;
    Printf.fprintf channel "= 1";
    end_constraint()
  done;

  for t=0 to deadline-1
  do
    for j=0 to nr_resources-1
    do
      let bound = problem.resource_bounds.(j)
      and coeffs = ref [] in
      for i=0 to nr_instructions-1
      do
        let usage = problem.instruction_usages.(i).(j) in
        if t >= earliest_dates.(i) && t <= latest_dates.(i)
           && usage > 0
        then coeffs := (i, usage) :: !coeffs 
      done;
      if !coeffs <> [] then
        begin
          Printf.fprintf channel "* resource #%d at t=%d <= %d\n" j t bound;
          List.iter (fun (i, usage) ->
              Printf.fprintf channel "%+d %s " (-usage) (pb_var i t)) !coeffs;
          Printf.fprintf channel ">= %d" (-bound);
          end_constraint();
        end
    done
  done;
  
  List.iter
    (fun ctr ->
      if ctr.instr_to < nr_instructions then
        begin
          for t_to=earliest_dates.(ctr.instr_to) to latest_dates.(ctr.instr_to)
          do
	    gen_latency_constraint ctr.instr_to ctr.instr_from ctr.latency t_to
          done;
          if reverse_encoding
          then
            for t_from=earliest_dates.(ctr.instr_from) to latest_dates.(ctr.instr_from)
            do
	      gen_dual_latency_constraint ctr.instr_to ctr.instr_from ctr.latency t_from
            done
        end
    ) problem.latency_constraints;
  
  begin
    match pb_type with
    | SATISFIABILITY -> ()
    | OPTIMIZATION ->
       let final_latencies = Array.make nr_instructions 1 in
       List.iter (fun (i, latency) ->
	   final_latencies.(i) <- int_max final_latencies.(i) latency)
	 predecessors.(nr_instructions);
       for t_to=earliest_dates.(nr_instructions) to deadline
       do
         for i_from = 0 to nr_instructions -1
         do
	   gen_latency_constraint nr_instructions i_from final_latencies.(i_from) t_to
         done
       done
  end;
  assert (!measured_nr_constraints = nr_pb_constraints);
  {
    mapper_pb_type = pb_type;
    mapper_nr_instructions = nr_instructions;
    mapper_nr_pb_variables = nr_pb_variables;
    mapper_earliest_dates = earliest_dates;
    mapper_latest_dates = latest_dates;
    mapper_var_offsets = var_offsets;
    mapper_final_predecessors = predecessors.(nr_instructions)
  };;

type pb_answer =
  | Positive
  | Negative
  | Unknown
      
let line_to_pb_solution sol line nr_pb_variables =
  let assign s v =
    begin
      let i = int_of_string s in
      sol.(i-1) <- v
    end in
  List.iter
    begin
      function "" -> ()
	     | item ->
		(match String.get item 0 with
		 | '+' ->
		    assert ((String.length item) >= 3);
		    assert ((String.get item 1) = 'x');
		    assign (String.sub item 2 ((String.length item)-2)) Positive
		 | '-' ->
		    assert ((String.length item) >= 3);
		    assert ((String.get item 1) = 'x');
		    assign (String.sub item 2 ((String.length item)-2)) Negative
		 | 'x' ->
		    assert ((String.length item) >= 2);
		    assign (String.sub item 1 ((String.length item)-1)) Positive
                 | _ -> failwith "syntax error in pseudo Boolean solution: epected + - or x" 
		)
    end
    (String.split_on_char ' ' (String.sub line 2 ((String.length line)-2)));;

let pb_solution_to_schedule mapper pb_solution =
  Array.mapi (fun i offset ->
	      let first = mapper.mapper_earliest_dates.(i)
	      and last = mapper.mapper_latest_dates.(i)
	      and time = ref (-1) in
	      for t=first to last
	      do
		match pb_solution.(t - first + offset) with
		| Positive ->
		   (if !time = -1
		    then time:=t
		    else failwith "duplicate time in pseudo boolean solution")
		| Negative -> ()
		| Unknown -> failwith "unknown value in pseudo boolean solution"
	      done;
	      (if !time = -1
	       then failwith "no time in pseudo boolean solution");
	      !time
	    ) mapper.mapper_var_offsets;;
  
let pseudo_boolean_read_solution mapper channel =
  let optimum = ref (-1)
  and optimum_found = ref false
  and solution = Array.make mapper.mapper_nr_pb_variables Unknown in
  try
    while true do
      match input_line channel with
      | "" -> ()
      | line ->
	 begin
	   match String.get line 0 with
	   | 'c' -> ()
	   | 'o' ->
	      assert ((String.length line) >= 2);
	      assert ((String.get line 1) = ' ');
	      optimum := int_of_string (String.sub line 2 ((String.length line)-2))
	   | 's' -> (match line with
		     | "s OPTIMUM FOUND" -> optimum_found := true
		     | "s SATISFIABLE" -> ()
		     | "s UNSATISFIABLE" -> close_in channel;
		                            raise Unschedulable
                     | _ -> failwith line)
	   | 'v' -> line_to_pb_solution solution line mapper.mapper_nr_pb_variables
	   | x -> Printf.printf "unknown: %s\n" line
	 end
    done;
    assert false
  with End_of_file ->
       close_in channel;
       begin
	 let sol = pb_solution_to_schedule mapper solution in
	 sol
       end;;

let recompute_max_latency mapper solution =
  let maxi = ref (-1) in
  for i=0 to (mapper.mapper_nr_instructions-1)
  do
    maxi := int_max !maxi (1+solution.(i))
  done;
  List.iter (fun (i, latency) ->
      maxi := int_max !maxi (solution.(i) + latency)) mapper.mapper_final_predecessors;
  !maxi;;
  
let adjust_check_solution mapper solution =
  match mapper.mapper_pb_type with
  | OPTIMIZATION ->
     let max_latency = recompute_max_latency mapper solution in
     assert (max_latency = solution.(mapper.mapper_nr_instructions));
     solution
  | SATISFIABILITY ->
     let max_latency = recompute_max_latency mapper solution in
     Array.init (mapper.mapper_nr_instructions+1)
       (fun i -> if i < mapper.mapper_nr_instructions
                 then solution.(i)
                 else max_latency);;

(* let pseudo_boolean_solver = ref "/local/monniaux/progs/naps/naps" *)
(* let pseudo_boolean_solver = ref "/local/monniaux/packages/sat4j/org.sat4j.pb.jar CuttingPlanes" *)

(* let pseudo_boolean_solver = ref "java -jar /usr/share/java/org.sat4j.pb.jar CuttingPlanes" *)
(* let pseudo_boolean_solver = ref "java -jar /usr/share/java/org.sat4j.pb.jar" *)
(* let pseudo_boolean_solver = ref "clasp" *)
(* let pseudo_boolean_solver = ref "/home/monniaux/progs/CP/open-wbo/open-wbo_static -formula=1" *)
(* let pseudo_boolean_solver = ref "/home/monniaux/progs/CP/naps/naps" *)
(* let pseudo_boolean_solver = ref "/home/monniaux/progs/CP/minisatp/build/release/bin/minisatp" *)
(* let pseudo_boolean_solver = ref "java -jar sat4j-pb.jar CuttingPlanesStar" *)
let pseudo_boolean_solver = ref "pb_solver"

let pseudo_boolean_scheduler pb_type problem =
  try
    let filename_in = "problem.opb" in
    (* needed only if not using stdout and filename_out = "problem.sol" *)
    let mapper =
      with_out_channel (open_out filename_in)
        (fun opb_problem ->
          pseudo_boolean_print_problem opb_problem problem pb_type) in
    Some (with_in_channel
      (Unix.open_process_in (!pseudo_boolean_solver ^ " " ^ filename_in))
      (fun opb_solution -> adjust_check_solution mapper (pseudo_boolean_read_solution mapper opb_solution)))
  with
  | Unschedulable -> None;;
				 
let rec reoptimizing_scheduler (scheduler : scheduler) (previous_solution : solution) (problem : problem) =
  if (get_max_latency previous_solution)>1 then
    begin
      Printf.printf "reoptimizing < %d\n" (get_max_latency previous_solution);
      flush stdout;
      match scheduler
              { problem with max_latency = (get_max_latency previous_solution)-1 }
      with
      | None -> previous_solution
      | Some solution -> reoptimizing_scheduler scheduler solution problem
    end
  else previous_solution;;

let smt_var i = Printf.sprintf "t%d" i

let is_resource_used problem j =
  try
    Array.iter (fun usages ->
        if usages.(j) > 0
        then raise Exit) problem.instruction_usages;
    false
  with Exit -> true;;

let smt_use_quantifiers = false
                        
let smt_print_problem channel problem =
  let nr_instructions = get_nr_instructions problem in
  let gen_smt_resource_constraint time j =
        output_string channel "(<= (+";
        Array.iteri
          (fun i usages ->
            let usage=usages.(j) in
            if usage > 0
            then Printf.fprintf channel " (ite (= %s %s) %d 0)"
                   time (smt_var i) usage)
          problem.instruction_usages;
        Printf.fprintf channel ") %d)" problem.resource_bounds.(j)
  in
  output_string channel "(set-option :produce-models true)\n"; 
  for i=0 to nr_instructions
  do
    Printf.fprintf channel "(declare-const %s Int)\n" (smt_var i);
    Printf.fprintf channel "(assert (>= %s 0))\n" (smt_var i)
  done;
  for i=0 to nr_instructions-1
  do
    Printf.fprintf channel "(assert (< %s %s))\n"
      (smt_var i) (smt_var nr_instructions)
  done;
  (if problem.max_latency > 0
   then Printf.fprintf channel "(assert (<= %s %d))\n"
          (smt_var nr_instructions) problem.max_latency);
  List.iter (fun ctr ->
      Printf.fprintf channel "(assert (>= (- %s %s) %d))\n"
        (smt_var ctr.instr_to)
        (smt_var ctr.instr_from)
        ctr.latency) problem.latency_constraints;
  for j=0 to (Array.length problem.resource_bounds)-1
  do
    if is_resource_used problem j
    then
      begin
        if smt_use_quantifiers
        then
          begin
            Printf.fprintf channel
              "; resource #%d <= %d\n(assert (forall ((t Int)) "
              j problem.resource_bounds.(j);
            gen_smt_resource_constraint "t" j;
            output_string channel "))\n"
          end
        else
          begin
            (if problem.max_latency < 0
             then failwith "quantifier explosion needs max latency");
            for t=0 to problem.max_latency
            do
              Printf.fprintf channel
                "; resource #%d <= %d at t=%d\n(assert "
                j problem.resource_bounds.(j) t;
              gen_smt_resource_constraint (string_of_int t) j;
              output_string channel ")\n"
            done
          end
      end
  done;
  output_string channel "(check-sat)(get-model)\n";;
      
                  
let ilp_print_problem channel problem pb_type =
  let deadline = problem.max_latency in
  assert (deadline > 0);
  let nr_instructions = get_nr_instructions problem
  and nr_resources = get_nr_resources problem
  and successors = get_successors problem
  and predecessors = get_predecessors problem in
  let earliest_dates = get_earliest_dates predecessors
  and latest_dates = get_latest_dates deadline successors in

  let pb_var i t =
    Printf.sprintf "x%d_%d" i t in

  let gen_latency_constraint i_to i_from latency t_to =
    Printf.fprintf channel "\\ t[%d] - t[%d] >= %d when t[%d]=%d\n"
		   i_to i_from latency i_to t_to;
    Printf.fprintf channel "c_%d_%d_%d_%d: "
		   i_to i_from latency t_to;
        for t_from=earliest_dates.(i_from) to
              int_min latest_dates.(i_from) (t_to - latency)
        do
          Printf.fprintf channel "+1 %s " (pb_var i_from t_from)
        done;
        Printf.fprintf channel "-1 %s " (pb_var i_to t_to);
        output_string channel ">= 0\n"

  and gen_dual_latency_constraint i_to i_from latency t_from =
    Printf.fprintf channel "\\ t[%d] - t[%d] >= %d when t[%d]=%d\n"
      i_to i_from latency i_to t_from;
    Printf.fprintf channel "d_%d_%d_%d_%d: "
      i_to i_from latency t_from;
        for t_to=int_max earliest_dates.(i_to) (t_from + latency)
            to latest_dates.(i_to)
        do
          Printf.fprintf channel "+1 %s " (pb_var i_to t_to)
        done;
        Printf.fprintf channel "-1 %s " (pb_var i_from t_from);
        Printf.fprintf channel ">= 0\n"

  and gen_delta_constraint i_from i_to latency =
    if delta_encoding
    then  Printf.fprintf channel "l_%d_%d_%d: +1 t%d -1 t%d >= %d\n"
            i_from i_to latency i_to i_from latency

  in
  
  Printf.fprintf channel "\\ nr_instructions=%d deadline=%d\n" nr_instructions deadline;
  begin
    match pb_type with
    | SATISFIABILITY -> output_string channel "Minimize dummy: 0\n"
    | OPTIMIZATION ->
       Printf.fprintf channel "Minimize\nmakespan: t%d\n" nr_instructions
  end;
  output_string channel "Subject To\n";
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    let early = earliest_dates.(i) and late= latest_dates.(i) in
    Printf.fprintf channel "\\ t[%d] in %d..%d\ntimes%d: " i early late i;
    for t=early to late
    do
      Printf.fprintf channel "+1 %s " (pb_var i t)
    done;
    Printf.fprintf channel "= 1\n"
  done;

  for t=0 to deadline-1
  do
    for j=0 to nr_resources-1
    do
      let bound = problem.resource_bounds.(j)
      and coeffs = ref [] in
      for i=0 to nr_instructions-1
      do
        let usage = problem.instruction_usages.(i).(j) in
        if t >= earliest_dates.(i) && t <= latest_dates.(i)
           && usage > 0
        then coeffs := (i, usage) :: !coeffs 
      done;
      if !coeffs <> [] then
        begin
          Printf.fprintf channel "\\ resource #%d at t=%d <= %d\nr%d_%d: " j t bound j t;
          List.iter (fun (i, usage) ->
              Printf.fprintf channel "%+d %s " (-usage) (pb_var i t)) !coeffs;
          Printf.fprintf channel ">= %d\n" (-bound)
        end
    done
  done;
  
  List.iter
    (fun ctr ->
      if ctr.instr_to < nr_instructions then
        begin
          gen_delta_constraint ctr.instr_from ctr.instr_to ctr.latency;
          begin
            if direct_encoding
            then
              for t_to=earliest_dates.(ctr.instr_to) to latest_dates.(ctr.instr_to)
              do
	        gen_latency_constraint ctr.instr_to ctr.instr_from ctr.latency t_to
              done
          end;
          begin
            if reverse_encoding
            then
              for t_from=earliest_dates.(ctr.instr_from) to latest_dates.(ctr.instr_from)
              do
	        gen_dual_latency_constraint ctr.instr_to ctr.instr_from ctr.latency t_from
              done
          end
        end
    ) problem.latency_constraints;
  
  begin
    match pb_type with
    | SATISFIABILITY -> ()
    | OPTIMIZATION ->
       let final_latencies = Array.make nr_instructions 1 in
       List.iter (fun (i, latency) ->
	   final_latencies.(i) <- int_max final_latencies.(i) latency)
	 predecessors.(nr_instructions);
       for i_from = 0 to nr_instructions -1
       do
	 gen_delta_constraint i_from nr_instructions final_latencies.(i_from)
       done;
       for t_to=earliest_dates.(nr_instructions) to deadline
       do
         for i_from = 0 to nr_instructions -1
         do
	   gen_latency_constraint nr_instructions i_from final_latencies.(i_from) t_to
         done
       done
  end;
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    Printf.fprintf channel "ct%d : -1 t%d" i i;
    let early = earliest_dates.(i) and late= latest_dates.(i) in
    for t=early to late do
      Printf.fprintf channel " +%d %s" t (pb_var i t)
    done;
    output_string channel " = 0\n"
  done;
  output_string channel "Bounds\n";
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    let early = earliest_dates.(i) and late= latest_dates.(i) in
    begin
      Printf.fprintf channel "%d <= t%d <= %d\n" early i late;
      if true then
        for t=early to late do
          Printf.fprintf channel "0 <= %s <= 1\n" (pb_var i t)
        done
    end
  done;
  output_string channel "Integer\n";
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    Printf.fprintf channel "t%d " i
  done;
  output_string channel "\nBinary\n";
  for i=0 to (match pb_type with
              | OPTIMIZATION -> nr_instructions
              | SATISFIABILITY -> nr_instructions-1)
  do
    let early = earliest_dates.(i) and late= latest_dates.(i) in
    for t=early to late do
      output_string channel (pb_var i t);
      output_string channel " "
    done;
    output_string channel "\n"
  done;
  output_string channel "End\n";
  {
    mapper_pb_type = pb_type;
    mapper_nr_instructions = nr_instructions;
    mapper_nr_pb_variables = 0;
    mapper_earliest_dates = earliest_dates;
    mapper_latest_dates = latest_dates;
    mapper_var_offsets = [| |];
    mapper_final_predecessors = predecessors.(nr_instructions)
  };;

(* Guess what? Cplex sometimes outputs 11.000000004 instead of integer 11 *)

let positive_float_round x = truncate (x +. 0.5)
                           
let float_round (x : float) : int =
  if x > 0.0
  then positive_float_round x
  else - (positive_float_round (-. x))
  
let rounded_int_of_string x =  float_round (float_of_string x)
                             
let ilp_read_solution mapper channel =
  let times = Array.make
                (match mapper.mapper_pb_type with
                 | OPTIMIZATION -> 1+mapper.mapper_nr_instructions
                 | SATISFIABILITY -> mapper.mapper_nr_instructions) (-1) in
  try
    while true do
      let line = input_line channel in
      ( if (String.length line) < 3
        then failwith (Printf.sprintf "bad ilp output: length(line) < 3: %s" line));
      match String.get line 0 with
      | 'x' -> ()
      | 't' -> let space =
                 try String.index line ' '
                 with Not_found ->
                   failwith "bad ilp output: no t variable number"
               in
               let tnumber =
                 try int_of_string (String.sub line 1 (space-1))
                 with Failure _ ->
                   failwith "bad ilp output: not a variable number"
               in
               (if tnumber < 0 || tnumber >= (Array.length times)
                then failwith (Printf.sprintf "bad ilp output: not a correct variable number: %d (%d)" tnumber (Array.length times)));
               let value =
                 let s = String.sub line (space+1) ((String.length line)-space-1) in
                 try rounded_int_of_string s
                 with Failure _ ->
                   failwith (Printf.sprintf "bad ilp output: not a time number (%s)" s)
               in
               (if value < 0
                then failwith "bad ilp output: negative time");
               times.(tnumber) <- value
      | '#' -> ()
      | '0' -> ()
      | _ -> failwith (Printf.sprintf "bad ilp output: bad variable initial, line = %s" line)
    done;
    assert false
  with End_of_file ->
    Array.iteri (fun i x ->
        if i<(Array.length times)-1
           && x<0 then raise Unschedulable) times;
    times;;

let ilp_solver = ref "ilp_solver"

let problem_nr = ref 0

let ilp_scheduler pb_type problem =
  try
    let filename_in = Printf.sprintf  "problem%05d.lp" !problem_nr
    and filename_out = Printf.sprintf "problem%05d.sol" !problem_nr in
    incr problem_nr;
    let mapper = with_out_channel (open_out filename_in)
      (fun opb_problem -> ilp_print_problem opb_problem problem pb_type) in

    begin
      match Unix.system (!ilp_solver ^ " " ^ filename_in ^ " " ^ filename_out) with
      | Unix.WEXITED 0 ->
         Some (with_in_channel
                 (open_in filename_out)
                 (fun opb_solution ->
                   adjust_check_solution mapper
                     (ilp_read_solution mapper opb_solution)))
      | Unix.WEXITED _ -> failwith "failed to start ilp solver"
      | _ -> None
    end
  with
  | Unschedulable -> None;;

let current_utime_all () =
  let t = Unix.times() in
  t.Unix.tms_cutime +. t.Unix.tms_utime;;

let utime_all_fn fn arg =
  let utime_start = current_utime_all () in
  let output = fn arg in
  let utime_end = current_utime_all () in
  (output, utime_end -. utime_start);;
    
let cascaded_scheduler (problem : problem) =
  let (some_initial_solution, list_scheduler_time) =
    utime_all_fn (validated_scheduler list_scheduler) problem in
  match some_initial_solution with
  | None -> None
  | Some initial_solution ->
     let (solution, reoptimizing_time) = utime_all_fn (reoptimizing_scheduler (validated_scheduler (ilp_scheduler SATISFIABILITY)) initial_solution) problem in
     begin
       let latency2 = get_max_latency solution
       and latency1 = get_max_latency initial_solution in
       Printf.printf "postpass %s: %d, %d, %d, %g, %g\n"
		     (if latency2 < latency1 then "REOPTIMIZED" else "unchanged")
		     (get_nr_instructions problem)
		     latency1 latency2
		     list_scheduler_time reoptimizing_time;
       flush stdout
     end;
     Some solution;;

let scheduler_by_name name =
  match name with
  | "ilp" -> validated_scheduler cascaded_scheduler
  | "list" -> validated_scheduler list_scheduler
  | "revlist" -> validated_scheduler reverse_list_scheduler
  | "regpres" -> validated_scheduler regpres_scheduler
  | "regpres_old" -> validated_scheduler reg_pres_scheduler_old
  | "regpres_bis" -> validated_scheduler reg_pres_scheduler_bis
  | "mris" -> validated_scheduler mris_scheduler
  | "greedy" -> greedy_scheduler
  | s -> failwith ("unknown scheduler: " ^ s);;
