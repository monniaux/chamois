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
open RTLcommonaux
open RTLtyping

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
  typing : regenv;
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
type solution_order = int array
type ren_map = (reg * bool) list array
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

module IS = Set.Make (Int)

(* an algorithm that gives a sequence with near optimally minimal
 * register usage *)
module Lineage =
  struct
    type lineage = { list: int list; back: int; reg_class: AST.typ }
    let make list reg_class =
      match List.rev list with
      | [] -> assert false
      | x :: _ -> { list; back = x; reg_class }
    let to_list x = x.list
    let front x = List.hd x.list
    let back x = x.back
    let get_reg_class x = x.reg_class
    let concat l =
      match l with
      | [] -> assert false
      | x :: l ->
          let reg_class = x.reg_class in
          assert (List.for_all (fun x -> x.reg_class = reg_class) l);
          make (List.concat (List.map to_list (x :: l))) reg_class
  end

let mris_scheduler (problem : problem) live_regs_entry live_regs_exit : (solution_order * ren_map) option =
  let nr_instructions = get_nr_instructions problem
  and nr_liveins = List.length (Regset.elements live_regs_entry)
  and successors = get_successors problem
  and predecessors = get_predecessors problem in
  let times = Array.make (nr_instructions + 1) None
  and schedule_order = ref []
  and class_r r = problem.typing r in

  debug_flag := true;

  debug "\nliveins:";
  List.iter (fun r -> debug " %d" (p2i r)) (Regset.elements live_regs_entry);
  debug "\nliveouts:";
  List.iter (fun r -> debug " %d" (p2i r)) (Regset.elements live_regs_exit);
  debug "\n";

  debug "successors:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l) -> debug " (%d, %d)" i l) l;
    debug "\n") successors;

  let counts, mentions =
    match problem.reference_counting with
    | Some (l, r) -> l, r
    | None -> assert false in

  (* map instructions that define new registers *)
  let def_reg_map = Hashtbl.create 42
  and def_map_reg = Hashtbl.create 42 in
  let update_reg_maps i r =
    Hashtbl.add def_reg_map i r;
    (match Hashtbl.find_opt def_map_reg r with
     | Some l -> Hashtbl.replace def_map_reg r (i :: l)
     | None -> Hashtbl.add def_map_reg r [i]) in
  Array.iteri (fun i l ->
    match List.find_opt (fun (_, arg) -> not arg) l with
    | Some (r, _) -> update_reg_maps i r;
    | _ -> ()) mentions;

  (* ddg will contain all dependencies and raw+reg def info 
   * liveouts: at index nr_instructions
   * lineins: at index (nr_instructions+1).. *)
  let ddg_liveout = nr_instructions in
  let ddg_is_liveout i = i = ddg_liveout in
  let ddg_is_livein i = i > nr_instructions in
  let ddg_is_node i = i < nr_instructions in
  let build_ddg mentions successors =
    let pre_ddg = Array.mapi (fun inst_from l ->
      let deps = List.map (fun (instr_to, lat) ->
        (instr_to, lat + 1, (* lat + 1 -> avoid graph cycles *)
         match Hashtbl.find_opt def_reg_map inst_from with
         | Some reg when
           List.exists (fun (reg', arg) -> arg && (reg = reg')) mentions.(instr_to) ->
             Some reg
         | _ -> None)) l in 
      deps) successors in
    let ddg = Array.make (nr_instructions + 1 + nr_liveins) [] in
    Array.blit pre_ddg 0 ddg 0 nr_instructions;
    (* adding liveins deps *)
    let find_usages reg mentions live_regs_exit =
      let mentions = Array.to_list mentions in
      let mentions = 
        List.append mentions 
        [Regset.fold (fun r l -> (r, true) :: l) live_regs_exit []] in
      let rec all_before_redef reg mentions =
        match mentions with
        | l :: mentions' ->
            if List.exists (fun (reg', arg) -> not arg && reg = reg') l then
              [l]
            else
              l :: (all_before_redef reg mentions')
        | [] -> [] in
      List.find_all (fun (i, l) ->
        List.exists (fun (reg', arg) -> arg && reg' = reg) l) 
      (List.mapi (fun i e -> (i, e)) (all_before_redef reg mentions)) |>
      List.map fst in
    let livein_deps =
      List.fold_left (fun acc reg ->
        (match find_usages reg mentions live_regs_exit with
         | [] -> [(ddg_liveout, reg)]
         | l -> List.map (fun instr_to -> (instr_to, reg)) l) :: acc)
      [] (Regset.elements live_regs_entry) in
    (* reverse order due to list append *)
    let livein_deps = List.rev livein_deps in
    List.iteri (fun i l -> List.iter (fun (n, r) ->
      let i' = nr_instructions + 1 + i in
      update_reg_maps i' r;
      ddg.(i') <- (n, 1, Some r) :: ddg.(i')) l) livein_deps;
    (* adding liveouts deps *)
    let find_last_def reg mentions =
      List.find_map (fun (i, l) ->
        if List.exists (fun (reg', arg) -> (not arg) && reg' = reg) l then
          Some i
        else None) (List.(rev @@ mapi (fun i e -> (i, e)) (Array.to_list mentions))) in
    List.iter (fun reg ->
      match find_last_def reg mentions with
      | Some instr ->
          ddg.(instr) <- (nr_instructions, 1, Some reg) :: ddg.(instr)
      | None -> ()) (Regset.elements live_regs_exit);
    (* adding dependencies to liveout sink (forcing lineage fusion) *)
    let ddg = Array.mapi (fun i l ->
      if l = [] && ddg_is_node i then [(nr_instructions, 1, None)]
      else l) ddg in
    (* adding dependencies from liveins to DAG roots *)
    let no_pred = Array.fold_left (fun no_pred (i, l) -> 
      if l = [] then i :: no_pred else no_pred) [] 
      (Array.mapi (fun i e -> (i, e)) predecessors) in
    let ddg = Array.mapi (fun i l ->
      if ddg_is_livein i then
        List.append l (List.map (fun n -> (n, 1, None)) no_pred)
      else l) ddg in
    ddg in

  let ddg = build_ddg mentions successors in

  debug "ddg:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l, r) ->
      debug " (%d, %d, %s)" i l 
        (match r with
         | Some r -> Printf.sprintf "Some %d" (RTLcommonaux.p2i r)
         | None -> "None")) l;
         debug "\n") ddg;

  let compute_height ddg =
    let nr = Array.length ddg in
    let ht =  Array.make nr (-1) in
    let rec height i =
      match ht.(i) with
      | -2 -> failwith "InstructionScheduler: the dependency graph has cycles"
      | -1 -> ht.(i) <- -2;
        let x = List.fold_left (fun cur (j, lat, _) ->
          int_max cur (lat + (height j))) 1 ddg.(i) in
        ht.(i) <- x; x
      | x -> x in
    Array.mapi (fun i _ -> height i) ht in

  (* lineage formation *)
  let lineage_formation ddg ht =
    let module DDGSet = Set.Make (struct
      type t = int
      let compare x y =
        match !ht.(x) - !ht.(y) with
        | 0 -> y - x
        | z -> z
      end) in
    let get_nodes ddg = List.mapi (fun i (b, _) ->
      if b then Some i else None) (Array.to_list ddg) |> 
      List.filter_map Fun.id |> List.to_seq |> DDGSet.of_seq in
    let get_raw_succ n ddg =
      List.filter_map (fun (n', _, reg) ->
        if Option.is_some reg then Some n' else None) (snd ddg.(n)) |> 
      List.to_seq |> IS.of_seq in
    let take_a_lineage nodes ht in_lin ddg =
      match DDGSet.max_elt_opt (DDGSet.filter (fun n ->
        not (IS.mem n in_lin) && fst ddg.(n)) nodes) with
      | None -> None
      | Some vi ->
          let cur_lin = [vi]
          and in_lin = IS.add vi in_lin in
          let rec continue_lineage vi' cur_lin recomp in_lin =
            let children = get_raw_succ vi' ddg in
            match DDGSet.min_elt_opt (DDGSet.filter (fun n ->
              IS.mem n children && fst ddg.(n)) nodes) with
            | Some vj ->
                IS.iter (fun vk ->
                  if vk <> vj then
                    ddg.(vk) <- (fst ddg.(vk), (vj, 1, None) :: (snd ddg.(vk)))) children;
                let recomp = recomp || (IS.cardinal children > 1)
                and cur_lin = vj :: cur_lin in
                if IS.mem vj in_lin then
                  cur_lin, recomp, in_lin
                else 
                  let regi = Hashtbl.find_opt def_reg_map vi'
                  and regj = Hashtbl.find_opt def_reg_map vj in
                  (match regi, regj with
                   | Some regi, Some regj when (class_r regi) <> (class_r regj) ->
                       cur_lin, recomp, in_lin
                   | _ -> continue_lineage vj cur_lin recomp (IS.add vj in_lin))
            | _ -> cur_lin, recomp, in_lin in
          let cur_lin, recomp, in_lin = continue_lineage vi cur_lin false in_lin in
          let nodes =
            if recomp
            then (ht := compute_height (Array.map snd ddg); get_nodes ddg)
            else nodes in
          Some (nodes, ht, in_lin, cur_lin) in
    let rec take_while nodes ht in_lin ddg lineages =
      match take_a_lineage nodes ht in_lin ddg with
      | Some (nodes, ht, in_lin, lin) ->
          take_while nodes ht in_lin ddg (lin :: lineages)
      | None -> nodes, ht, in_lin, lineages in
    (* 1: form livein(r) -> liveout(r) lineages *)
    let lilo_regs = Regset.filter (fun r -> 
      match Hashtbl.find_opt def_map_reg r with
      | Some l -> List.for_all ddg_is_livein l
      | None -> false) (Regset.inter live_regs_entry live_regs_exit) in
    let ddg' = Array.mapi (fun i l ->
      ((if ddg_is_liveout i then
          not (Regset.is_empty lilo_regs)
        else match Hashtbl.find_opt def_reg_map i with
        | Some r -> Regset.mem r lilo_regs
        | None -> false), l)) ddg in
    let nodes, ht, in_lin, lineages = take_while (get_nodes ddg') ht IS.empty ddg' [] in
    (* 2: form livein(r) -> redefs(r) -> liveout(r) lineages *)
    (* TODO: maybe finish this *)
    (* 3: form !livein(r) -> inst -> liveout(r) lineages *)

    (* 4: classic formation *)

    (* finally returning lineages *)
    let lineages = List.map (fun l ->
      (* reversing order due to list append *)
      let l = List.rev l in
      let reg_class =
        match List.find_map (fun n ->
          Hashtbl.find_opt def_reg_map n) l with
        | Some rc -> (class_r rc)
        | None -> RTLtypes.default in
      Lineage.make l reg_class) lineages in
    debug "\nlineages:";
    List.iteri (fun i l ->
      debug "\n .(%d):" i;
      List.iter (debug " %d") (Lineage.to_list l);
      debug " %s" 
        (match Lineage.get_reg_class l with
         | AST.Tint -> "Tint"
         | AST.Tfloat -> "Tfloat"
         | _ -> "unknown")) lineages;
    debug "\n";
    lineages in

(*
  let lineage_formation ddg ht =
    let module DDGSet = Set.Make (struct
      type t = int
      let compare x y =
        match !ht.(x) - !ht.(y) with
        | 0 -> y - x
        | z -> z
      end) in
    let nr = Array.length ddg in
    let get_nodes () = DDGSet.add_seq Seq.(ints 0 |> take nr) DDGSet.empty in
    let get_raw_succ n ddg =
      List.filter_map (fun (n', _, reg) ->
        if Option.is_some reg then Some n' else None) ddg.(n) |> 
      List.to_seq |> IS.of_seq in
    let choose_lineage_first in_lin nodes live_regs_exit def_reg_map =
      match DDGSet.min_elt_opt (DDGSet.filter (fun n ->
        not (IS.mem n in_lin) && match Hashtbl.find_opt def_reg_map n with
        | Some reg -> Regset.mem reg live_regs_exit
        | None -> false) nodes) with
      | Some n -> Some n
      | None -> 
          (match DDGSet.max_elt_opt (DDGSet.filter (fun n ->
             not (IS.mem n in_lin) && match Hashtbl.find_opt def_reg_map n with
             | Some reg -> Regset.mem reg live_regs_entry
             | None -> false) nodes) with
           | Some n -> Some n
           | None -> DDGSet.max_elt_opt (DDGSet.filter (fun n -> not (IS.mem n in_lin)) nodes)) in
    let rec compute_lineages nodes in_lin ht lineages =
(*       match DDGSet.max_elt_opt (DDGSet.filter (fun n -> not (IS.mem n in_lin)) nodes) with *)
      match choose_lineage_first in_lin nodes live_regs_exit def_reg_map with
      | None -> lineages
      | Some vi ->
          let cur_lin = [vi]
          and in_lin = IS.add vi in_lin in
          let rec continue_lineage vi' cur_lin recomp in_lin =
            let children = get_raw_succ vi' ddg in
            match DDGSet.min_elt_opt (DDGSet.filter (fun n -> IS.mem n children) nodes) with
            | Some vj ->
                IS.iter (fun vk ->
                  if vk <> vj then
                    ddg.(vk) <- (vj, 1, None) :: ddg.(vk)) children;
                let recomp = recomp || (IS.cardinal children > 1)
                and cur_lin = vj :: cur_lin in
                if IS.mem vj in_lin then
                  cur_lin, recomp, in_lin
                else 
                  let regi = Hashtbl.find_opt def_reg_map vi'
                  and regj = Hashtbl.find_opt def_reg_map vj in
                  (match regi, regj with
                   | Some regi, Some regj when (class_r regi) <> (class_r regj) ->
                       cur_lin, recomp, in_lin
                   | _ -> continue_lineage vj cur_lin recomp (IS.add vj in_lin))
            | _ -> cur_lin, recomp, in_lin in
          let cur_lin, recomp, in_lin = continue_lineage vi cur_lin false in_lin in
          let nodes = if recomp
            then (ht := compute_height ddg; get_nodes ())
            else nodes in
          let lineages = cur_lin :: lineages in
          compute_lineages nodes in_lin ht lineages in
    let lineages = compute_lineages (get_nodes ()) IS.empty ht [] in 
    let ret = List.map (fun l ->
      (* reversing order due to list append *)
      let l = List.rev l in
      let reg_class =
        match List.find_map (fun n ->
          Hashtbl.find_opt def_reg_map n) l with
        | Some rc -> (class_r rc)
        | None -> RTLtypes.default in
      Lineage.make l reg_class) lineages in
    ret in
*)

  let ht = compute_height ddg in
  let lineages = lineage_formation ddg (ref ht) in

  ignore (assert false);

  debug "\nlineages:";
  List.iteri (fun i l ->
    debug "\n .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug " %s" 
      (match Lineage.get_reg_class l with
       | AST.Tint -> "Tint"
       | AST.Tfloat -> "Tfloat"
       | _ -> "unknown")) lineages;
  debug "\n";

  debug "\ndef_reg_map:";
  Hashtbl.iter (fun k v ->
    debug "\n .(%d): %d, %s" k (p2i v) 
      (match class_r v with
       | AST.Tint -> "Tint"
       | AST.Tfloat -> "Tfloat"
       | _ -> "unknown")) def_reg_map;
  debug "\n";

  (* reachability relation *)
  let topological_order ddg =
    let rec dfs n ddg unmark =
      if not (IS.mem n unmark) then [], unmark else
      let l, unmark = List.fold_left (fun (l, unmark) (n', _, _) ->
        let l', unmark' = dfs n' ddg unmark in
        (List.append l' l, unmark')) ([], unmark) ddg.(n) in
      (n :: l, IS.remove n unmark) in
    let rec continue ddg unmark =
      match IS.choose_opt unmark with
      | None -> []
      | Some n ->
          let l, unmark = dfs n ddg unmark in
          List.append (continue ddg unmark) l in
    let unmarked = Seq.(ints 0 |> take (Array.length ddg)) |> IS.of_seq in
    continue ddg unmarked in
  let order = topological_order ddg in

  (* S and E sets *)
  let s_set, e_set = List.fold_left (fun (s1, s2) l ->
    let x1, x2 = Lineage.front l, Lineage.back l in
    (IS.add x1 s1, IS.add x2 s2)) (IS.empty, IS.empty) lineages in

  (* this array contains all the predecessors nodes in S *)
  let reach_ddg = Array.make (Array.length ddg) IS.empty in
  List.iter (fun n ->
    if IS.mem n s_set
    then reach_ddg.(n) <- IS.add n reach_ddg.(n);
    List.iter (fun (c, _, _) ->
      reach_ddg.(c) <- IS.union reach_ddg.(n) reach_ddg.(c)) ddg.(n)) order;

  let reach = Hashtbl.create 42 in
  let reaches_memo x y =
    match Hashtbl.find_opt reach (x, y) with
    | None -> 
        let b = IS.mem x reach_ddg.(y) in
        Hashtbl.add reach (x, y) b;
        b
    | Some b -> b in

  (* lineage fusion *)
  let lineage_fusion_lives_cond l1 l2 ddg def_reg_map =
    debug "\ntested fusion live with";
    debug " [%d; %d) and" (Lineage.front l1) (Lineage.back l1);
    debug " [%d; %d)" (Lineage.front l2) (Lineage.back l2);
    let f1 = Lineage.front l1
    and b2 = Lineage.back l2 in
    let dep2 = List.find_map (fun i1 ->
      List.find_opt (fun (i2, _, r) ->
        ddg_is_liveout i2 && Option.is_some r) ddg.(i1)) (Lineage.to_list l2) in
    match ddg_is_livein f1, ddg_is_liveout b2, Hashtbl.find_opt def_reg_map f1, dep2 with
    | true, true, Some r1, Some (_, _, Some r2) -> r1 = r2
    | true, _, Some _, Some (_, _, None)
    | true, _, None, Some _ -> assert false (* should never happen *)
    | _ -> true in
  let lineage_fusion lineages ddg ht =
    let rec loop lineages ht =
      let s_set, e_set = List.fold_left (fun (s1, s2) l ->
        let x1, x2 = Lineage.front l, Lineage.back l in
        (IS.add x1 s1, IS.add x2 s2)) (IS.empty, IS.empty) lineages in
      let lineages = List.sort (fun l1 l2 ->
        let l1, l2 = Lineage.to_list l1, Lineage.to_list l2 in
        List.compare (fun a b -> ht.(a) - ht.(b)) l1 l2) lineages in
      match Seq.find_map (fun (dg, cf) ->
          let d, g = Lineage.front dg, Lineage.back dg
          and c, f = Lineage.front cf, Lineage.back cf in
          if (d <> c && g <> f) &&
             (ddg_is_node g || d = g) &&
             (ddg_is_node c || c = f) &&
             (Lineage.get_reg_class dg = Lineage.get_reg_class cf) &&
             (lineage_fusion_lives_cond dg cf ddg def_reg_map) &&
             not (reaches_memo c g) && (reaches_memo d f)
          then Some (dg, cf)
        else None) 
        ((Seq.map (fun x -> Seq.map (fun y ->
            (x, y)) (List.rev lineages |> List.to_seq)) 
          (List.to_seq lineages)) |> Seq.concat) with
      | Some (dg, cf) ->
          let d, g = Lineage.front dg, Lineage.back dg
          and c, f = Lineage.front cf, Lineage.back cf in
          (* found R(c, g) = 0 & R(d, f) = 1 *)
          debug "\nfound that R(%d, %d) = 0 and R(%d, %d) = 1" c g d f;
          (* change DDG and height table *)
          ddg.(g) <- (c, 1, None) :: ddg.(g);
          let ht = compute_height ddg in
          (* R(x,y) = 1 for all x in S that verify R(x,g) = 1, y in E that verify R(c,y) = 1 *)
          let all_x = IS.filter (fun x ->
            reaches_memo x g) s_set in
          let all_y = IS.filter (fun y ->
            reaches_memo c y) e_set in
          IS.iter (fun e ->
            reach_ddg.(e) <- IS.union reach_ddg.(e) all_x;
            IS.iter (fun s ->
              Hashtbl.replace reach (s, e) true) all_x) all_y;
          (* fusing lineages [d, g) and [c, f) *)
          debug "\nfusing lineage [%d, %d) with [%d, %d)" d g c f;
          loop ((Lineage.concat [dg; cf]) :: (List.filter (fun l ->
            let x1, x2 = Lineage.front l, Lineage.back l in
            not ((x1 = d && x2 = g) || (x1 = c && x2 = f))) lineages)) ht
      | None -> lineages in
    loop lineages ht in

  let ht = compute_height ddg in
  let lineages = lineage_fusion lineages ddg ht in

  (* generating LIG *)
  let neighbors i_l lineages =
    List.filter (fun (_, l') ->
      let l = lineages.(i_l) in
      let lf, l'f = Lineage.front l, Lineage.front l'
      and lb, l'b = Lineage.back l, Lineage.back l' in
      (lf <> l'f) &&
      (((reaches_memo lf l'b) &&
        (reaches_memo l'f lb)) ||
       (Lineage.get_reg_class l <> Lineage.get_reg_class l') ||
       (ddg_is_livein lf && ddg_is_livein l'f)))
    (Array.mapi (fun i x -> (i, x)) lineages |> Array.to_list) |> List.map fst in

  (* transforming lineage to array for easier graph manipulation *)
  let lineages = Array.of_list lineages in
  let lig = Array.mapi (fun i l -> neighbors i lineages) lineages in

  (* maximum cardinality search (MCS) *)
  (* gives a good ordering for greedy graph coloring *)
  let mcs lig =
    let n = Array.length lig in
    let lig = Array.copy lig in
    let lambda = Hashtbl.create 42 in
    Hashtbl.add_seq lambda (Seq.(ints 0 |> take n |> map (fun i -> (i, 0))));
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
      v::acc) [] (Seq.(ints 0 |> take n)) |> List.rev in

  let ordering = mcs lig in

  (* returns a new fresh register *)
  let get_freg () =
    reg := !reg + 1;
    i2p !reg in

  (* sometimes instructions don't be colored because they have no dependency (e.g. Nop) *)
  let color_lig_greedy lig ordering =
    let first_freg = get_freg () in
    let n = Array.length lig in
    let coloring = Array.make n None in
    List.iter (fun v ->
      let c_n = List.fold_left (fun s u -> 
        match coloring.(u) with
        | Some c -> Regset.add c s
        | None -> s) Regset.empty lig.(v) in
      let c = Seq.find (fun c -> not (Regset.mem c c_n)) (Seq.ints (p2i first_freg) |> Seq.map i2p) in 
      coloring.(v) <- c) ordering;
    let ret = Array.map Option.get coloring in
    reg := Array.fold_left max 1 (Array.map p2i ret);
    ret in

  (* coloring the LIG *)
  let colors = color_lig_greedy lig ordering in
  let lineages_color = Array.combine lineages colors in
  let s_colors = Hashtbl.create 42
  and e_colors = Hashtbl.create 42 in
  Array.iter (fun (l, c) ->
    Hashtbl.add s_colors (Lineage.front l) c) lineages_color;
  Array.iter (fun (l, c) ->
    let x = Lineage.back l in
    match Hashtbl.find_opt e_colors x with
    | None ->
        Hashtbl.add e_colors x (Regset.singleton c)
    | Some c_s ->
        Hashtbl.replace e_colors x (Regset.add c c_s)) lineages_color;

  (* register constraints *)
  let all_regs = Array.fold_left (fun s (_, c) -> Regset.add c s) Regset.empty lineages_color in
  let livein_regs = 
    Seq.(ints (nr_instructions + 1) |> 
         take nr_liveins |> 
         fold_left (fun s i ->
           Regset.add (Hashtbl.find s_colors i) s) Regset.empty) in
  let available_regs = ref (Regset.diff all_regs livein_regs) in

  (* restore scheduling variables *)
  let build_pred desc =
    let pred = Array.make (Array.length desc + 1) [] in
    Array.iteri (fun instr_from dsc ->
      List.iter (fun (instr_to, lat) ->
        pred.(instr_to) <- (instr_from, lat) :: pred.(instr_to)) dsc) desc;
    pred in

  Array.blit (Array.map (List.map (fun (inst, lat, _) -> (inst, lat - 1))) ddg) 0 successors 0 nr_instructions;
  let predecessors = build_pred successors in
  let priorities = critical_paths successors in

  debug "\nlineages_color:\n";
  Array.iteri (fun i (l, c) ->
    debug " .(%d):" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug ", color: %d\n" (p2i c)) lineages_color;

  debug "\ns_colors:\n";
  Hashtbl.iter (fun k v -> debug " .(%d): %d\n" k (p2i v)) s_colors;
  debug "\ne_colors:\n";
  Hashtbl.iter (fun k v ->
    debug " .(%d):" k;
    Regset.elements v |> List.iter (fun i -> debug " %d" (p2i i));
    debug "\n") e_colors;

  debug "\navailable_regs: ";
  Regset.elements !available_regs |> List.iter (fun i -> debug " %d" (p2i i));
  debug "\n";

  debug "ddg:\n";
  Array.iteri (fun i l ->
    debug " .(%d):" i;
    List.iter (fun (i, l, r) ->
      debug " (%d, %d, %s)" i l 
        (match r with
         | Some r -> Printf.sprintf "Some %d" (RTLcommonaux.p2i r)
         | None -> "None")) l;
    debug "\n") ddg;
  debug "ht:\n";
  Array.iteri (fun i t ->
    debug " .(%d): %d\n" i t) ht;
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
      if ddg_is_node i && preds = []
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
    debug "\navailable regs: ";
    Regset.elements !available_regs |>
    List.iter (fun i -> debug "%d " (p2i i));
    debug "\n";
    let result = ref None in
    try
      (InstrSet.iter (fun i ->
        if vector_less_equal usages.(i) current_resources &&
           (match Hashtbl.find_opt s_colors i with
            | Some reg_i -> Regset.mem reg_i !available_regs
            | None -> true) then
          (update_resources i usages;
           result := Some i;
           raise Exit)) ready;
      None)
    with Exit -> !result in
  let will_deadlock ready usages =
    let all_ready = Array.fold_left (fun s ready ->
      InstrSet.union s ready) InstrSet.empty ready in
    let deadlocks = 
      (Option.is_none 
        (attempt_scheduling all_ready problem.instruction_usages)) &&
      not (InstrSet.is_empty all_ready) in
    deadlocks
  in
  let earliest_instr ready =
    Array.find_map InstrSet.min_elt_opt ready in
  let advance_time_or_register ready usages =
    (* if no further instruction can solve the deadlock *)
    (* change the lineage's register *)
    if current_resources = problem.resource_bounds && 
       (will_deadlock ready problem.instruction_usages) then
      (let instr = Option.get (earliest_instr ready) in
       let l = Option.get @@ Array.find_opt (fun l ->
           Lineage.front l = instr) lineages in
       let freg = match Regset.choose !available_regs with 
         | None -> get_freg ()
         | Some r -> r in
       let fl, bl = Lineage.front l, Lineage.back l in
       debug "\nchanging register for lineage [%d, %d) to reg %d" fl bl (p2i freg);
       Hashtbl.replace s_colors fl freg;
       Hashtbl.replace e_colors bl (Regset.add freg (Hashtbl.find e_colors bl));
       available_regs := Regset.add freg !available_regs)
    (* else, advance time *)
    else
      advance_time ()
    in
  let schedule_finished ready =
    InstrSet.is_empty (Array.fold_left (fun s ready ->
      InstrSet.union s ready) InstrSet.empty ready) in
  while not (schedule_finished ready) && !current_time < max_time do
    if (InstrSet.is_empty ready.(!current_time))
    then advance_time_or_register ready problem.instruction_usages
    else
      match attempt_scheduling ready.(!current_time)
        problem.instruction_usages
      with
      | Some i ->
        debug "\nissuing instruction %d" i;
        schedule_order := i :: !schedule_order;
        assert(times.(i) = None);
        (* taking care of locking and freeing registers *)
        (match Hashtbl.find_opt s_colors i with
         | Some reg_i ->
             available_regs := Regset.remove reg_i !available_regs
         | None -> ());
        (match Hashtbl.find_opt e_colors i with
         | Some to_free ->
             available_regs := Regset.union to_free !available_regs
         | None -> ());
        times.(i) <- Some !current_time;
        ready.(!current_time) <- InstrSet.remove i ready.(!current_time);
        List.iter (fun (instr_to, _) ->
          if ddg_is_node instr_to || ddg_is_liveout instr_to then
            match earliest_time instr_to with
            | None -> ()
            (* freeing liveout registers *)
            | Some _ when ddg_is_liveout instr_to ->
                let free_regs = Hashtbl.find e_colors instr_to in
                debug "\nfreeing liveout registers";
                available_regs := Regset.union !available_regs free_regs
            (* forwarding intruction to earliest time *)
            | Some to_time ->
                debug "\nforwarding instruction %d to time %d" instr_to to_time;
                ready.(to_time) <- InstrSet.add instr_to ready.(to_time))
          successors.(i);
          successors.(i) <- []
      | None -> advance_time_or_register ready problem.instruction_usages
  done;

  debug "\nliveins:";
  List.iter (fun r -> debug " %d" (p2i r)) (Regset.elements live_regs_entry);
  debug "\nliveouts:";
  List.iter (fun r -> debug " %d" (p2i r)) (Regset.elements live_regs_exit);
  debug "\n";

  (* scheduling may have changed the register <-> lineage color relation,
     and remove sink node, it does not define new registers *)
  let lineage_colors = List.filter_map (fun l ->
    let nl = List.(rev (Lineage.to_list l) |> tl |> rev) in
    match nl with
    | [] -> None
    | nl -> Some (Lineage.make nl (Lineage.get_reg_class l), 
                  Hashtbl.find s_colors (List.hd nl))) 
  (Array.to_list lineages) in

  schedule_order := List.rev !schedule_order;

  debug "\nlineage_colors (before liveins rename):";
  List.iteri (fun i (l, c) ->
    debug "\n .(%d): [" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug " ) : %d" (p2i c)) lineage_colors;

  (* renaming registers to corresponding liveins name *)
  let update_lineage_regs lineage_colors live_regs_entry live_regs_exit =
    let rec fill_loop lin_list new_lin_list =
      match List.find_map (fun (l, c) ->
        let f, b = Lineage.front l, Lineage.back l in
        match Hashtbl.find_opt def_reg_map f, Hashtbl.find_opt def_reg_map b with
        | Some reg, _ when Regset.mem reg live_regs_entry -> Some (c, reg)
        | _, Some reg when Regset.mem reg live_regs_exit -> Some (c, reg)
        | _ -> None) lin_list with
      | Some (reg, reg') ->
          let append_new = 
            List.(filter (fun (l, c) -> reg = c) lin_list |> 
                  map (fun (l, _) -> l, reg')) in
          let process_next = List.filter (fun (l, c) -> reg <> c) lin_list in
          fill_loop process_next (List.append append_new new_lin_list)
      | None -> List.append new_lin_list lin_list in
    let lineage_colors = fill_loop lineage_colors [] in
    Array.of_list lineage_colors in

  let lineage_colors = update_lineage_regs lineage_colors live_regs_entry live_regs_exit in

  debug "\nlineage_colors (after liveins rename):";
  Array.iteri (fun i (l, c) ->
    debug "\n .(%d): [" i;
    List.iter (debug " %d") (Lineage.to_list l);
    debug " ) : %d" (p2i c)) lineage_colors;

  debug "\nsolution:";
  Array.iteri (fun i s ->
    debug "\n.(%d): %s" i (match s with | Some s -> Printf.sprintf "Some %d" s | None -> "None")) times;

  debug "\nschedule_order:";
  List.iter (debug " %d") !schedule_order;
  debug "\n";

  let compute_ren_map order mentions lineages_colors =
    Array.sort (fun (l1, _) (l2, _) ->
      List.length (Lineage.to_list l2) - List.length (Lineage.to_list l1)) lineages_colors;
    debug "\nlineage_colors:";
    Array.iteri (fun i (l, c) ->
      debug "\n .(%d): [" i;
      List.iter (debug " %d") (Lineage.to_list l);
      debug " ) : %d" (p2i c)) lineage_colors;
    let reg_assign = Array.make (Array.length ddg) Regset.empty in
    Array.iter (fun (l, c) ->
      List.iter (fun i -> 
        reg_assign.(i) <- Regset.add c reg_assign.(i)) (Lineage.to_list l)) lineage_colors;
    debug "\nreg_assign:";
    Array.iteri (fun i c ->
      debug "\n .(%d):" i;
      List.iter (fun r -> debug " %d" (p2i r)) (Regset.elements c)) reg_assign;
    debug "\n";
    let new_mentions = Array.make (Array.length mentions) [] in
    let rec apply_regs rm order processed =
      match order with
      | i :: order ->
          let inst = mentions.(i) in
          let rm, new_mentions_inst = List.fold_left_map (fun rm (reg, arg) ->
            if arg then
              (rm, if Regset.mem reg live_regs_entry then 
                     ((Regset.singleton reg), arg)
                   else 
                     (Regmap.get reg rm, arg))
            else
              let new_reg = reg_assign.(i) in
              let rm = 
                if Regset.elements new_reg |> List.length = 1
                then
                  (let new_reg = Regset.choose new_reg |> Option.get in
                   List.iter (fun i -> 
                     let n_inst = new_mentions.(i) in 
                     let n_inst = List.map (fun (reg, arg) -> 
                       ((if Regset.elements reg |> List.length > 1 then
                           Regset.remove new_reg reg
                         else reg), arg)) n_inst in 
                     new_mentions.(i) <- n_inst) processed;
                     Regmap.map (fun reg -> 
                       if Regset.elements reg |> List.length > 1 then
                         Regset.remove new_reg reg
                       else
                         reg) rm)
                else rm in
              Regmap.set reg new_reg rm, (new_reg, arg)) rm inst in
          new_mentions.(i) <- new_mentions_inst;
          apply_regs rm order (i :: processed)
      | [] -> () in 
    apply_regs (Regmap.init (Regset.empty)) order [];
    Array.map (List.map (fun (reg, arg) ->
      (Regset.choose reg |> Option.get, arg))) new_mentions in

  let new_mentions = compute_ren_map !schedule_order mentions lineage_colors in

  debug "\nmentions:";
  Array.iteri (fun i l ->
    debug "\n .(%d):" i;
    List.iter (fun (reg, arg) -> debug " (%d, %s)" (p2i reg) (if arg then "arg" else "dst")) l) mentions;
  debug "\nnew_mentions:";
  List.iter (fun i ->
    let l = new_mentions.(i) in
    debug "\n .(%d):" i;
    List.iter (fun (reg, arg) -> debug " (%d, %s)" (p2i reg) (if arg then "arg" else "dst")) l) !schedule_order;
  debug "\n";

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
    Some ((Array.of_list !schedule_order), new_mentions)
  with Exit -> None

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
  (* debug_flag := true; *)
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
  | "mris" -> failwith "mris has been selected in scheduler_by_name"
  | "greedy" -> greedy_scheduler
  | s -> failwith ("unknown scheduler: " ^ s);;
