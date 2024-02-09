include InstructionSchedulerTypes

(*
Assume the problem to be valid (as specified in InstructionScheduler.mli),
Assume length(instruction_usages) = number of instruction

*)

(**
   Represent the generic execution of the greedy ordered-based algorithm. Take in argument a set of int implementing the desired ordering       
*)
module GenericHeuristicScheduler(ISet:Set.S with type elt=int) : 
sig
   type t
   val init : problem -> t
   val next_choice : t -> t*ISet.t
   val is_finish : t -> bool
   val get_partial_solution : t -> solution
   val schedule : t -> solution
end =
struct
   type t = {
      problem:problem;
      partial_solution:solution; (*WARING : Make this module not backtrackable*)
      current_time:int;
      unsheduled_instructions:ISet.t;
      available_resources : int array; (*WARING : Make this module not backtrackable*)
   }

   (**initialise the execution*)
   let init (p:problem) : t =
      let nb_instruction = Array.length p.instruction_usages in
      {
         problem=p;
         partial_solution=Array.make (nb_instruction + 1) (-1);
         current_time=0;
         unsheduled_instructions=(ISet.of_list (List.init nb_instruction (fun i->i)));
         available_resources=Array.copy p.resource_bounds;
      }
   
   (**Verify that the usage of ressource [instruction_usage] don't exceed [resource]*)
   let check_instruction_ressource (instruction_usage: int array) (resource: int array) : bool =
      Array.for_all2 (fun a b -> a>=b) resource instruction_usage
   
   (**List possible value at current time*)
   let get_possible ({problem;partial_solution;current_time;unsheduled_instructions;available_resources}:t) : ISet.t =
      (*Compute the set of possible value*)
      let possible_for_latency = List.fold_left (fun acc {instr_from;instr_to;latency} -> 
         match partial_solution.(instr_from) with
         | -1 -> ISet.remove instr_to acc 
         | v when v+latency > current_time -> ISet.remove instr_to acc 
         | v -> acc
         ) unsheduled_instructions problem.latency_constraints in
      let possible = ISet.filter (fun i -> check_instruction_ressource problem.instruction_usages.(i) available_resources) possible_for_latency in
      possible
   
   (**advance time (and reset available resources) *)
   let advance_time (exe:t):t = 
      Array.iteri (fun i v -> exe.available_resources.(i) <- v) exe.problem.resource_bounds;
      { exe with current_time=exe.current_time + 1 }
   
   (**add instruction i to the schedule*)
   let shedule_instruction (exe:t) (i:int) : t =
      Array.iteri (fun j v -> exe.available_resources.(j) <- exe.available_resources.(j) - v) exe.problem.instruction_usages.(i);
      exe.partial_solution.(i) <- exe.current_time;
      {exe with unsheduled_instructions = ISet.remove i exe.unsheduled_instructions}

   (**advance one step*)
   let step (exe:t):t =
      let possible = get_possible exe in
      match ISet.cardinal possible with
      | 0 -> advance_time exe
      | _ -> shedule_instruction exe (ISet.max_elt possible)

   (**advance to the next choise (minimum of 0 step)*)
   let rec next_choice (exe:t) : (t*ISet.t) =
      let possible = get_possible exe in
      match ISet.cardinal possible with
      | 0 -> next_choice (advance_time exe)
      | 1 -> next_choice (shedule_instruction exe (ISet.max_elt possible))
      | _ -> (exe,possible)
   
   (**return true iff all instruction are scheduled*)
   let is_finish (exe:t) : bool = ISet.cardinal exe.unsheduled_instructions == 0
   
   (**return the current schedule*)
   let get_partial_solution (exe:t) : solution =
      exe.partial_solution.(Array.length exe.partial_solution - 1) <- exe.current_time + 1;
      exe.partial_solution

   (**compute and return the schedule*)
   let schedule (start_exe:t) : solution = 
      let _ = ISet.empty in
      let rexe = ref start_exe in
      while not (is_finish !rexe)
      do
         rexe := step !rexe;
      done;
      get_partial_solution !rexe
end

(************************************************************************************************************************************************************************************************)

(************************************************************************************************************************************************************************************************)

(************************************************************************************************************************************************************************************************)

module CriticalPathHeuristic : 
sig
   type t = problem
   
   val max_latency : t -> int array
   val critical_path : t -> int array

   val critical_paths_scheduler : t -> solution option
end = 
struct

   type t = problem

   (**
   return the array containing for each instruction i the list of latency constaint starting from i
   *)
   let compute_latency_constraint_by_instruction (problem:t) : latency_constraint list array =
      let latency_constraint_array = Array.make (Array.length problem.instruction_usages) [] in
      List.iter (fun (c:latency_constraint) -> 
         Array.set latency_constraint_array c.instr_from (
            c::(Array.get latency_constraint_array c.instr_from)
         )
      ) problem.latency_constraints;
      latency_constraint_array

   (**
   return the array containing for each instruction i the value of its critical path
   *)
   let compute_critical_paths (latency_constraint_array:latency_constraint list array) : int array = 
      (* Can be refactor if we have the garanty that the order of the instruction validate the partial order given by latency_constraint*)
      let crit_path_value = Array.make (Array.length latency_constraint_array) (-1) in
      let rec compute_crit_path_value (i:int) : int =
         match crit_path_value.(i) with
         | -1 -> 
            let constraints = Array.get latency_constraint_array i in 
            let new_value = List.fold_left (fun  acc c -> max acc (c.latency + compute_crit_path_value c.instr_to)) 0 constraints in
            Array.set crit_path_value i new_value;
            new_value
         | v -> v
      in
      Array.iteri (fun i _ -> ignore (compute_crit_path_value i)) crit_path_value;
      crit_path_value

   (**
   return the array containing for each instruction i the value of its maximum latency
   *)
   let compute_max_latency (latency_constraint_array:latency_constraint list array) : int array =
   Array.init (Array.length latency_constraint_array) 
   (fun i -> List.fold_left (fun old_latency {latency} -> max old_latency latency) (0) latency_constraint_array.(i))

   (*****************************************************************************************************************************************)

   let max_latency problem =  compute_max_latency (compute_latency_constraint_by_instruction problem)
   let critical_path problem = compute_critical_paths (compute_latency_constraint_by_instruction problem)

   (**
   Compute a possible schedule for p using a critical path first heuristic
   *)
   let critical_paths_scheduler (problem:t) : solution option =
      let latency_constraint_by_instruction = compute_latency_constraint_by_instruction problem in
      let crit_path_value = compute_critical_paths latency_constraint_by_instruction in
      let max_latency = compute_max_latency latency_constraint_by_instruction in

      (*Set sorted in maximum critical path order and maximum latency when the first is a tie*)
      let module ISet = Set.Make(
         struct
         type t = int
         let compare (a) (b) =
            match (Stdlib.compare (crit_path_value.(a)) (crit_path_value.(b)),Stdlib.compare (max_latency.(a)) (max_latency.(b))) with
               | (0,0) -> -Stdlib.compare a b (*reverse order*)
               | (0,c) -> -Stdlib.compare a b (*TODO TEST (old c)*)
               | (c,_) -> c
         end) in

      let module Scheduler = GenericHeuristicScheduler(ISet) in
      Some (Scheduler.schedule (Scheduler.init problem))
end

(**Work in progress*)
module BranchAndBound :
sig
   type t
   val bab_scheduler : t -> solution option
end =
struct
  type t = problem

   (**
   precondition : no constraint on the order of [a] and [b] 
   return the new problem with the added constaint [a] schedule before [b].    
   *)
   (* let set_precedence (problem:t) (a:int) (b:int) : t =
      {problem with latency_constraints={instr_from=a;instr_to=b;latency=0}::problem.latency_constraints} *)

   let bab_scheduler problem =
      failwith "branch and bound not implemented"
end