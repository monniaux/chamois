include InstructionSchedulerTypes

let string_of_array (a:int array) :string =
   Array.fold_left (fun acc e -> acc^" "^(string_of_int e)) "" a

let string_indent (i:int) :string = String.make (i*1) '_' 

let makespan (solution:int array) : int = solution.(Array.length solution - 1)
(*
Assume the problem to be valid (as specified in InstructionScheduler.mli),
Assume length(instruction_usages) = number of instruction

*)



(************************************************************************************************************************************************************************************************)


module CriticalPathHeuristic : 
sig
   type t
   
   val create : problem -> t
   
   val max_latency : t -> int array
   val critical_path : t -> int array

   val hook : t -> ((module Set.S with type elt=int) -> 'a) -> 'a

   val schedule : t -> solution
   val scheduler : problem -> solution option
end = 
struct
   type t = {
      problem:problem;
      max_latency:int array;
      critical_path:int array}

   (**
   return the array containing for each instruction i the list of latency constaint starting from i
   *)
   let compute_latency_constraint_by_instruction (problem:problem) : latency_constraint list array =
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

   let max_latency {problem} =  compute_max_latency (compute_latency_constraint_by_instruction problem)
   let critical_path {problem} = compute_critical_paths (compute_latency_constraint_by_instruction problem)
   
   (**
   Hook to use the set of int in critical path order
   *)
   let hook (intern:t) (f:((module Set.S with type elt=int) -> 'a)) : 'a =
      let critical_path = intern.critical_path in
      let max_latency = intern.max_latency in

      (*Set sorted in maximum critical path order and maximum latency when the first is a tie*)
      let module ISet = Set.Make(
         struct
         type t = int
         let compare (a) (b) =
            match (Stdlib.compare (critical_path.(a)) (critical_path.(b)),Stdlib.compare (max_latency.(a)) (max_latency.(b))) with
               | (0,0) -> -Stdlib.compare a b (*reverse order*)
               | (0,c) -> c
               | (c,_) -> c
         end) in
      f (module ISet)

   let create (problem:problem) : t = 
      let latency_constraint_by_instruction = compute_latency_constraint_by_instruction problem in
      let critical_path = compute_critical_paths latency_constraint_by_instruction in
      let max_latency = compute_max_latency latency_constraint_by_instruction in
      {problem;max_latency;critical_path}
   
   let schedule (intern:t) : solution =
      let scheduler_aux (module ISet:Set.S with type elt=int) =
         let module Scheduler = StepByStepInstructionScheduler.Make(ISet) in
         Scheduler.schedule (Scheduler.init intern.problem)
      in
      hook intern scheduler_aux
   
   (**
   Compute a possible schedule for p using a critical path first heuristic
   *)
   let scheduler (problem:problem) : solution option =
      Some (schedule (create problem))
end

(** Work in progress *)
module BranchAndBound :
sig
   type t
   val scheduler : problem -> solution option
end =
struct

   module CPH = CriticalPathHeuristic
   module SbS = StepByStepInstructionScheduler

   type t = unit

   (**
   precondition : no constraint on the order of [a] and [b] 
   return the new problem with the added constaint [a] schedule before [b].    
   *)
   let set_precedence (problem:problem) (a:int) (b:int) : problem =
      {problem with latency_constraints={instr_from=a;instr_to=b;latency=0}::problem.latency_constraints}

   (**
   precondition : no constraint on the order of [a] and [b] 
   return the new problem with the added constaint [b] schedule strictly before [a].    
   *)
   let set_antecedance_strict (problem:problem) (a:int) (b:int) : problem =
      {problem with latency_constraints={instr_from=b;instr_to=a;latency=1}::problem.latency_constraints}

   (**
   result of internal computation     
   *)
   type node_choice = {
      (*the two instruction to branch on in the order of the heuristics*)
      instructions : (int*int); 
      (*informations about the partial executions*)
      info : SbS.info;
      (*callback to resume this execution forcing an order on i and j 
      resume : int -> int-> node_result*)
      }
   type node_result =
   |FINISH of int array
   |CHOICE of node_choice

   let scheduler (initial_problem:problem) : solution option=

      (* let open SbS in  *)

      let (partial_solution_memory:(int array,int array) Hashtbl.t) = Hashtbl.create 101 in (*??? work ???*)

      let initial_heuristic_solution = Option.get (CPH.scheduler initial_problem) in
      let global_upper_bound = ref (makespan initial_heuristic_solution) in
      
      (*
         compute the result up to the next choice.
         Called via CPH hook to use the define order
      *)
      let node_computation problem (module ISet:Set.S with type elt=int) : node_result =
         
         (*create a new scheduler based on the given ISet*)
         let module Scheduler = SbS.Make(ISet) in
         
         let (scheduler,possible) = Scheduler.next_choice (Scheduler.init problem) in
         let info = scheduler.Scheduler.info in

         match possible with
         | [] -> FINISH (info.SbS.partial_solution)
         | _::[] -> failwith "error in next choice : no choice"
         | max_cp::max_cp2::_ -> 
            match Hashtbl.find_opt partial_solution_memory info.SbS.partial_solution with
            | Some v -> FINISH v
            | None -> CHOICE {
               instructions=(max_cp,max_cp2);
               info}

      in

      (*
         branch and bound
      *)
      let rec branch problem node_choice level : solution option =
         (* Printf.printf "%s checking %s\n" (string_indent level) (string_of_array node_choice.info.partial_solution); *)
         let (instruction1,instruction2) = node_choice.instructions in
         let partial_solution = node_choice.info.SbS.partial_solution in
         
         (* path taken by the heuristic, can skip some computations *)
         let l_problem = set_precedence problem instruction1 instruction2 in
         let left = lazy_branch l_problem (level+1) in

         (* new path, must recompute *)
         let r_problem = set_antecedance_strict problem instruction1 instruction2 in 
         let right = working_branch r_problem (level+1) in

         (* find the best solution*)
         let s = match (left,right) with
         |(None,_) -> failwith "left branch should not be None"
         |(Some s,None) -> s
         |(Some s1,Some s2) -> 
            if (makespan s1) <= (makespan s2) then s1 else s2 in
         
         (* memorise if needed*)
         Hashtbl.add partial_solution_memory partial_solution s;
         if ((makespan s) < !global_upper_bound) then
            None
         else
            Some s

      (*
         resume the previous execution 
      *)
      and lazy_branch problem level : solution option =
         (* Printf.printf "%s lazy branch\n" (string_indent level); *)
         let node_heuristic = CPH.create problem in
         match CPH.hook node_heuristic (node_computation problem) with
         | FINISH s -> Some s
         | CHOICE node_choice -> 
            branch problem node_choice level

      
      and working_branch problem level: solution option =
         (* Printf.printf "%s working branch\n" (string_indent level); *)
         (*Update upper bound if needed TODO redo weird*)
         let node_heuristic = CPH.create problem in
         let heuristic_solution = CPH.schedule node_heuristic in
         let branch_upper_bound = makespan heuristic_solution in
         if branch_upper_bound < !global_upper_bound then (
            global_upper_bound := branch_upper_bound;
         );
         
         (*Compute the partial result of the problem (up to the next choice or the end)*)
         match CPH.hook node_heuristic (node_computation problem) with 
         (* leaf *)
         | FINISH s-> Some s
         
         (* node *)
         | CHOICE node_choice ->
            let {instructions=(instruction1,instruction2);info} = node_choice in 
            let lower_bound = 1 + (info.SbS.current_time) + (CPH.critical_path node_heuristic).(instruction1) in
            (*Cut the branch if possible*)
            match lower_bound >= !global_upper_bound with
            | true -> None
            | false -> 
               branch problem node_choice level

      in
      match (working_branch initial_problem 0) with
      |Some s -> Some s
      |None -> Some (initial_heuristic_solution)
end