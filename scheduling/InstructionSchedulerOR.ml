include InstructionSchedulerTypes

let string_of_array (a:int array) :string =
   let str = (Array.fold_left (fun acc e -> acc^"; "^(string_of_int e)) "" a) in
   String.sub str 2 (String.length str - 2)

let string_indent (i:int) :string = String.make (i*1) '_' 

let makespan (solution:int array) : int = solution.(Array.length solution - 1)
(*
Assume the problem to be valid (as specified in InstructionScheduler.mli),
Assume length(instruction_usages) = number of instruction

*)

let log _f = (* _f *) ()
let indent_log _level = (* Printf.printf "%s" (string_indent _level); *)log 

let debug_print_problem out_channel problem =
   Printf.fprintf out_channel "let generated_problem_%f = new_problem\n" (Sys.time ());
   Printf.fprintf out_channel "~resource_bounds:([| %s|])\n" (string_of_array problem.resource_bounds);
   Printf.fprintf out_channel "(Either.Left [|\n";
   Array.iter (fun l -> 
      Printf.fprintf out_channel "[| %s |];\n" (string_of_array l)
   ) problem.instruction_usages; 
   Printf.fprintf out_channel "|])\n";
   Printf.fprintf out_channel "~latency_constraints:[\n";
   List.iter (fun lc -> 
      Printf.fprintf out_channel "{instr_from=%d;instr_to=%d;latency=%d;};\n" lc.instr_from lc.instr_to lc.latency
   ) problem.latency_constraints;
   Printf.fprintf out_channel "]\n;;"

(************************************************************************************************************************************************************************************************)


module CriticalPathHeuristic : 
sig
   type t
   
   val create : problem -> t
   
   val max_latency : t -> int array
   val critical_path : t -> int array

   val compare : t -> int -> int -> int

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
   
   let compare (intern:t) (a:int) (b:int) : int =
      let critical_path = intern.critical_path in
      let max_latency = intern.max_latency in
      match (Stdlib.compare (critical_path.(a)) (critical_path.(b)),Stdlib.compare (max_latency.(a)) (max_latency.(b))) with
      | (0,0) -> -Stdlib.compare a b (*reverse order*)
      | (0,c) -> c
      | (c,_) -> c

   let create (problem:problem) : t = 
      let latency_constraint_by_instruction = compute_latency_constraint_by_instruction problem in
      let critical_path = compute_critical_paths latency_constraint_by_instruction in
      let max_latency = compute_max_latency latency_constraint_by_instruction in
      {problem;max_latency;critical_path}
   
   let schedule (intern:t) : solution =
      let module Scheduler = StepByStepInstructionScheduler in
      Scheduler.schedule (Scheduler.init intern.problem) (compare intern)
   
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
   module Scheduler = StepByStepInstructionScheduler

   exception BnB_Time_Out

   type t = {
      scheduler : Scheduler.t;
      level : int;(*DEBUG*)
   }

   let highest_remaining_critical_path (cp : int array) (partial_solution : int array) : int =
      let maxi = ref 0 in
      Array.iteri (fun i v -> 
         if i<Array.length cp && v==(-1) then
            maxi := max !maxi cp.(i)
      ) partial_solution;
      !maxi

   let max2 f_comp = 
      List.fold_left (fun (m1,m2) v -> 
      match (f_comp m1 v),(f_comp m2 v) with
      |(x,y) when x < 0 -> (v,m1) (*v > max*)
      |(x,y) when y < 0 -> (m1,v) (*max >= v > second max*)
      |_-> (m1,m2)
   ) (-1,-1)

   (**
      fix a limit of time (in second). return a cheker that raise a BnB_Time_Out exeption if the time between it's call and the initial call exeed the limit 
   *)
   let set_time_limit limit = 
      let start = Sys.time () in
      let check () =
         match start +. limit > (Sys.time ()) with
         |true -> ()
         |false -> raise BnB_Time_Out
      in
      check

   let cp_compare heuristic a b =
      match a,b with
      |(-1,-1) -> 0
      |(-1,_) -> -1
      |(_,-1) -> 1
      |(a,b) -> CPH.compare heuristic a b

   let std_compare _ = Stdlib.compare

   (* let reverse_compare f_compare heuristic a b = 
      match a,b with
      |(-1,-1) -> 0
      |(-1,_) -> -1
      |(_,-1) -> 1
      |(a,b) -> - f_compare heuristic a b *)

   let scheduler (initial_problem:problem) : solution option=
      let (partial_solution_memory:(int array,unit) Hashtbl.t) = Hashtbl.create 101 in (*??? work ???*)
      
      let initial_heuristic = CPH.create initial_problem in
      let initial_heuristic_solution = CPH.schedule initial_heuristic in

      let global_upper_bound = ref (makespan initial_heuristic_solution) in
      let global_compare = ref cp_compare in
      let global_time_checker = ref (fun () -> ()) in

      let rec branch {scheduler;level} : solution option =
         !global_time_checker ();

         let (updated_scheduler,res) = Scheduler.next_choice (scheduler) in

         let heuristic = CPH.create Scheduler.(scheduler.info.problem) in
         let partial_solution = Scheduler.(scheduler.info.partial_solution) in
         let lower_bound = (makespan partial_solution) + (highest_remaining_critical_path (CPH.critical_path heuristic) partial_solution) in
         
         indent_log level (fun () -> Printf.printf "working on : %s\n" (string_of_array partial_solution));
         
         (*cuts*)
         (match lower_bound >= !global_upper_bound with
         | true -> Hashtbl.add partial_solution_memory partial_solution ()
         | false -> ());
         match Hashtbl.find_opt partial_solution_memory partial_solution with
         | Some _ -> indent_log level (fun () -> Printf.printf "cutting branch\n");None
         | None -> 

         (*branch*)
         match max2 (!global_compare heuristic) res with
         |(-1,-1) -> Some partial_solution
         |(e1,e2) -> 
            indent_log level (fun () -> Printf.printf "trying %d before %d (left branch)\n" e1 e2);
            let left_scheduler = Scheduler.force_order (Scheduler.copy updated_scheduler) e1 e2 in
            let left_result = branch {scheduler=left_scheduler;level=(level+1)} in

            indent_log level (fun () -> Printf.printf "trying %d before %d (right branch)\n" e2 e1);
            let right_scheduler = Scheduler.force_order (Scheduler.copy updated_scheduler) ~strict:true e2 e1 in
            let right_result = branch {scheduler=right_scheduler;level=(level+1)} in

            let result = match (left_result,right_result) with
            |None,None -> indent_log level (fun () -> Printf.printf "cutting\n");None
            |Some v,None
            |None,Some v -> Some v
            |Some v1,Some v2 ->
               if (makespan v1) <= (makespan v2) then
                  Some v1
               else
                  Some v2
            in
            indent_log level (fun () -> Printf.printf "memoising partial solution\n");
            Hashtbl.add partial_solution_memory partial_solution ();
            result
      in

      let time_checker = set_time_limit 300. in
      global_time_checker := time_checker;
      global_compare := std_compare;

      (*try first with naive compare, restart with the new one after 5 second if need be*)
      let res = try branch {scheduler=(Scheduler.init initial_problem );level=0} with
         BnB_Time_Out -> 
            global_compare := cp_compare;
            global_time_checker := (fun () -> ());
            branch {scheduler=(Scheduler.init initial_problem );level=0} 
      in

      match res with
      | None -> Some initial_heuristic_solution
      | Some v -> Some v
end