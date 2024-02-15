include InstructionSchedulerTypes

let string_of_array (a:int array) :string =
   let str = (Array.fold_left (fun acc e -> acc^"; "^(string_of_int e)) "" a) in
   String.sub str 2 (String.length str - 2)

let string_indent (i:int) :string = String.make (i*1) '_' 
(* 
let makespan (solution:int array) : int = solution.(Array.length solution - 1)
 *)
let to_solution result =
   match result with
   | None -> None
   | Some(schedule,makespan) ->
      let res = (Array.append (Array.copy schedule) [|makespan|]) in
      Some res

(*
Assume the problem to be valid (as specified in InstructionScheduler.mli),
Assume length(instruction_usages) = number of instruction

*)

let log _f = (* _f *) ()(* ;Out_channel.flush stdout *)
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
      Option.get (to_solution (Some(Scheduler.schedule (Scheduler.init intern.problem) (compare intern))))
   
   (**
   Compute a possible schedule for p using a critical path first heuristic
   *)
   let scheduler (problem:problem) : solution option =
      Some (schedule (create problem))
end

(**
different strategy to choose the variables to branch on.
A strategy is complet if it STOP only when the list of possible choice is empty. 
*)
module BranchingStrategy : sig
   type t = 
      | STOP
      | BRANCH of int * int
   type strategy = CriticalPathHeuristic.t -> int list -> t

   val dummy : strategy
   val rdm : strategy
   val std : strategy
   val rev_std : strategy
   val rev2_std : strategy
   val cp : strategy
   val rev_cp : strategy
   val rev2_cp : strategy
end = struct
   type t = 
      | STOP
      | BRANCH of int * int
   type strategy = CriticalPathHeuristic.t -> int list -> t

   let max2 f_comp l = 
      match l with
      |e1::e2::tail->
         let m1,m2 = if f_comp e1 e2 < 0 then e2,e1 else e1,e2 in
         List.fold_left (fun (m1,m2) v -> 
         match (f_comp m1 v),(f_comp m2 v) with
         |(x,y) when x < 0 -> (v,m1) (*v > max*)
         |(x,y) when y < 0 -> (m1,v) (*max >= v > second max*)
         |_-> (m1,m2)
         ) (m1,m2) tail
      |_-> failwith "max2 : less than 2 element"

   let rdm _ l =
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | _ -> 
         let i1 = Random.int (List.length l) in
         let i2_tmp = Random.int (List.length l - 1) in
         let i2 = if i1<=i2_tmp then i2_tmp + 1 else i2_tmp in
         BRANCH(List.nth l i1,List.nth l i2)

   let dummy _ l = STOP

   let std _ l =
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | e1::e2::_ -> BRANCH(e1,e2)
   
   let rec rev_std h l =
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | e1::e2::[] -> BRANCH(e2,e1)
      | e1::e2::tail -> rev_std h (e2::tail)

   let rev2_std _ l =
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | e1::e2::_ -> BRANCH(e2,e1)
   
   let cp heuristic l = 
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | _ -> 
         let e1,e2 = max2 (CriticalPathHeuristic.compare heuristic) l in
         BRANCH (e1,e2)

   let rev_cp heuristic l = 
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | _ -> 
         let e1,e2 = max2 (fun a b -> CriticalPathHeuristic.compare heuristic b a) l in
         BRANCH (e1,e2)

   let rev2_cp heuristic l = 
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | _ -> 
         let e1,e2 = max2 (CriticalPathHeuristic.compare heuristic) l in
         BRANCH (e2,e1)
      
end

(** Work in progress *)
module BranchAndBound :
sig
   type t
   val create : problem -> t
   val schedule : ?strategy:BranchingStrategy.strategy -> ?init:solution -> t -> solution option
   val scheduler : problem -> solution option
end =
struct

   module CPH = CriticalPathHeuristic
   module Scheduler = StepByStepInstructionScheduler

   type bnb_interuption = |TimeOut |TooDeep
   exception BnB_Interupt of bnb_interuption

   type t = {
      scheduler : Scheduler.t;
      level : int;(*DEBUG*)
      strategy : BranchingStrategy.strategy;
      interupt_checker : int -> unit;
      partial_solution_memory : (int array,unit) Hashtbl.t;
      upper_bound : int ref;
   }

   let highest_remaining_critical_path (cp : int array) (partial_solution : int array) : int =
      let maxi = ref 0 in
      Array.iteri (fun i v -> 
         if v==(-1) then
            maxi := max !maxi cp.(i)
      ) partial_solution;
      !maxi
   
   let _dominate (sa,ma) (sb,mb) : bool =
      Array.for_all2 (fun x y -> x>=y) sa sb 
      && ma <= mb
   
    (**
      fix a limit of time (in second). return a cheker that raise a BnB_Time_Out exeption if the time between it's call and the initial call exeed the limit 
   *)
   let set_time_limit limit : (unit -> unit) = 
      let start = Sys.time () in
      let check () =
         match start +. limit > (Sys.time ()) with
         |true -> ()
         |false -> raise (BnB_Interupt TimeOut)
      in
      check
   
   (* branch and bound algorithm*)
   let rec branch {scheduler = old_scheduler;strategy;interupt_checker;upper_bound;partial_solution_memory;level} : (int array * int) option =
      interupt_checker level;

      (*find the next possible branching point*)
      let (updated_scheduler,res) = Scheduler.next_choice (old_scheduler) in

      let heuristic = CPH.create Scheduler.(updated_scheduler.info.problem) in
      let partial_solution = Scheduler.(updated_scheduler.info.partial_solution) in
      let partial_makespan = Scheduler.(updated_scheduler.info.current_time) + 1 in
      let lower_bound = partial_makespan + (highest_remaining_critical_path (CPH.critical_path heuristic) partial_solution) in
      
      indent_log level (fun () -> Printf.printf "working on : %s (%d)\n" (string_of_array partial_solution) partial_makespan);
      
      (*cuts*)
      (match lower_bound >= !upper_bound with
      | true -> Hashtbl.add partial_solution_memory partial_solution ()
      | false -> ());
      match Hashtbl.find_opt partial_solution_memory partial_solution with
      | Some _ -> indent_log level (fun () -> Printf.printf "cutting branch\n");None
      | None -> 

      (*branch*)
      match strategy heuristic res with
      |BranchingStrategy.STOP -> Some (partial_solution,partial_makespan)
      |BranchingStrategy.BRANCH(e1,e2) -> 
         (* left branch *)
         indent_log level (fun () -> Printf.printf "trying %d before %d (left branch)\n" e1 e2);
         let left_scheduler = Scheduler.force_order (Scheduler.copy updated_scheduler) e1 e2 in
         let left_result = branch {
            scheduler=left_scheduler;
            level=(level+1);
            strategy;interupt_checker;upper_bound;partial_solution_memory;
         } in

         (* right branch *)
         indent_log level (fun () -> Printf.printf "trying %d before %d (right branch)\n" e2 e1);
         let right_scheduler = Scheduler.force_order (Scheduler.copy updated_scheduler) ~strict:true e2 e1 in
         let right_result = branch {
            scheduler=right_scheduler;
            level=(level+1);
            strategy;interupt_checker;upper_bound;partial_solution_memory;
         } in

         (* choose the best branch *)
         let result = match (left_result,right_result) with
         |None,None -> indent_log level (fun () -> Printf.printf "cutting\n");None
         |Some v,None
         |None,Some v -> Some v
         |Some (s1,makespan1),Some (s2,makespan2) ->
            if makespan1 <= makespan2 then
               Some (s1,makespan1)
            else
               Some (s2,makespan2)
         in
         indent_log level (fun () -> Printf.printf "memoising partial solution\n");
         Hashtbl.add partial_solution_memory partial_solution ();
         result

   (*chain multiple branch and bound execution until one finish*)
   let rec chain_execution (intern:t) (l:(BranchingStrategy.strategy*float) list) : (int array * int) option = 
      match l with
      |[] -> failwith "instruction scheduler (branch and bound) : timeout"
      |(strategy,-1.)::_ -> 
         branch {intern with
            scheduler=(Scheduler.copy intern.scheduler );
            strategy;
            interupt_checker=(fun _ -> ());
            level=0
         }
      |(strategy,duration)::next -> 
         let time_checker = set_time_limit duration in
         try branch {intern with
            scheduler=(Scheduler.copy intern.scheduler );
            strategy;
            interupt_checker = (fun _ -> time_checker ());
            level=0
         } with
         BnB_Interupt _ -> chain_execution intern next

   let create problem =
      let partial_solution_memory = Hashtbl.create 101 in

      {
         scheduler = Scheduler.init problem;
         level = 0;(*DEBUG*)
         strategy = BranchingStrategy.std;
         interupt_checker = (fun _ -> ());
         partial_solution_memory = partial_solution_memory;
         upper_bound = ref Int.max_int;
      }

   let schedule ?(strategy) ?(init) intern : solution option =
      let intern = match init with
      |None -> intern
      |Some s -> {intern with upper_bound = ref (s.(Array.length s - 1))}
      in
      match strategy with
      |None -> to_solution (branch intern)
      |Some strategy -> to_solution (branch {intern with strategy=strategy})

   let rec _layering_scheduler max_level strategy strategy_sec duration instance = 
      Printf.fprintf stderr "layering : layer %d\n" max_level;
      flush stderr;
      let time_checker = set_time_limit duration in
      try branch {instance with
         scheduler=(Scheduler.copy instance.scheduler );
         strategy;
         interupt_checker = (fun l -> 
            if l>max_level then
               raise (BnB_Interupt TooDeep)
            else
               time_checker ()
         );
         level=0
      } with
      |BnB_Interupt TooDeep -> _layering_scheduler (max_level+1) strategy_sec strategy duration instance
      |BnB_Interupt TimeOut -> _layering_scheduler max_level strategy_sec strategy duration instance

   let scheduler (initial_problem:problem) : solution option=
      (* compute the critical path heuristic solution *)
      let initial_heuristic = CPH.create initial_problem in
      let initial_heuristic_solution = CPH.schedule initial_heuristic in
      let instance = {(create initial_problem) with upper_bound = ref (initial_heuristic_solution.(Array.length initial_heuristic_solution - 1))} in
      match chain_execution instance [
         (BranchingStrategy.rev2_cp,-1.);
      ] (* (_layering_scheduler 1 BranchingStrategy.rev2_cp BranchingStrategy.rev2_cp (30.) instance) *) with
      | None -> CPH.scheduler initial_problem
      | Some v -> to_solution (Some v)
end