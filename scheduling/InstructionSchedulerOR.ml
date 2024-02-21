include InstructionSchedulerTypes

let verbose = ref false
let branch_counter = ref 0

let string_of_array ?(sep="; ") (a:int array) :string =
   let str = (Array.fold_left (fun acc e -> acc^sep^(string_of_int e)) "" a) in
   String.sub str 2 (String.length str - 2)

let string_indent (i:int) :string = String.make (i*1) '_' 
(* 
let makespan (solution:int array) : int = solution.(Array.length solution - 1)
 *)
let to_solution (result:schedule_COMPLET) =
   let res = (Array.append (Array.copy result.s) [|result.m|]) in
   res

(*
Assume the problem to be valid (as specified in InstructionScheduler.mli),
Assume length(instruction_usages) = number of instruction

*)

let log _f = if !verbose then _f () else ()
let indent_log _level = (if !verbose then Printf.printf "%s" (string_indent _level));log 

let save_problem file_prefix problem =
   let file_metadata = "TMP_Scheduler_perf_metadata.txt" in
   let _ = Sys.command ("touch "^file_metadata) in
   let in_c = In_channel.open_text file_metadata  in
   let nb = match In_channel.input_line in_c with
      |None -> 0
      |Some b -> int_of_string b
   in
   In_channel.close in_c;
   let out_c = Out_channel.open_text file_metadata in
   Out_channel.output_string out_c (string_of_int (nb+1));
   Out_channel.close out_c;

   let file = Out_channel.open_gen [Open_wronly;Open_creat;Open_text] 0o666 (file_prefix^(string_of_int nb)^".json") in

   Printf.fprintf file "{";
      Printf.fprintf file "\"resource_bounds\": [  %s ]," (string_of_array ~sep:", " problem.resource_bounds);
      Printf.fprintf file "\"instruction_usages\" : [";
         Array.iteri (fun i l -> 
            Printf.fprintf file "[ %s ]" (string_of_array ~sep:", " l);
            if (i != Array.length problem.instruction_usages - 1) then
               Printf.fprintf file ","
         ) problem.instruction_usages; 
      Printf.fprintf file "],";
      Printf.fprintf file "\"latency_constraints\":[";
      (match problem.latency_constraints with
      | e::next -> 
         List.iter (fun lc -> 
            Printf.fprintf file "{\"instr_from\":%d,\"instr_to\":%d,\"latency\":%d}," lc.instr_from lc.instr_to lc.latency
         ) next;
         Printf.fprintf file "{\"instr_from\":%d,\"instr_to\":%d,\"latency\":%d}]" e.instr_from e.instr_to e.latency
      | [] -> Printf.fprintf file "]");
   Printf.fprintf file "}";
   Out_channel.close file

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
   (fun i -> List.fold_left (fun old_latency {latency;_} -> max old_latency latency) (0) latency_constraint_array.(i))

   (*****************************************************************************************************************************************)

   let max_latency {problem;_} =  compute_max_latency (compute_latency_constraint_by_instruction problem)
   let critical_path {problem;_} = compute_critical_paths (compute_latency_constraint_by_instruction problem)
   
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
      to_solution (Scheduler.schedule (Scheduler.init intern.problem) (compare intern))
   
   (**
   Compute a possible schedule for p using a critical path first heuristic
   *)
   let scheduler (problem:problem) : solution option =
      Some (schedule (create problem))
end

(************************************************************************************************************************************************************************************************)

(**
different strategy to choose the variables to branch on.
A strategy is complete if it STOP only when the list of possible choice is empty. 
*)
module BranchingStrategy : sig
   type t = 
      | STOP
      | BRANCH of int * int
   type strategy = CriticalPathHeuristic.t -> int list -> t

   (*return a strategy given its name. Fail if unkown*)
   val from_name : string -> strategy

   (*always stop. Trivialy incomplet*)
   val dummy : strategy

   (*branch on a random pair of instruction with no added bias*)
   val rdm : strategy
   (*return the first two instructions*)
   val std : strategy
   (*return the last two instructions (last first)*)
   val rev_std : strategy
   (*return the first two instructions (second first)*)
   val rev2_std : strategy
   (*return the two instructions with the highest critical path (highest first)*)
   val cp : strategy
   (*return the two instructions with the lowest critical path (lowest first)*)
   val rev_cp : strategy
   (*return the two instructions with the highest critical path (second highest first)*)
   val rev2_cp : strategy
   (*return the instruction with the highest and the lowest critical path (highest first)*)
   val excp : strategy
   (*return the instruction with the highest and the lowest critical path (lowest first)*)
   val rev_excp : strategy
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
         |(x,_) when x < 0 -> (v,m1) (*v > max*)
         |(_,y) when y < 0 -> (m1,v) (*max >= v > second max*)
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

   let dummy _ _ = STOP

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
      | _::e2::tail -> rev_std h (e2::tail)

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

   let excp heuristic l = 
      match l with
      | [] -> STOP
      | _::[] -> failwith "nope"
      | e::_ ->
         let e_max = List.fold_left (fun acc v -> if CriticalPathHeuristic.compare heuristic acc v > 0 then acc else v) e l in
         let e_min = List.fold_left (fun acc v -> if CriticalPathHeuristic.compare heuristic acc v <= 0 then acc else v) e l in (*Carfull to never have e_max = e_min !*)
         BRANCH (e_min,e_max)

   let rev_excp heuristic l = 
      match excp heuristic l with
      | BRANCH (e1,e2) -> BRANCH (e2,e1)
      | STOP -> STOP

   let from_name name : strategy =
      match name with
      | "std" -> std
      | "rev_std" -> rev_std
      | "rev2_std" -> rev2_std
      | "cp" -> cp
      | "rev_cp" -> rev_cp
      | "rev2_cp" -> rev2_cp
      | "excp" -> excp
      | "rev_excp" -> rev_excp
      | "rdm" -> rdm
      | _ -> failwith ("name "^name^" unkown")
end

(************************************************************************************************************************************************************************************************)

module BranchAndBound :
sig
   type t
   val create : problem -> t
   val schedule : ?strategy:BranchingStrategy.strategy -> ?init:solution -> ?timeout:float -> t -> solution option
   val scheduler : problem -> solution option

   type bnb_interuption = |TimeOut |TooDeep
   exception BnB_Interupt of bnb_interuption
end =
struct

   module CPH = CriticalPathHeuristic
   module Scheduler = StepByStepInstructionScheduler

   (* volontary interuption *)
   type bnb_interuption = |TimeOut |TooDeep
   exception BnB_Interupt of bnb_interuption

   type t = {
      scheduler : Scheduler.t;
      level : int;(*DEBUG*)
      strategy : BranchingStrategy.strategy;
      interupt_checker : int -> unit;
      partial_solution_memory : (schedule_STATE * int,unit) Hashtbl.t;
      upper_bound : int ref;
   }

   (**highest critical path (given in [cp]) for the unschedule instructions in [partial_solution]*)
   let highest_remaining_critical_path (cp : int array) (partial_solution : int array) : int =
      let maxi = ref 0 in
      Array.iteri (fun i v -> 
         if v=(-1) then
            maxi := max !maxi cp.(i)
      ) partial_solution;
      !maxi
   
    (**
      fix a limit of time (in second). 
      return a cheker that raise a [BnB_Interupt TimeOut] if the time between it's call and the initial call exeed the limit 
   *)
   let set_time_limit limit : (unit -> unit) = 
      let start = Sys.time () in
      let check () =
         match start +. limit > (Sys.time ()) with
         |true -> ()
         |false -> raise (BnB_Interupt TimeOut)
      in
      check
   
   (** branch and bound algorithm*)
   let rec branch intern : schedule_COMPLET option = 
      let {scheduler = old_scheduler;strategy;interupt_checker;upper_bound;partial_solution_memory;level} = intern in
      interupt_checker level;
      branch_counter := !branch_counter + 1;

      (*find the next possible branching point*)
      let (updated_scheduler,res) = Scheduler.next_choice (old_scheduler) in
      let heuristic = CPH.create Scheduler.(updated_scheduler.info.problem) in
      let partial_solution = Scheduler.(updated_scheduler.info.partial_solution.s) in
      let current_time = Scheduler.(updated_scheduler.info.current_time) in
      let lower_bound = current_time + 1 + (highest_remaining_critical_path (CPH.critical_path heuristic) partial_solution) in
      indent_log level (fun () -> Printf.printf "working on : %s (%d)\n" (string_of_array partial_solution) (current_time));
      
      (*cuts*) 
      match Hashtbl.find_opt partial_solution_memory (Scheduler.get_remaining updated_scheduler, current_time) with
      | Some _ -> indent_log level (fun () -> Printf.printf "cutting branch\n");None
      | None -> 
      match lower_bound >= !upper_bound with
      | true -> 
         indent_log intern.level (fun () -> Printf.printf "cutting branch\n");
         Hashtbl.add intern.partial_solution_memory (Scheduler.get_remaining updated_scheduler, current_time) ();
         None

      | false ->

      (*branch*)
      match strategy heuristic (res) with
      |BranchingStrategy.STOP -> Some {s=partial_solution;m=current_time + 1}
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
         let right_scheduler = Scheduler.force_order (Scheduler.copy updated_scheduler)  e2 e1 in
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
         |Some {s=s1;m=makespan1},Some {s=s2;m=makespan2} ->
            if makespan1 <= makespan2 then
               Some {s=s1;m=makespan1}
            else
               Some {s=s2;m=makespan2}
         in

         indent_log level (fun () -> Printf.printf "finish branch\n");
         Hashtbl.add intern.partial_solution_memory (Scheduler.get_remaining updated_scheduler, current_time) ();
         result

   (** chain multiple branch and bound execution until one finish*)
   (* let rec chain_execution (intern:t) (l:(BranchingStrategy.strategy*float) list) : (int array * int) option = 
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
         BnB_Interupt _ -> chain_execution intern next *)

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

   let rec _layering_scheduler max_level strategy strategy_sec duration instance = 
      Printf.fprintf stderr "layering : layer %d timeout %f\n" max_level duration;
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
      |BnB_Interupt TooDeep -> _layering_scheduler (max_level+1) strategy_sec strategy (max 1. (duration-.0.5)) instance
      |BnB_Interupt TimeOut -> _layering_scheduler (max_level-1) strategy strategy_sec (duration+.0.5) instance

   let schedule ?(strategy) ?(init) ?(timeout) intern : solution option =
      branch_counter := 0;
      let intern = match init with
      |None -> intern
      |Some s -> {intern with upper_bound = ref (s.(Array.length s - 1))}
      in
      let intern = match timeout with
      |None -> intern
      |Some t when t=(-1.) -> intern
      |Some t -> 
         let time_checker = set_time_limit t in
         {intern with interupt_checker = (fun _ -> time_checker ())}
      in
      let intern = match strategy with
      |None -> intern
      |Some s -> {intern with strategy=s}
      in
      (* to_solution (_layering_scheduler 1 intern.strategy intern.strategy 1. intern) *)
      Option.bind (branch intern) (fun x -> Some (to_solution x))

   let scheduler (initial_problem:problem) : solution option=
      (* compute the critical path heuristic solution *)
      let initial_heuristic = CPH.create initial_problem in
      let initial_heuristic_solution = CPH.schedule initial_heuristic in
      let instance = {(create initial_problem) with 
         upper_bound = ref (initial_heuristic_solution.(Array.length initial_heuristic_solution - 1));
         strategy = BranchingStrategy.rev2_cp
      } in
      
      match branch instance 
      (* chain_execution instance [
         (BranchingStrategy.rev2_cp,-1.);
      ] *) (* (_layering_scheduler 1 BranchingStrategy.rev2_cp BranchingStrategy.excp (1.) instance) *) with
      | None -> CPH.scheduler initial_problem
      | Some v -> Some (to_solution v)
end