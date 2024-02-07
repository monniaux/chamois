include InstructionSchedulerTypes

(*
   From old
*)
let get_nr_instructions problem = Array.length problem.instruction_usages;;(*FALSE ???*)

(*
   New
*)

let compute_latency_constraint_array (p:problem) : latency_constraint list array =
   let latency_constraint_array = Array.make (get_nr_instructions p) [] in
   List.iter (fun (c:latency_constraint) -> 
      Array.set latency_constraint_array c.instr_from (
         c::(Array.get latency_constraint_array c.instr_from)
      )
   ) p.latency_constraints;
   latency_constraint_array

(* Compute the values of all critical paths*)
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

let compute_max_latency (latency_constraint_array:latency_constraint list array) : int array =
  Array.init (Array.length latency_constraint_array) 
  (fun i -> List.fold_left (fun old_latency {latency} -> max old_latency latency) (0) latency_constraint_array.(i))

let compute__order (crit_path_value : int array) : int array =
   let crit_path_order = Array.init (Array.length crit_path_value) (fun i -> i) in
   Array.sort (
      fun a b ->
         let va = crit_path_value.(a) in 
         let vb = crit_path_value.(b) in
         compare vb va
   ) crit_path_order;
   crit_path_order

let check_instruction_ressource (instruction_usage: int array) (resource: int array) : bool =
   Array.for_all2 (fun a b -> a>=b) resource instruction_usage

let critical_paths_scheduler (p:problem) : solution option =
   let latency_constraint_array = compute_latency_constraint_array p in
   let nb_instruction = (Array.length latency_constraint_array) in
   
   let crit_path_value = compute_critical_paths latency_constraint_array in
   let max_latency = compute_max_latency latency_constraint_array in
   (*Set sorted in maximum critical path order and maximum latency when the first is a tie*)
   let module ISet = Set.Make(
      struct
        type t = int
        let compare (a) (b) =
          match (Stdlib.compare (crit_path_value.(a)) (crit_path_value.(b)),Stdlib.compare (max_latency.(a)) (max_latency.(b))) with
            | (0,0) -> Stdlib.compare a b
            | (0,c) -> c
            | (c,_) -> c
      end) in
   
   (*The solution*)
   let times = Array.make (nb_instruction + 1) (-1) in
   
   (*set of all unsheduled instructions*)
   let instructionSet = ref (ISet.of_list (List.init nb_instruction (fun i->i))) in
   let time = ref 0 in

   while not (ISet.is_empty !instructionSet) do
      let resource = ref (Array.init (Array.length p.resource_bounds) (fun i -> p.resource_bounds.(i))) in
      let has_possible = ref true in
      while !has_possible do
         (*Compute the set of possible value*)
         let possible_c = List.fold_left (fun acc {instr_from;instr_to;latency} -> 
            match times.(instr_from) with
            | -1 -> ISet.remove instr_to acc 
            | v when v+latency > !time -> ISet.remove instr_to acc 
            | v -> acc
            ) !instructionSet p.latency_constraints in
         let possible = ISet.filter (fun i -> check_instruction_ressource p.instruction_usages.(i) !resource) possible_c in
         
         (*Check maximum value (maximum as define at ISet creation)*)
         match ISet.max_elt_opt possible with
         | None -> has_possible := false
         | Some i -> 
            (*Update i*)
            times.(i) <- !time;
            instructionSet := ISet.remove i !instructionSet;
            Array.iteri (fun j v -> !resource.(j) <- !resource.(j) - v) p.instruction_usages.(i);
      done;
      time := !time + 1 (*potentioal optimisation : add more than one*)
   done;

   (*compute total makespan*)
   times.(nb_instruction) <- !time;
   Some times