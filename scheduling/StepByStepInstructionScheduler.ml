include InstructionSchedulerTypes

module ISet = Set.Make(struct
   type t = int
   let compare = Stdlib.compare
end)

type info = {
   problem:problem;
   partial_solution:solution; (*WARING : Make this module not backtrackable*)
   current_time:int;
   available_resources : int array; (*WARING : Make this module not backtrackable*)
}

type core = ISet.t
type t = {info:info;core:core}

(**initialise the execution*)
let init (p:problem) : t =
   let nb_instruction = Array.length p.instruction_usages in
   let intern = 
      {info={
         problem=p;
         partial_solution=Array.make (nb_instruction + 1) (-1);
         current_time=0;
         available_resources=Array.copy p.resource_bounds;
      };core=(ISet.of_list (List.init nb_instruction (fun i->i)))} in 
   intern.info.partial_solution.(Array.length intern.info.partial_solution - 1) <- 1;
   intern

let copy (intern:t) : t =
   {info={
         problem=intern.info.problem;
         partial_solution=Array.copy intern.info.partial_solution;
         current_time=intern.info.current_time;
         available_resources=Array.copy intern.info.available_resources;
      };core=intern.core}(*CAREFULL to mutable*)

(*initialise the execution*)
(* let initWithInfo (prev:info) (change:latency_constraint) : t =
   let nb_instruction = Array.length prev.problem.instruction_usages in
   {info={
      problem={prev.problem with latency_constraints = change::(prev.problem.latency_constraints)};
      partial_solution=Array.copy prev.partial_solution;
      current_time=prev.current_time;
      available_resources=Array.copy prev.available_resources;
   };core=(ISet.of_list (List.init nb_instruction (fun i->i)))} *)

(**Verify that the usage of ressource [instruction_usage] don't exceed [resource]*)
let check_instruction_ressource (instruction_usage: int array) (resource: int array) : bool =
   Array.for_all2 (fun a b -> a>=b) resource instruction_usage

(**List possible value at current time*)
let get_possible ({info={problem;partial_solution;current_time;available_resources};core=unsheduled_instructions}:t) : ISet.t =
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
let advance_time ({info=exe;core=unsheduled_instructions}:t):t = 
   Array.iteri (fun i v -> exe.available_resources.(i) <- v) exe.problem.resource_bounds;
   exe.partial_solution.(Array.length exe.partial_solution - 1) <- exe.current_time + 2;
   {info={ exe with current_time=exe.current_time + 1 };core=unsheduled_instructions}

(**add instruction i to the schedule*)
let shedule_instruction ({info=exe;core=unsheduled_instructions}:t) (i:int) : t =
   Array.iteri (fun j v -> exe.available_resources.(j) <- exe.available_resources.(j) - v) exe.problem.instruction_usages.(i);
   exe.partial_solution.(i) <- exe.current_time;
   {info=exe;core=ISet.remove i unsheduled_instructions}

(**
      force i to be schedule before j
*)
let force_order ({info=exe;core}:t) ?(strict=false) (i:int) (j:int): t =
   let latency = if strict then 1 else 0 in
   let new_problem = {exe.problem with latency_constraints = {instr_from=i;instr_to=j;latency}::exe.problem.latency_constraints} in
   {info = {exe with problem = new_problem};
   core}

(**advance one step*)
let step (exe:t) (compare):t =
   let possible = get_possible exe in
   match ISet.cardinal possible with
   | 0 -> advance_time exe
   | _ -> 
      match List.sort (fun a b -> compare b a) (ISet.elements possible) with
      |e::_ -> shedule_instruction exe e
      |_ -> failwith "set should not be empty"

(**return true iff all instruction are scheduled*)
   let is_finish ({core=unsheduled_instructions}:t) : bool = ISet.cardinal unsheduled_instructions == 0

(**advance to the next choise (minimum of 0 step)*)
let rec next_choice (pexe:t) : (t*int list) =
   let possible = get_possible pexe in
   match ISet.cardinal possible with
   | 0 when (is_finish pexe)-> (pexe,[])
   | 0 -> next_choice (advance_time pexe)
   | 1 -> next_choice (shedule_instruction pexe (ISet.max_elt possible))
   | _ -> 
      (
         pexe,
         ISet.fold (fun i acc -> i::acc) possible []
      )

(**compute and return the schedule*)
let schedule (start_exe:t) (compare) : solution = 
   let _ = ISet.empty in
   let rexe = ref start_exe in
   while not (is_finish !rexe)
   do
      rexe := step !rexe compare;
   done;
   let {info} = !rexe in
   info.partial_solution