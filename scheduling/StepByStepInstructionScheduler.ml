include InstructionSchedulerTypes

module ISet = Set.Make(struct
   type t = int
   let compare a b = Stdlib.compare b a
end)

type info = {
   problem:problem;
   partial_solution:schedule_INCOMPLET;
   current_time:int;
   available_resources : int array;
}

type core = ISet.t
type t = {info:info;core:core}

(**initialise the execution*)
let init (p:problem) : t =
   let nb_instruction = Array.length p.instruction_usages in
   let intern = 
      {info={
         problem=p;
         partial_solution={s=Array.make (nb_instruction) (-1)};
         current_time=0;
         available_resources=Array.copy p.resource_bounds;
      };core=(ISet.of_list (List.init nb_instruction (fun i->i)))} in 
   intern

let copy (intern:t) : t =
   {info={
         problem=intern.info.problem;
         partial_solution={s=Array.copy intern.info.partial_solution.s};
         current_time=intern.info.current_time;
         available_resources=Array.copy intern.info.available_resources;
      };core=intern.core}(*CAREFULL to mutable*)

(**Verify that the usage of ressource [instruction_usage] don't exceed [resource]*)
let check_instruction_ressource (instruction_usage: int array) (resource: int array) : bool =
   Array.for_all2 (fun a b -> a>=b) resource instruction_usage

(**List possible value at current time*)
let get_possible ({info={problem;partial_solution;current_time;available_resources};core=unsheduled_instructions}:t) : ISet.t =
   (*Compute the set of possible value*)
   let possible_for_latency = List.fold_left (fun acc {instr_from;instr_to;latency} -> 
      match partial_solution.s.(instr_from) with
      | -1 -> ISet.remove instr_to acc 
      | v when v+latency > current_time -> ISet.remove instr_to acc 
      | _ -> acc
      ) unsheduled_instructions problem.latency_constraints in
   let possible = ISet.filter (fun i -> check_instruction_ressource problem.instruction_usages.(i) available_resources) possible_for_latency in
   possible

(**advance time (and reset available resources) *)
let advance_time ({info=exe;core=unsheduled_instructions}:t):t = 
   Array.iteri (fun i v -> exe.available_resources.(i) <- v) exe.problem.resource_bounds;
   {info={ exe with current_time=exe.current_time + 1 };core=unsheduled_instructions}

(**add instruction i to the schedule*)
let shedule_instruction ({info=exe;core=unsheduled_instructions}:t) (i:int) : t =
   Array.iteri (fun j v -> exe.available_resources.(j) <- exe.available_resources.(j) - v) exe.problem.instruction_usages.(i);
   exe.partial_solution.s.(i) <- exe.current_time;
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
   let is_finish ({core=unsheduled_instructions;_}:t) : bool = ISet.cardinal unsheduled_instructions == 0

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

let get_remaining (intern:t) : schedule_STATE =
   let remaining = Array.make (Array.length intern.info.partial_solution.s) (0) in
   
   (*latency constraints*)
   List.iter (fun {instr_from;instr_to;latency} -> 
      let v = intern.info.partial_solution.s.(instr_from) in
      if v = (-1) then
         remaining.(instr_to) <- max remaining.(instr_to) latency
      else
         remaining.(instr_to) <- max remaining.(instr_to) (v+latency-intern.info.current_time)
   ) intern.info.problem.latency_constraints;

   (*resource constraints*)
   {s=Array.mapi (fun i v -> 
      match (intern.info.partial_solution.s.(i)) with
      | -1 when v > 0 -> v
      | -1 when v = 0 ->
         if check_instruction_ressource intern.info.problem.instruction_usages.(i) intern.info.available_resources then
            0
         else
            1
      | _ -> -1
   ) remaining}

(**compute and return the schedule*)
let schedule (start_exe:t) (compare) : schedule_COMPLET = 
   let _ = ISet.empty in
   let rexe = ref start_exe in
   while not (is_finish !rexe)
   do
      rexe := step !rexe compare;
   done;
   let {info;_} = !rexe in
   {s=info.partial_solution.s;m=info.current_time+1}