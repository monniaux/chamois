
open InstructionSchedulerTypes

module Log = Tools.Log
open Tools.Adv_string_conversion
module Preprocess = PreprocessProblem

module Scheduler = ISOR_config.Scheduler
module UsagePattern = ISOR_config.UsagePattern
(* module Heuristic = Heuristic.CP *)

open BNB_tools
(* module Heuristic = Heuristic.CP *)


(*
live : (registre * nb_use) list
*)
(* let rec live_reg (use : (Registers.reg ) array) (scheduled_i : int list) (live : (Registers.reg * int) list) : (Registers.reg * int) list =
   match scheduled_i with
   | [] -> live
   | i::nxt -> 
      let r_i = use.(i) in
      let updated_raw = List.map (fun (r,nb) -> if r = r_i then (r,nb+1) else (r,nb)) live in
      let updated = if updated_raw = live then (r_i,1)::live else updated_raw in
      live_reg use nxt updated
      
let regpress (r_info:(Registers.reg, int * int) Hashtbl.t) (live : (Registers.reg * int) list) =
    *)
  

(********************************************************************************)
let maximum_slot_used times =
   let maxi = ref (-1) in
   for i=0 to (Array.length times)-2
   do
     maxi := max !maxi times.(i)
   done;
   !maxi;;
let check_schedule (problem : problem) (times : solution) =
   let nr_instructions = Array.length problem.instruction_usages in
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
     ) problem.latency_constraints

(********************************************************************************)

module Dom_interface = struct 

   type t = {
      d : int array;
      rho : int array;
      b : int
   }

   type core = {
      dom : Dominance.t;
      (* nb_instruction : int; *)
      (* nb_ressource : int; *)
   }

   (* let copy (self:core) : core = {
      dom = Dominance.copy self.dom
   } *)

   let dummy_core = {dom=Dominance.create @@ List.to_seq [(0,0)]}

   let dummy = {d=[||];rho=[||];b=0}

   let dominance_create problem (max_latency:int array) upper_bound : core = 
      (*WARNING change max_latency if schedule_STATE change*)
      if not ISOR_config.do_memorise_subproblem then 
         {dom = Dominance.create Seq.empty;(* nb_instruction=0; *)(* nb_ressource=0 *)}
      else
      let dom = Dominance.create (Seq.concat (List.to_seq [
         Seq.init (Array.length problem.instruction_usages) (fun i -> (-1,max_latency.(i))); (*TODO check if OK*)
         Seq.map (fun i -> (0,i)) (Array.to_seq problem.resource_bounds);
         List.to_seq [(-upper_bound,0)]
      ])) in
      {
         dom;
         (* nb_instruction = Array.length (problem.instruction_usages); *)
         (* nb_ressource = Array.length (problem.resource_bounds) *)
      }
      (* Dominance.create (Seq.concat (List.to_seq [
         Seq.init (Array.length problem.instruction_usages) (fun i -> (-1,min_latency.(i))); (*TODO check if OK*)
         Seq.map (fun i -> (0,i * upper_bound) ) (Array.to_seq problem.resource_bounds) (*ressource usage is the "mantis" of the current time *)
      ])) *)
   
   let dominance_check (core:core) (arg:t) : bool =
      if not ISOR_config.do_memorise_subproblem then false else
      Dominance.check_dominance core.dom  (Seq.concat (List.to_seq [
         Array.to_seq arg.d;
         Array.to_seq arg.rho;
         List.to_seq [-arg.b];
      ]))
   
   let dominance_add (core:core) (arg:t) : unit =
      if not ISOR_config.do_memorise_subproblem then () else
      Dominance.add_dominance core.dom (Seq.concat (List.to_seq [
      Array.to_seq arg.d;
      Array.to_seq arg.rho;
      List.to_seq [-arg.b];
      ]))
   
   (* let c_leaf core =
      {
         d=Array.make core.nb_instruction (-1);
         rho=Array.make core.nb_ressource (0);
         b=0;
      } *)

   let c_merge_child (parent:t) (possible:bool array) (c_child_l:t list) =
      let d = Array.mapi (fun i _ ->
         List.fold_left (fun acc v -> max acc v.d.(i)) (-1) c_child_l
      ) parent.d in
      Array.iteri (fun i v ->
         if v then 
            d.(i) <- parent.d.(i)
      ) possible;
      {parent with d}
   (*
   subproblem parent can branch on exactly all variables of possible. 
   c_child_l is an exostive list of the childs causes.
   WARNING parent should not be writen after call
   *)

   (* let c_reverse_time (curent:t) (c_next:t) = 
      {
         d = c_next.d;
         rho = curent.rho;
         b = curent.b;
      } *)
   (*
   WARNING curent and c_next should not be writen after call
   *)
end

(********************************************************************************)

module Sub_memory = Hashtbl.Make(struct
 type t = int array * int array
 let hash = Hashtbl.hash
 let equal (a1,a2) (b1,b2) = Array.for_all2 (=) a1 b1 && Array.for_all2 (=) a2 b2
end)

(* module IMap = Map.Make (Int) *)

type result = 
| Proven_Optimal of int array * int
| Proven_Impossible
| Unkown_Possible of int array * int
| Unkown

type t = {
  initial_problem : problem;
  max_regpress : int array;
  postprocess : Preprocess.t;
  usage_patterns : UsagePattern.t;
  problem : problem;
  cp : int array;
  initial_upper_bound : int;
  choose : Strategy.t;
  interupter : Interupter.t;

  start: Scheduler.t;
  dom_memory : Dom_interface.core;
  sub_memory : int Sub_memory.t;

  upper_bound : int ref;
  best_schedule : int array ref;
}

(* type bnb_return = {
  minimal_instructions_cause : int array
} *)
(* information return recurssively by the branch and bound algorithm *)

let copy (info:t) = {
   (* not change during runtime *)
   initial_problem = info.initial_problem;
   max_regpress = info.max_regpress;
   postprocess = info.postprocess;
   usage_patterns = info.usage_patterns;
   problem = info.problem;
   cp = info.cp;
   choose = info.choose;
   initial_upper_bound = info.initial_upper_bound;
   interupter = info.interupter;

   (* modify during runtime *)
   start = Scheduler.copy info.start;
   dom_memory = (* Dom_interface.copy *) info.dom_memory; (**** !!!!!! CHANGE TODO WARNING !!!!!! ****)
   sub_memory = Sub_memory.copy info.sub_memory;

   upper_bound = ref !(info.upper_bound);
   best_schedule = ref !(info.best_schedule) 
}

let set_upper_bound (bound:int) (info:t) : t = {info with initial_upper_bound = bound; upper_bound = ref bound}
let set_max_regpress (bounds:int array) (info:t) : t = {info with max_regpress = bounds}
let set_interupter (interupter:Interupter.t) (info:t) = {info with interupter}

let init 
  ?(choose)
  ?(interupter)
  ?(preprocess)
(initial_problem:problem) (nr_regs:int array) 
(initial_upper_bound:int) (* CARFULL dom memory is proportional to this upper bound ! *)
: t = 
   let (problem,postprocess) = match preprocess with
   | Some postprocess -> (initial_problem,postprocess)
   | _ -> Preprocess.compute initial_problem in
   (* let heuristic = Heuristic.init initial_problem in *)

   let regpress = match ISOR_config.do_regpress with
   | false -> [||]
   | true -> 
      let regpress = (Array.map (( * )0) nr_regs) in
      let rc = match problem.reference_counting with None -> failwith "reference counting is None when optimising regpress" | Some s -> s in
      List.iter (fun r -> 
         let (r_t,_) = match Hashtbl.find_opt (fst rc) r with Some v -> v | None -> failwith "reference counting incoherence : registrer not in hashtable" in
         regpress.(r_t) <- regpress.(r_t) + 1
      ) (Registers.Regset.elements problem.live_regs_entry);
      regpress
   in

   let start =  Scheduler.init problem regpress in
   let initial_cp = Scheduler.compute_cp start (* Heuristic.compute_CP heuristic *) in
   let choose  = match choose with
   | Some f -> f
   | None -> (* Strategy.switch2 @@ *) Strategy.from_order initial_cp (* (Strategy.random_order initial_cp) *) (* (Strategy.reverse_order initial_cp) *)
   in

   let dom_memory = if ISOR_config.do_memorise_subproblem then Dom_interface.dominance_create problem ( Scheduler.compute_advance_delay start) initial_upper_bound else Dom_interface.dummy_core in 
   let sub_memory = if ISOR_config.do_simple_memorisaton then Sub_memory.create 101 else Sub_memory.create 0 in (*TODO 101*)
   let interupter = match interupter with
   | Some f -> f
   | None -> Interupter.empty
   in
   (* Log.once (fun _ -> Printf.printf "WARNING : pattern calculation assume all instructions use some resources\n"); *)
   let usage_patterns = if not ISOR_config.do_resource_cut then UsagePattern.dummy else
      UsagePattern.compute_patterns problem.instruction_usages problem.resource_bounds in
   Log.p (2) (fun _ -> Printf.printf "finish init\n";flush stdout);
   {
      initial_problem;
      max_regpress = nr_regs;
      postprocess;
      usage_patterns;
      problem;
      cp = initial_cp;
      start;
      choose;
      dom_memory;
      sub_memory;
      initial_upper_bound;
      interupter;

      upper_bound = ref initial_upper_bound;
      best_schedule = ref [||];
   }


(* 
   cut based on a relaxation of resource constraints.
   In this case, the minimum schedule is of size critical path + delay.
   (proof without delay in the doc) 
*)
let _bound_cut (self: Scheduler.t) (delay: int array) (cp:int array) (upper_bound:int) =
   if not ISOR_config.do_bound_cut then None else
   
   (* find instruction with max (delay + cp) *)
   let max_dl = ref (-1) in
   let max_dl_i = ref (-1) in
   Array.iteri (fun i (d,l) -> 
      if d > (-1) && d + l > !max_dl then (
         max_dl := d+l;
         max_dl_i := i 
      )
   ) (Array.combine delay cp);

   let current_time = Scheduler.current_time self in
   (* Printf.printf "[%s] %d + %d + 1 >= %d ?\n" (string_of_int_array delay) current_time !max_dl !upper_bound; *)
   match current_time + !max_dl + 1 >= upper_bound with
   | true -> Some !max_dl_i
   | false -> None

(* 
   cut based on memorisation of previous sub-problem.
*)
let _dominance_cut (self: Scheduler.t) (delays: int array) (lower_bound:int) (dom_memory:Dom_interface.core) =
   if not ISOR_config.do_subproblem_minimisation then false else
   let ressources_usage = (Scheduler.current_resource_usage self) in
   Dom_interface.(dominance_check dom_memory {
      d    =  delays;
      rho  =  ressources_usage;
      b    =  lower_bound
   })

(* 
   cut based on direct memorisation of previous sub-problem.
*)
let _mem_cut self (mem: int Sub_memory.t) (delays: int array) (lower_bound:int) =
   if not ISOR_config.do_simple_memorisaton then false else
   let ressources_usage = (Scheduler.current_resource_usage self) in
   match Sub_memory.find_opt mem (ressources_usage,delays) with
   | None -> false
   | Some v when v<lower_bound -> false
   | Some _ -> true

(*
   cut based on a relaxation of latency constraints.
   The bound return must be a lower bound on the cutting stock problem.
*)
let _resource_bound_cut (patterns:UsagePattern.t) (instruction_usages:int array array) (current_schedule: int array) (current_time:int) (upper_bound:int) =
   if not ISOR_config.do_resource_cut then false else
   let bound = UsagePattern.lower_bound instruction_usages (Array.map (fun i -> i=(-1)) current_schedule) patterns in
   (* Printf.printf "rb : %d + %d >= %d ?\n" current_time bound upper_bound; *)
   current_time + bound >= upper_bound

(*
   cut based on register pression overflow   
*)
let _register_cut (self : Scheduler.t) (max_regpress:int array) = 
   if not ISOR_config.do_regpress then false else
   let regpress = Scheduler.current_regpress self in
   Array.exists2 (>) regpress max_regpress

(*************************)

(* type blocking_constraint = Dom_interface.t option *)

type b_ret = {
   blocking_constraint : Dom_interface.t;
   did_regpress_cut : bool;
   found_better : bool
}

let return ?(blocking_constraint=Dom_interface.dummy) ?(did_regpress_cut=false) ?(found_better=false) () = {
   blocking_constraint;
   did_regpress_cut;
   found_better
}

let compute_core (info:t) = 
  let upper_bound = info.upper_bound in
  let best_schedule = info.best_schedule in
  (* 
     branch and bound (and more). 
     Update the best schedule as a side effect.
     Return a valid blocking_constraint of the given sub problem. 
  *)
  let rec bnb level (self: Scheduler.t) : b_ret = 
     info.interupter level;
     Log.p_indent level (3) (fun _ -> Printf.printf " schedule state : %s\n" (string_of_int_array (Scheduler.current_schedule self)));
     match  Scheduler.total_makespan self with
     (* Leaf worst than previous solution *)
     | Some m when m >= !upper_bound->
        Log.p_indent level (2) (fun _ -> Printf.printf " cutting %d >= %d\n" m !upper_bound); 
        return ~blocking_constraint:Dom_interface.{
              d   = Scheduler.compute_delay self;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - m);
         } ()
     (* Leaf better than previous solution *)
     | Some m -> 
        Log.p_indent level (2) (fun _ -> Printf.printf " keeping %d < %d\n" m !upper_bound); 
        upper_bound := m; 
        best_schedule := Scheduler.current_schedule self;
        return 
        ~found_better:true 
        ~blocking_constraint:Dom_interface.{ (*the optimal is updated so this blocking constraint become valid*)
              d   = Scheduler.compute_delay self;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - m);
         } ()(* (Scheduler.current_schedule self,m) *)
     (* Not a leaf *)
     | None -> 
        let ressources_usage = Scheduler.current_resource_usage self in
        let current_time = Scheduler.current_time self in
        (* let current_upper_bound = !upper_bound in *)
     
        (*cuts*)
        Log.p_indent level (3) (fun _ -> Printf.printf " check cut\n");
        let delay = Scheduler.compute_delay self in
        let extended_delay = Scheduler.compute_advance_delay self in
        (* justification for extended delay in doc *)
        match _bound_cut self delay info.cp !upper_bound with 
        |Some id ->
           Log.p_indent level (2) (fun _ -> Printf.printf " bound cut (%d)\n" id);
           let d = Array.make (Array.length extended_delay) (-1) in
           d.(id) <- extended_delay.(id); (*justification ?*)
           return ~blocking_constraint:Dom_interface.{
              d;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - current_time);
           } ()
        |None ->
        match _resource_bound_cut info.usage_patterns info.problem.instruction_usages (Scheduler.current_schedule self) current_time !upper_bound with
        | true -> 
           Log.p_indent level (2) (fun _ -> Printf.printf " resource bound cut\n");
           return ~blocking_constraint:Dom_interface.{
              d   = extended_delay;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - current_time);
           } ()
        | false ->
        match _register_cut self info.max_regpress with
        | true -> 
         Log.p_indent level (2) (fun _ -> Printf.printf " register cut [%s]\n" (string_of_int_array info.max_regpress));
         return ~did_regpress_cut:true ()
         (* failwith "register cut" *)
        | false ->
        match _mem_cut self info.sub_memory extended_delay (!upper_bound - current_time) with
        | true -> 
           Log.p_indent level (2) (fun _ -> Printf.printf " pur mem cut\n");
           return ~blocking_constraint:Dom_interface.{
              d   = extended_delay;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - current_time);
           } ()
        | false ->
        match _dominance_cut self extended_delay (!upper_bound - current_time) info.dom_memory with
        | true ->
           Log.p_indent level (2) (fun _ -> Printf.printf " dom/mem cut [%s]\n" (string_of_int_array extended_delay));
           return ~blocking_constraint:Dom_interface.{
              d   = extended_delay;
              rho = Scheduler.current_resource_usage self;
              b   = (!upper_bound - current_time);
           } () (*TODO minimize -> take the cause of dominance ?*)
        | false ->
        
        (* advance time *)
         match Scheduler.possible self with
         | None -> 
            Log.p_indent level (2) (fun _ -> Printf.printf " advance time\n");
            let current_usage = Array.copy  (Scheduler.current_resource_usage self) in
            Scheduler.advance_time self;
            let next_res = bnb (level+1) self in
            let res = match next_res with
            | {did_regpress_cut=true;_} -> next_res
            | _ when not ISOR_config.do_subproblem_minimisation -> next_res
            | {blocking_constraint=next_cause;_} ->
               assert (not next_res.did_regpress_cut);
               assert (Array.exists (fun x -> x <> -1) Dom_interface.(next_cause.d)); (* Child should not be a leaf *)
               let cause_d = Array.map2 (fun a b -> if b <> (-1) && a <> b then (b + 1) else b) extended_delay Dom_interface.(next_cause.d) in
               let (cause : Dom_interface.t) = Dom_interface.{ 
                  d = cause_d;
                  rho = current_usage;
                  b = next_cause.b + 1;
               } in
               Log.p_indent level (2) (fun _ -> Printf.printf " add sp [%s] [%s] %d\n" (string_of_int_array Dom_interface.(cause.d)) (string_of_int_array Dom_interface.(cause.rho)) Dom_interface.(cause.b));
               Dom_interface.dominance_add info.dom_memory cause;
               {next_res with blocking_constraint = cause}
            in
            res
         | Some possibles -> 
         let possible_list = info.choose (possibles) in

        (* remove dominated instruction => perte de perf, mettre en preprocess*)
        (* let rec aux l =
           match l with
           | [] -> []
           | hd::tl -> 
              if List.exists (fun i ->
                 Scheduler.runtime_dominance self i hd
              ) tl then
                 aux tl
              else
                 hd::(aux tl) 
        in
        let possible_list = aux possible_list in *)

        (* schedule when one instruction*)
        (* TODO cause *)
        (* match possible_list with
        | [] -> failwith "no instruction to schedule"
        | i::[] -> 
           Scheduler.schedule_instruction self i;
           bnb (level + 1) self
        | _ ->  *)

         (* branch on instructions*)
         Log.p_indent level (2) (fun _ -> Printf.printf " branch\n");

         let list_res = 
            List.map (fun branching_instruction -> 
               Log.p_indent level (2) (fun _ -> Printf.printf " branch on %d\n" branching_instruction);
               let child =  Scheduler.copy self in
               Scheduler.schedule_instruction child branching_instruction;
               bnb (level + 1) child
            ) (possible_list) 
         in
         let found_better = List.exists (fun v -> v.found_better) list_res in
         let did_regpress_cut = List.exists (fun v -> v.did_regpress_cut) list_res in
         
         match did_regpress_cut with
         | false -> (* no regpress cut : can memorise the cause and stop without time branching *)
            Log.p_indent level (2) (fun _ -> Printf.printf " memorise\n");
            if not ISOR_config.do_memorise_subproblem then return ~found_better () else
            
            (* add dominance *)
            let list_causes = List.map (fun res -> res.blocking_constraint) list_res in 
            let parent_cause = Dom_interface.{
               d   = extended_delay;
               rho = ressources_usage;
               b   = !upper_bound - current_time
            } in
            let cause = match ISOR_config.do_subproblem_minimisation with
               | false -> parent_cause
               | true -> Dom_interface.c_merge_child parent_cause possibles list_causes 
            in            
            Log.p_indent level (2) (fun _ -> Printf.printf " add sp [%s] [%s] %d\n" (string_of_int_array Dom_interface.(cause.d)) (string_of_int_array Dom_interface.(cause.rho)) Dom_interface.(cause.b));
            Dom_interface.dominance_add info.dom_memory cause;
            if ISOR_config.do_simple_memorisaton then (
               Sub_memory.add info.sub_memory ((Scheduler.current_resource_usage self),extended_delay) (!upper_bound - current_time)
            ) else ();

            return ~found_better ~blocking_constraint:cause ()

         | true -> (* contain a regpress cut : cannot memorise, must time branch *)
            Log.p_indent level (2) (fun _ -> Printf.printf " branch adv time\n");
            let _ (*TODO use*) = (
               let child = Scheduler.copy self in
               Scheduler.advance_time child;
               let next_cause_opt = bnb (level+1) child in
               next_cause_opt
            ) in
            return ~found_better ~did_regpress_cut ()
  in

  (*schedule imediately possible instructions with no resource usage*)
  (* ===> moved to preprocess
  Array.iteri (fun i possible -> 
     match possible with
     | true when (Array.for_all (fun v -> v=0) (info.problem.instruction_usages.(i))) -> 
        Scheduler.schedule_instruction info.start i
     | true -> ()
     | false -> ()
  ) (match Scheduler.possible info.start with | None -> [||] | Some s -> s); *)

  let _ = bnb 0 info.start in
  (* let _ = match res with
  | Some (res_s,_) -> assert (Array.for_all2 (=) res_s !best_schedule)
  | None -> () in *)
  match !best_schedule = [||] with
  | true -> None
  | false -> Some (!best_schedule,!upper_bound)

(**************************************************************************************************************************************************************************************************************************)

(* let compute_regpress (info:t) =
   let max_regpress_coeff = Array.fold_left (max) 0 info.max_regpress in
   let best_makespan = ref info.initial_upper_bound in
   let compute = (fun i ->
      let updated_info = {(copy info) with 
         initial_upper_bound = !best_makespan;
         max_regpress = Array.map (fun _ -> i) info.max_regpress
      } in
      try 
      match (compute_core updated_info) with
      | None -> Some None
      | Some (s,_) -> 
         best_makespan := 1 + Array.fold_left (max) 0 s;
         let solution = ExportProblem.to_solution @@ Preprocess.postprocess s info.postprocess in
         check_schedule info.initial_problem solution;
         Some (Some solution)
      with | Interupter.BnB_Interupt _ -> 
         Log.p (1) (fun _ -> Printf.printf " optimal not found (interupt)\n");
         None
   ) in
   let result_sequence = Seq.map compute @@ Seq.take (max_regpress_coeff) @@ Seq.ints 1 in
   result_sequence *)

let compute_regpress (info:t) (local_timeout:float) =
   let max_regpress_coeff = Array.fold_left (max) 0 info.max_regpress in
   let best_makespan = ref info.initial_upper_bound in
   let compute = (fun i ->
      let updated_info = {(copy info) with 
         interupter = Interupter.add info.interupter (Interupter.time local_timeout);
         initial_upper_bound = !best_makespan;
         max_regpress = Array.map (fun _ -> i) info.max_regpress
      } in
      try 
      match (compute_core updated_info) with
      | None -> Proven_Impossible
      | Some (s,m) -> 
         best_makespan := m;
         let postprocess_schedule = Preprocess.postprocess s info.postprocess in
         let makespan = 1 + Array.fold_left (max) 0 postprocess_schedule in
         check_schedule info.initial_problem (ExportProblem.to_solution postprocess_schedule);
         Proven_Optimal (postprocess_schedule,makespan)
      with Interupter.BnB_Interupt _ -> 
      match info.initial_upper_bound = !(info.upper_bound) with
      | true -> Unkown
      | false -> 
         let s = !(info.best_schedule) in
         let postprocess_schedule = Preprocess.postprocess s info.postprocess in
         let makespan = 1 + Array.fold_left (max) 0 postprocess_schedule in
         best_makespan := makespan;
         Unkown_Possible (postprocess_schedule,makespan)
   ) in
   let result_sequence = Seq.map compute @@ Seq.take (max_regpress_coeff) @@ Seq.ints 1 in
   result_sequence

let _compute_simple (info:t) = 
  try match (compute_core info) with
  | None -> 
     Log.p (1) (fun _ -> Printf.printf " no better than heuristic\n");
     Proven_Impossible
  | Some (s,_) -> 
     Log.p (1) (fun _ -> Printf.printf " solution : %s\n" (string_of_int_array s));
     let postprocess_schedule = Preprocess.postprocess s info.postprocess in
     let makespan = 1 + Array.fold_left (max) 0 postprocess_schedule in
     check_schedule info.initial_problem (ExportProblem.to_solution postprocess_schedule);
     Proven_Optimal (postprocess_schedule,makespan)
     (* Some (Some solution) *)
   with
   |Interupter.BnB_Interupt _ -> 
      Log.p (1) (fun _ -> Printf.printf " optimal not found (interupt)\n");
      match info.initial_upper_bound = !(info.upper_bound) with
      | true -> Unkown
      | false -> 
         let s = !(info.best_schedule) in
         let postprocess_schedule = Preprocess.postprocess s info.postprocess in
         let makespan = 1 + Array.fold_left (max) 0 postprocess_schedule in
         Unkown_Possible (postprocess_schedule,makespan)

let compute = _compute_simple