open InstructionSchedulerTypes

open BNB_tools
module Scheduler = StepInstructionScheduler.Base
module Preprocess = PreprocessProblem

type t = {
    start :  Scheduler.t;
    (* problem : problem; *)
    (* initial_problem : problem; *)
    postprocess : Preprocess.t;
    choose : Strategy.t;
    (*computed value*)
    mutable schedule : int array option;
    mutable bounds : (int * int) option;
}

let init ?(choose) ?(preprocess) initial_problem = 
    (*MUST DO TC*)
    let (problem,postprocess) = match preprocess with
    | Some postprocess -> (initial_problem,postprocess)
    | _ -> Preprocess.compute initial_problem in
    
    let start = Scheduler.init problem [||] in

    let choose = match choose with
    | Some s -> s
    | None -> 
        let cp = Scheduler.compute_cp start in
        Strategy.from_order cp (* (Strategy.reverse_order cp) *) (* (Strategy.random_order cp)  *)
    in
    {start;(* problem; *)(* initial_problem; *)postprocess;choose;schedule=None;bounds=None;}

(* let compute_CP self = (Scheduler.compute_cp self.start) *)

let compute_core self = 
    let scheduler = Scheduler.copy self.start in
    let heuristic_ms = ref 0 in
    let flag = ref true in
    let choice_counter = ref 0 in
    let did_choose = ref false in
    while !flag do
      match Scheduler.total_makespan scheduler with
      | Some ms -> 
          heuristic_ms := ms;
          flag := false
      | None -> 
          match Scheduler.possible scheduler with
          | None -> 
            let _ = if !did_choose then (choice_counter := !choice_counter + 1) in
            did_choose := false;
            Scheduler.advance_time scheduler
          | Some possible -> 
                let possible_list = self.choose possible in
                match possible_list with
                | [] -> failwith "an instruction should be possible"
                | i::[] -> Scheduler.schedule_instruction scheduler i
                | i::_ -> 
                  did_choose := true;
                  Scheduler.schedule_instruction scheduler i;
    done;
    let heuristic_schedule = Scheduler.current_schedule scheduler in
    let heuristic_ms = !heuristic_ms in
    self.schedule <- Some heuristic_schedule;
    self.bounds <- Some ( heuristic_ms - !choice_counter, heuristic_ms );
    (heuristic_ms - !choice_counter,heuristic_ms)

let compute_schedule self = 
    match self.schedule with
    | Some v -> v
    | None -> 
    let _ = compute_core self in
    Option.get self.schedule

let compute_bounds self = 
    match self.bounds with
    | Some v -> v
    | None -> 
    let _ = compute_core self in
    Option.get self.bounds

let compute self : solution option = 
    let heuristic_schedule =
      match self.schedule with
      | Some s -> s
      | _ -> 
          ignore @@ compute_core self;
          Option.get self.schedule
    in
    let solution = ExportProblem.to_solution @@ Preprocess.postprocess heuristic_schedule self.postprocess (* (Array.append heuristic_schedule [|heuristic_ms|]) *) in
    (* check_schedule self.initial_problem solution; *)
    Some solution