(**
The implementation of scheduler. Current implementations : 
with regpress : BaseRC
without regpress : Base, TC  
WARNING TC scheduler assume _transitive_closure
*)
module Scheduler = StepInstructionScheduler.Base

(**
The implementation of the cutting stock lower bound. Current implementations : Exact, FloatApproximation
*)
module UsagePattern = Cutting_Stock.FloatApproximation


(**
    given all preprocess function in argument, return the list of preprocess steps.
    WARNING some module can have assumption on the preprocess steps.
*)
let preprocess_steps _filter_0_instructions _transitive_closure _minimize _inc_0_latency = 
  (*list of preprocess steps*)
  (*WARNING some module can have assumption on the preprocess step*)
  [ 
    _filter_0_instructions;
    (* _transitive_closure; *)
    _inc_0_latency;
    (* _transitive_closure; *)
    _minimize;
  ]


let do_resource_cut = true
let do_simple_memorisaton = false
let do_memorise_subproblem = true
let do_subproblem_minimisation = true
let do_bound_cut = true

(*****************)
let do_regpress = false
