let default_regpress_compare a b =
  let amax = Array.fold_left (max) 0 in
  let asum = Array.fold_left (+) 0 in
  match amax a - amax b with
  | v when v <> 0 -> v
  | _ -> (*v = 0*)
  asum a - asum b 

module Config_BNB_small (* : BNB_Config.T *) = struct
  module Scheduler = StepInstructionScheduler.TC
  module UsagePattern = Cutting_Stock.FloatApproximation

  let preprocess_steps ~filter_0_instructions ~transitive_closure ~minimize ~inc_0_latency = 
    ignore filter_0_instructions;
    ignore transitive_closure;
    ignore minimize;
    ignore inc_0_latency;
    [ 
      filter_0_instructions;
      transitive_closure;
      inc_0_latency;
      transitive_closure;
      (* minimize; *)
    ]

  let do_resource_cut = true
  let do_simple_memorisaton = false
  let do_memorise_subproblem = true
  let do_subproblem_minimisation = true
  let do_bound_cut = true

  (*****************)
  let do_regpress = false
  let regpress_compare = default_regpress_compare
end 

module Config_BNB_big (* : BNB_Config.T *) = struct
  module Scheduler = StepInstructionScheduler.Base
  module UsagePattern = Cutting_Stock.FloatApproximation

  let preprocess_steps ~filter_0_instructions ~transitive_closure ~minimize ~inc_0_latency = 
    ignore filter_0_instructions;
    ignore transitive_closure;
    ignore minimize;
    ignore inc_0_latency;
    [ 
      filter_0_instructions;
      (* transitive_closure; *)
      inc_0_latency;
      (* transitive_closure; *)
      (* minimize; *)
    ]

  let do_resource_cut = true
  let do_simple_memorisaton = false
  let do_memorise_subproblem = true
  let do_subproblem_minimisation = true
  let do_bound_cut = true

  (*****************)
  let do_regpress = false
  let regpress_compare = default_regpress_compare
end 


module Config_BNB_RP_small (* : BNB_Config.T *) = struct
  module Scheduler = StepInstructionScheduler.BaseRC
  module UsagePattern = Cutting_Stock.FloatApproximation

  let preprocess_steps ~filter_0_instructions ~transitive_closure ~minimize ~inc_0_latency = 
    ignore filter_0_instructions;
    ignore transitive_closure;
    ignore minimize;
    ignore inc_0_latency;
    [ 
      (* filter_0_instructions; *)
      transitive_closure;
      inc_0_latency;
      (* transitive_closure; *)
      minimize;
    ]

  let do_resource_cut = true
  let do_simple_memorisaton = false
  let do_memorise_subproblem = true
  let do_subproblem_minimisation = true
  let do_bound_cut = true

  (*****************)
  let do_regpress = true
  let regpress_compare = default_regpress_compare
end 

module Config_BNB_RP_big (* : BNB_Config.T *) = struct
  module Scheduler = StepInstructionScheduler.BaseRC
  module UsagePattern = Cutting_Stock.FloatApproximation

  let preprocess_steps ~filter_0_instructions ~transitive_closure ~minimize ~inc_0_latency = 
    ignore filter_0_instructions;
    ignore transitive_closure;
    ignore minimize;
    ignore inc_0_latency;
    [ 
      (* filter_0_instructions; *)
      (* transitive_closure; *)
      inc_0_latency;
      (* transitive_closure; *)
      (* minimize; *)
    ]

  let do_resource_cut = true
  let do_simple_memorisaton = false
  let do_memorise_subproblem = true
  let do_subproblem_minimisation = true
  let do_bound_cut = true

  (*****************)
  let do_regpress = true
  let regpress_compare = default_regpress_compare
end 