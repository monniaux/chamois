open InstructionSchedulerTypes
open BNB_tools


type t

(**
    choose : critical path first by default
    preprocess : ISORconfig by default
*)
val init : ?choose:Strategy.t -> ?preprocess:PreprocessProblem.t -> problem -> t
(* val compute_CP : t -> int array *)

(**
    return the schedule. Compute only if alreay computed
*)
val compute_schedule : t -> int array

(**
    return a lower and upper bound on the optimal makespan.
    The upper bound is equal to the schedule makespan.
    Compute only if alreay computed
*)
val compute_bounds : t -> int * int

(**
    return the schedule in the correct format. Compute only if alreay computed
*)
val compute : t -> solution option
