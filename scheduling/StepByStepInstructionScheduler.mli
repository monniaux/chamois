open InstructionSchedulerTypes

type info = private {
   problem:problem;
   partial_solution:solution; (*WARING : Make this module not backtrackable*)
   current_time:int;
   available_resources : int array; (*WARING : Make this module not backtrackable*)
}

type core
type t = {info:info;core:core}

val init : problem -> t

val copy : t -> t

val next_choice : t -> t*(int list)

val force_order : t -> ?strict:bool -> int -> int -> t

val is_finish : t -> bool

val schedule : t -> (int -> int -> int) -> solution
