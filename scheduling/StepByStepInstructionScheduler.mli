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

(**
   compute the schedule up to the next choice.
   Return a list of possible next instruction in decreassing order    
*)
val next_choice : t -> t*(int list)

(**
   force an instruction i to be schedule before an instruction j. If strict=true, they cannot overlap.    
*)
val force_order : t -> ?strict:bool -> int -> int -> t

val is_finish : t -> bool

(**
   compute a schedule using the given compare function to determine the order. Return a feasible schedule and its makespan
*)
val schedule : t -> (int -> int -> int) -> int array * int
