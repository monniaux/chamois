(**WARING : this module is not backtrackable*)

open InstructionSchedulerTypes

type info = private {
   problem:problem;
   partial_solution:schedule_INCOMPLET;
   current_time:int;
   available_resources : int array; 
}

type core
type t = {info:info;core:core}

val init : problem -> t

val copy : t -> t

(**
   compute the schedule up to the next choice. return the list of possible next instructions 
*)
val next_choice : t -> (t*int list)

(**
   get the state of the partial solution
*)
val get_remaining : t -> schedule_STATE

(**
   force an instruction i to be schedule before an instruction j. If strict=true, they cannot overlap.    
*)
val force_order : t -> ?strict:bool -> int -> int -> t

val is_finish : t -> bool

(**
   compute a schedule using the given compare function to determine the order. Return a feasible schedule and its makespan
*)
val schedule : t -> (int -> int -> int) -> schedule_COMPLET
