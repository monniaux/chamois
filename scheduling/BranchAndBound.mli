open InstructionSchedulerTypes
open BNB_tools


(**
mutable    
*)
type t

type result = 
| Proven_Optimal of int array * int
| Proven_Impossible
| Unkown_Possible of int array * int
| Unkown

val init : ?choose:Strategy.t -> ?interupter:Interupter.t -> ?preprocess:PreprocessProblem.t -> problem -> int array -> int -> t

val copy : t -> t

val set_interupter : Interupter.t ->  t -> t
val set_upper_bound : int -> t-> t
val set_max_regpress : int array -> t -> t

(**
    None if interupt
    Some None if not better
    Some Some s when better with s a optimal schedule
*)
val compute : t -> result

val compute_regpress : t -> float -> result Seq.t