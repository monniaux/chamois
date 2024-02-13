open InstructionSchedulerTypes

type info = private {
   problem:problem;
   partial_solution:solution; (*WARING : Make this module not backtrackable*)
   current_time:int;
   available_resources : int array; (*WARING : Make this module not backtrackable*)
}

module type T = sig
   type core
   type t = {info:info;core:core}
   
   val init : problem -> t
   
   val next_choice : t -> t*(int list)

   val force_order : t -> int -> int -> t

   val is_finish : t -> bool
   
   val schedule : t -> solution
end

module [@ocaml.warning "-67"] Make(ISet:Set.S with type elt=int) : T