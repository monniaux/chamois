(**
    [f filter] is the list of instruction [l] such that [filter.(i) = true] <=> [i in l].
    The order of those instruction in [l] determine the order in wich they will be explore in the branching algorithm.
*)
module Strategy : sig
    type t = bool array -> int list
    val from_order : int array -> t
end


module Interupter : sig
    type t = int -> unit
    type bnb_interuption = |TimeOut |TooDeep
    exception BnB_Interupt of bnb_interuption
    
    val empty : t
    val time : float -> t
    val deapth : int -> t
    val add : t -> t -> t
end