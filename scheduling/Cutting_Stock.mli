module type T = sig
    type t

    val dummy : t

    val compute_patterns :  int array array -> int array -> t
    (**
        [compute_patterns instruction_usage max_usage] compute the patterns 
    *)

    val lower_bound : int array array -> bool array -> t -> int
    (**
    [lower_bound usages filter patterns] compute a lower bound on the number of patterns needed for the instructions [i] such that [filter i] is true
    *)
end


module FloatApproximation : T
module Exact : T