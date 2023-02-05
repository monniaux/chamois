(** Prepass scheduler backend specific implementation *)

type iflift_mode =
 | Default
 | Ignore_Liveness
 | Move_Stores

let compute_greedy_makespan seqa btl = 0

(* Do not do anything *)
let schedule_sequence seqa btl (live_regs_entry : Registers.Regset.t) 
    (typing : RTLtyping.regenv) (va : bool) reference ifliftopt =
  None
