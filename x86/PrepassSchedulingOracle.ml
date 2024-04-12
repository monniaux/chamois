(** Prepass scheduler backend specific implementation *)

type iflift_mode =
 | Default
 | Ignore_Liveness
 | Move_Stores

let compute_greedy_makespan seqa btl = 0

(* Do not do anything *)
let schedule_sequence seqa olast live_regs_entry live_regs_exit typing va reference ifliftopt =
  None
