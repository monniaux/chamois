type iflift_mode =
 | Default
 | Ignore_Liveness
 | Move_Stores

(* Do not do anything *)
let schedule_sequence seqa btl (live_regs_entry : Registers.Regset.t) 
    (typing : RTLtyping.regenv) reference ifliftopt =
  None
