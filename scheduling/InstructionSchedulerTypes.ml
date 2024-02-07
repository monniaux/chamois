(*
  definition of types in InstructionScheduler.mli    
*)
type latency_constraint = {
  instr_from : int;
  instr_to : int;
  latency : int;
}

type problem = {
  max_latency : int;
  resource_bounds : int array;
  live_regs_entry : Registers.Regset.t;
  typing : RTLtyping.regenv;
  reference_counting : ((Registers.reg, int * int) Hashtbl.t
                      * ((Registers.reg * bool) list array)) option;
  instruction_usages: int array array;
  latency_constraints : latency_constraint list
}

type solution = int array
type scheduler = problem -> solution option