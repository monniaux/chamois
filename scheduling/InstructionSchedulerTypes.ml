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
    (** An optional maximal total latency of the problem, after which the problem is deemed not schedulable. -1 means there should be no maximum. *)

    resource_bounds : int array;
    (** An array of number of units available indexed by the kind of resources to be allocated. It can be empty, in which case the problem is scheduling without resource constraints. *)

    live_regs_entry : Registers.Regset.t;
    (** The set of live pseudo-registers at entry. *)
    
    typing : RTLtyping.regenv;
    (** Register type map. *)
    
    reference_counting : ((Registers.reg, int * int) Hashtbl.t
                       * ((Registers.reg * bool) list array)) option;
    (** See BTLScheduleraux.reference_counting. *)
    
    instruction_usages: int array array;
    (** At index {i i} the vector of resources used by instruction number {i i}. It must be the same length as [resource_bounds] *)

    latency_constraints : latency_constraint list
    (** The latency constraints that must be satisfied *)
}

type solution = int array
type scheduler = problem -> solution option

type schedule_COMPLET =   {s:int array;m:int}
type schedule_FRAGMENT =  {s:int array;m:int}
type schedule_INCOMPLET = {s:int array}
type schedule_STATE =     {s:int array;r:int array}

