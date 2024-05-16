type exit_cause = 
   | Leaf of bool (*true iff branch better*)
   | Bound_Cut
   | Dom_Cut
   | Mem_Cut
   | Resource_Cut
   | Register_Cut
   | Finish

let branch_c = ref 0
let leaf_c = ref 0
let bound_cut_c = ref 0
let dom_cut_c = ref 0
let mem_cut_c = ref 0
let resource_cut_c = ref 0
let register_cut_c = ref 0

let finish_c = ref 0
let between_sections = ref []

let reset () = 
  branch_c    := 0;
  leaf_c      := 0;
  bound_cut_c := 0;
  dom_cut_c   := 0;
  mem_cut_c   := 0;
  finish_c    := 0;
  resource_cut_c := 0;
  register_cut_c := 0;
  between_sections := []

let inc r = r := !r + 1

let time (f:unit -> 'a) : float * 'a =
  let start = Sys.time () in
  let res = f () in
  (Sys.time () -. start, res)

let at_start () = 
  let branch_id = !branch_c in
  inc branch_c;
  branch_id

let at_exit (_branch_id) (cause:exit_cause) = 
  match cause with
  | Finish                -> inc finish_c
  | Bound_Cut             -> inc bound_cut_c
  | Mem_Cut               -> inc mem_cut_c
  | Leaf false            -> inc leaf_c
  | Leaf true             -> inc leaf_c;between_sections := !branch_c::!between_sections
  | Dom_Cut               -> inc dom_cut_c
  | Resource_Cut          -> inc resource_cut_c
  | Register_Cut          -> inc register_cut_c