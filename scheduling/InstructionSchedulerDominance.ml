(*need to implement :
   - cardinality
   - add
   - intersection
   - is empty
   *)
module ISet = Set.Make(Int)

type t = {
  (*last used id*)
  mutable current_id : int;
  (*for each possible value of each coordinate, contain the set of memorised array with a lower value on this coorinate*)
  lower : ISet.t array array;
  bounds:(int*int) array;
}

(*
   create the structure using the given bounds
*)
let create (bounds_seq:(int*int) Seq.t) : t = 
  let bounds = Array.of_seq bounds_seq in
  let lower = Array.map (fun (min_size,max_size) -> Array.make (max_size + 1 - min_size) ISet.empty) bounds in
  {
  current_id = 0;
  lower;
  bounds
  }
(*
    Return true if a memorise array is lower or equal for all value
*)
let check_dominance {lower;bounds;_} seq: bool =
  (* Printf.printf "in check dominance %s \n" (Array.fold_left (fun acc v -> acc ^ " " ^ (string_of_int v))"" array); *)
  flush stdout;
  let lower_than_array = Seq.mapi (fun coord value -> lower.(coord).(value - fst bounds.(coord))) seq in 
  
  (* let lower_than_array_tab = Array.of_seq lower_than_array in
  Array.sort (fun a b -> Int.compare (ISet.cardinal a) (ISet.cardinal b)) lower_than_array_tab;
  let lower_than_array = Array.to_seq lower_than_array_tab in *)
  
  match lower_than_array () with
  | Seq.Nil -> failwith "empty sequence"
  | Seq.Cons (first,lower_than_array) -> 
  let lower_set = Seq.fold_left (fun acc s -> ISet.inter acc s) first (Seq.drop 1 lower_than_array) in
  (* Printf.printf "exit check dominance\n"; *)
  not (ISet.is_empty lower_set)
(*
    memorise the array
*)
let add_dominance intern seq: unit =
  (* Printf.printf "in add dominance\n";flush stdout; *)
  let {lower;bounds;current_id} = intern in
  intern.current_id <- current_id + 1;
  Seq.iteri (fun coord value -> 
    for s = (value - fst bounds.(coord)) to Array.length lower.(coord) - 1 do
      lower.(coord).(s) <- ISet.add current_id lower.(coord).(s)
    done
  ) seq

(********************************************************************************)

let _test_binary_array = (
  let dom1  = create (Array.to_seq [|(0,2);(0,2);(0,2);(0,2);(0,2)|]) in

  add_dominance dom1 (Array.to_seq [|0;1;1;1;0|]);
  assert (check_dominance dom1 (Array.to_seq [|1;1;1;1;1|]));
  assert (check_dominance dom1 (Array.to_seq [|1;1;1;1;0|]));
  assert (not(check_dominance dom1 (Array.to_seq [|0;0;0;0;0|])));
  assert (not(check_dominance dom1 (Array.to_seq [|0;1;0;1;0|])));
  assert (not(check_dominance dom1 (Array.to_seq [|1;1;0;1;1|])));

  add_dominance dom1 (Array.to_seq [|1;0;0;1;1|]);
  assert (check_dominance dom1 (Array.to_seq [|1;1;0;1;1|]));
  assert (check_dominance dom1 (Array.to_seq [|1;1;1;1;1|]));
  assert (not(check_dominance dom1 (Array.to_seq [|0;1;0;1;0|])));
)

(* include InstructionSchedulerTypes

module ISet = Set.Make(Int)

type t = {
  next_id : unit -> int;

  by_instructions_latency:ISet.t array array;
  by_ressource_usage:ISet.t array array;
  by_makespan:ISet.t array}

(*
l'idee : on domine si inf sur toutes les coordonées.  
*) 

let create p max_m : t = 
  let max_latency = Array.make (Array.length p.instruction_usages) 0 in
  List.iter (fun {instr_from;latency;_} -> 
    max_latency.(instr_from) <- max max_latency.(instr_from) latency
  ) p.latency_constraints; 
  
  let by_instructions_latency = Array.map (fun max_l -> 
    Array.make (max_l+2) ISet.empty
  ) max_latency in

  let by_ressource_usage = Array.map (fun r -> 
    Array.make (r+1) ISet.empty
  ) p.resource_bounds in

  let by_makespan =  Array.make (max_m) ISet.empty in
  
  let next_id_counter = ref 0 in 
  let next_id () = let id = !next_id_counter in next_id_counter := id + 1; id in
  {
    next_id;
    by_instructions_latency;
    by_ressource_usage;
    by_makespan;
  }

let check_dominance {by_instructions_latency;by_ressource_usage;by_makespan;_} state makespan = 
  
  let inf_set_array_lantency = Array.mapi (fun i v -> 
    by_instructions_latency.(i).(v+1) (*min -1*)
  ) state.s in 
  let inf_set_array_ressource = Array.mapi (fun i v -> 
    by_ressource_usage.(i).(v)
  ) state.r in
  let inf_set_makespan = by_makespan.(makespan - 1) in

  let inf_set_array = Array.concat [inf_set_array_lantency;inf_set_array_ressource;[|inf_set_makespan|]] in 
  (* ^^^^^ not pretty ^^^^^ *)

  Array.sort (fun a b -> Stdlib.compare (ISet.cardinal a) (ISet.cardinal b)) inf_set_array;
  let inf_set = Array.fold_left (fun acc v -> ISet.inter v acc) ISet.empty inf_set_array in
  ISet.is_empty inf_set

let add_dominance {by_instructions_latency;by_ressource_usage;by_makespan;next_id} state partial_makespan = 
  let id = next_id () in
  
  Array.iteri (fun i _ -> 
    for j = state.s.(i)+1 to Array.length by_instructions_latency.(i) - 1 (*-1 min*)
    do
      by_instructions_latency.(i).(j) <- ISet.add id by_instructions_latency.(i).(j)
    done
  ) by_instructions_latency;

  Array.iteri (fun i _ -> 
    for j = state.r.(i) to Array.length by_ressource_usage.(i) - 1
    do
      by_ressource_usage.(i).(j) <- ISet.add id by_ressource_usage.(i).(j)
    done
  ) by_ressource_usage;
  
  for j = partial_makespan to Array.length by_makespan - 1
  do
    by_makespan.(j) <- ISet.add id by_makespan.(j)
  done;

  ()  (*TODO remove every smaller thingy ? No ?*) *)

