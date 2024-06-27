(** Calculate "block" signatures for the CFC transformation *)

open Printf
open !Integers
open Maps
open RTL
open Kildall

(* Debugging *)
let debug = false

let print_label pc =
  Printf.fprintf stdout "l%d" (Camlcoq.P.to_int pc)

let print_ptree ppval tree =
  PTree.fold
    (fun _ pc v ->
      print_label pc; fprintf stdout ":"; ppval v;
      fprintf stdout "\n") tree ()

let print_join_points joins =
  if debug then (
    fprintf stdout "Join points: ";
    PTree.fold (fun _ pc _ -> print_label pc; fprintf stdout "; ") joins ();
    fprintf stdout "\n"
  )

let print_sigs msg sigs =
  if debug then (
    fprintf stdout "%s sigs:\n" msg;
    print_ptree (fun i -> fprintf stdout "%d" (Int32.to_int (Camlcoq.camlint_of_coqint i))) sigs
  )

(** Hash a signature from node *)
let hash_signature pc = (* TODO better hashing please *)
  Int.repr (BinNums.Zpos pc)

(** Compute join points *)
let join_points preds =
  PTree.map_filter1 (function _::_::_ -> Some () | _ -> None) preds

(** Get block end points *)
let get_ends cfg preds joins =
  let ends = PTree.map_filter1
      (function
        | Icond _ | Itailcall _ | Ireturn _ -> Some ()
        | _ -> None) cfg in
  let pjoins = PTree.fold
      (fun acc pc _ ->
         match PTree.get pc preds with
         | None -> acc
         | Some prs -> List.fold_left (fun acc pc -> PTree.set pc () acc) acc prs
      ) joins PTree.empty in
  PTree.combine
    (fun o1 o2 ->
       match o1, o2 with
       | None, None -> None
       | _, _ -> Some ())
    ends pjoins

(** Propagate signatures to predecessors *)
let propagate preds joins =
  let rec aux sigs wl =
    match wl with
    | [] -> sigs
    | (pc, sg)::tl ->
      if Option.is_some (PTree.get pc joins) then aux sigs tl
      else
        let prs = match PTree.get pc preds with Some pcs -> pcs | _ -> [] in
        let (sigs, wl) =
          List.fold_left
            (fun (sigs, wl) pr ->
               match PTree.get pr sigs with
               | Some _ -> (sigs, wl)
               | None -> (PTree.set pr sg sigs, (pr, sg)::wl))
            (sigs, tl) prs in
        aux sigs wl
  in aux

(** Compute the signatures *)
let compute_sigs cfg =
  let preds = make_predecessors cfg successors_instr in
  let joins = join_points preds in
  print_join_points joins;
  let ends = get_ends cfg preds joins in
  let sigs = PTree.map (fun pc _ -> hash_signature pc) ends in
  print_sigs "Start" sigs;
  let wl = PTree.elements sigs in
  let sigs = propagate preds joins sigs wl in
  print_sigs "End" sigs;
  (sigs, joins)
