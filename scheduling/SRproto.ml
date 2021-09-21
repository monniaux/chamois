open RTLcommonaux
open Maps
open AST
open RTL
open Camlcoq
open Op
open HashedSet
open Printf
open DebugPrint
open Kildall
open! Integers

type rid = Const of BinNums.positive | Var of BinNums.positive

type predicates = {
  mutable dsafe_CM : bool PMap.t option;
  mutable earliest_CM : bool PMap.t option;
  mutable insert_CM : bool PMap.t option;
}

type cand_kind = Mult2 of rid * rid

type cand_t = { mutable lhs_s : PSet.t; state : predicates }

let loop_vars = Hashtbl.create 100

let candidates = Hashtbl.create 100

let get_rid_id = function Var p | Const p -> p

let mk_def_predicates () =
  { dsafe_CM = None; earliest_CM = None; insert_CM = None }

let mk_cand pc =
  let pset = PSet.empty in
  { lhs_s = PSet.add pc pset; state = mk_def_predicates () }

let print_pset pp ps =
  List.iter (fun p -> fprintf pp "%d " (p2i p)) (PSet.elements ps)

let print_rid pp = function
  | Const p -> fprintf pp "Const %d " (p2i p)
  | Var p -> fprintf pp "Var %d " (p2i p)

let print_cand ckind cand =
  match ckind with
  | Mult2 (c1, c2) ->
      debug "Mult2 (n=[%a], %a * %a) / " print_pset cand.lhs_s print_rid c1
        print_rid c2

let cand_of_var p = function true -> Var p | false -> Const p

let is_cand_node pc cand = PSet.contains cand.lhs_s pc

let get_dsafe_CM_cand cand = get_some @@ cand.state.dsafe_CM

let get_earliest_CM_cand cand = get_some @@ cand.state.earliest_CM

let get_insert_CM_cand cand = get_some @@ cand.state.insert_CM

let set_dsafe_CM_cand m cand = cand.state.dsafe_CM <- Some m

let set_earliest_CM_cand m cand = cand.state.earliest_CM <- Some m

let set_insert_CM_cand m cand = cand.state.insert_CM <- Some m

let compute_insert_CM code cand =
  let dsafe_map = get_dsafe_CM_cand cand in
  let earliest_map = get_earliest_CM_cand cand in
  let insert_CM = ref (PMap.init false) in
  List.iter
    (fun (n, _) ->
      let dsafe = PMap.get n dsafe_map in
      let earliest = PMap.get n earliest_map in
      insert_CM := PMap.set n (dsafe && earliest) !insert_CM)
    (PTree.elements code);
  set_insert_CM_cand !insert_CM cand

(*
 * i=1
 * v=2
 * m=3
 * c=4
 * x=5
 * y=6
 * z=7
 *)

let example_earliest =
  let ex = ref PTree.empty in
  ex := PTree.set (i2p 1) (Iop (Ointconst (Z.of_sint 0), [], i2p 1, i2p 2)) !ex;
  ex :=
    PTree.set (i2p 2)
      (Icond (Ccompimm (Clt, Z.of_sint 10), [ i2p 2 ], i2p 3, i2p 4, None))
      !ex;
  ex := PTree.set (i2p 3) (Inop (i2p 6)) !ex;
  ex :=
    PTree.set (i2p 4)
      (Icond (Ccompimm (Cgt, Z.of_sint 5), [ i2p 2 ], i2p 7, i2p 5, None))
      !ex;
  ex := PTree.set (i2p 5) (Inop (i2p 8)) !ex;
  ex := PTree.set (i2p 6) (Iop (Odiv, [ i2p 2; i2p 3 ], i2p 2, i2p 9)) !ex;
  ex := PTree.set (i2p 7) (Inop (i2p 10)) !ex;
  ex := PTree.set (i2p 8) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 5, i2p 10)) !ex;
  ex := PTree.set (i2p 9) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 6, i2p 12)) !ex;
  ex :=
    PTree.set (i2p 10)
      (Icond (Ccomp Cgt, [ i2p 5; i2p 2 ], i2p 11, i2p 14, None))
      !ex;
  ex := PTree.set (i2p 11) (Inop (i2p 12)) !ex;
  ex := PTree.set (i2p 12) (Inop (i2p 13)) !ex;
  ex := PTree.set (i2p 13) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 7, i2p 14)) !ex;
  ex := PTree.set (i2p 14) (Ireturn None) !ex;
  {
    fn_sig =
      {
        sig_args = [];
        sig_res = Tvoid;
        sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false };
      };
    fn_params = [ i2p 2; i2p 3; i2p 4 ];
    fn_stacksize = Z.of_sint 0;
    fn_code = !ex;
    fn_entrypoint = i2p 1;
  }

(*
 * p=1
 * i=2
 * q=3
 * m=4
 * l=5
 * a=6
 * b=7
 * c=8
 * z=9
 *)

let example_knoop =
  let ex = ref PTree.empty in
  ex := PTree.set (i2p 1) (Iop (Ointconst (Z.of_sint 10), [], i2p 9, i2p 2)) !ex;
  ex := PTree.set (i2p 2) (Iop (Ointconst (Z.of_sint 5), [], i2p 1, i2p 3)) !ex;
  ex :=
    PTree.set (i2p 3)
      (Icond (Ccompimm (Cgt, Z.of_sint 3), [ i2p 1 ], i2p 5, i2p 4, None))
      !ex;
  ex :=
    PTree.set (i2p 4)
      (Iop (Oaddimm (Z.of_sint (-1)), [ i2p 1 ], i2p 1, i2p 3))
      !ex;
  ex := PTree.set (i2p 5) (Iop (Ointconst (Z.of_sint 1), [], i2p 2, i2p 6)) !ex;
  ex := PTree.set (i2p 6) (Iop (Ointconst (Z.of_sint 12), [], i2p 3, i2p 7)) !ex;
  ex := PTree.set (i2p 7) (Iop (Oadd, [ i2p 1; i2p 3 ], i2p 1, i2p 12)) !ex;
  ex := PTree.set (i2p 8) (Iop (Osub, [ i2p 1; i2p 3 ], i2p 1, i2p 7)) !ex;
  ex :=
    PTree.set (i2p 9) (Iop (Oaddimm (Z.of_sint 1), [ i2p 1 ], i2p 1, i2p 7)) !ex;
  ex :=
    PTree.set (i2p 10)
      (Iop (Oaddimm (Z.of_sint 5), [ i2p 2 ], i2p 2, i2p 9))
      !ex;
  ex :=
    PTree.set (i2p 11)
      (Iop (Oaddimm (Z.of_sint 1), [ i2p 2 ], i2p 2, i2p 8))
      !ex;
  ex :=
    PTree.set (i2p 12)
      (Icond (Ccompimm (Cgt, Z.of_sint 20), [ i2p 1 ], i2p 15, i2p 16, None))
      !ex;
  ex :=
    PTree.set (i2p 13)
      (Iop (Oaddimm (Z.of_sint 2), [ i2p 2 ], i2p 2, i2p 10))
      !ex;
  ex :=
    PTree.set (i2p 14)
      (Iop (Oaddimm (Z.of_sint 5), [ i2p 3 ], i2p 3, i2p 11))
      !ex;
  ex := PTree.set (i2p 15) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 6, i2p 18)) !ex;
  ex := PTree.set (i2p 16) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 7, i2p 19)) !ex;
  ex :=
    PTree.set (i2p 17)
      (Iop (Oaddimm (Z.of_sint 1), [ i2p 2 ], i2p 2, i2p 13))
      !ex;
  ex :=
    PTree.set (i2p 18)
      (Icond (Ccompimm (Cgt, Z.of_sint 100), [ i2p 6 ], i2p 20, i2p 19, None))
      !ex;
  ex := PTree.set (i2p 19) (Iop (Omul, [ i2p 4; i2p 5 ], i2p 4, i2p 21)) !ex;
  ex := PTree.set (i2p 20) (Iop (Odiv, [ i2p 4; i2p 5 ], i2p 2, i2p 14)) !ex;
  ex :=
    PTree.set (i2p 21)
      (Icond (Ccomp Ceq, [ i2p 4; i2p 3 ], i2p 23, i2p 17, None))
      !ex;
  ex :=
    PTree.set (i2p 22)
      (Iop (Oaddimm (Z.of_sint 3), [ i2p 2 ], i2p 2, i2p 14))
      !ex;
  ex :=
    PTree.set (i2p 23)
      (Icond (Ccomp Cgt, [ i2p 5; i2p 3 ], i2p 22, i2p 24, None))
      !ex;
  ex := PTree.set (i2p 24) (Iop (Omul, [ i2p 4; i2p 5 ], i2p 2, i2p 25)) !ex;
  ex := PTree.set (i2p 25) (Iop (Omove, [ i2p 1 ], i2p 3, i2p 26)) !ex;
  ex := PTree.set (i2p 26) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 8, i2p 27)) !ex;
  ex :=
    PTree.set (i2p 27)
      (Iop (Oaddimm (Z.of_sint 3), [ i2p 1 ], i2p 1, i2p 28))
      !ex;
  ex := PTree.set (i2p 28) (Ireturn None) !ex;
  {
    fn_sig =
      {
        sig_args = [];
        sig_res = Tvoid;
        sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false };
      };
    fn_params = [ i2p 4; i2p 5; i2p 6; i2p 7; i2p 8 ];
    fn_stacksize = Z.of_sint 0;
    fn_code = !ex;
    fn_entrypoint = i2p 1;
  }

let is_candidate_operator_rv = function
  | Omul | Omulhs | Omulhu | Omull | Omullhs | Omullhu | Omulf | Omulfs -> true
  | _ -> false

let transp_dst dst ckind =
  match ckind with
  | Mult2 (c1, c2) ->
      (not (P.( = ) (get_rid_id c1) dst)) && not (P.( = ) (get_rid_id c2) dst)

let rec transp_list args ck_set =
  match args with
  | [] -> true
  | p :: l -> transp_dst p ck_set && transp_list l ck_set

let transp_inst ckind = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Icond (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      true
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      transp_dst dst ckind
  | Ibuiltin (_, _, bdst, _) ->
      transp_list (AST.params_of_builtin_res bdst) ckind

let dsafe_tf f ckind cand pc after =
  debug "\nDsafe analyzing %d\n" (p2i pc);
  match PTree.get pc f.fn_code with
  | Some i ->
    let res = if is_cand_node pc cand then true
      else transp_inst ckind i && after in
        debug "\tconcluding %b" res; res
  | None -> false

let earliest_tf f ckind cand preds_list pc before =
  debug "\nEarl analyzing %d\n" (p2i pc);
  if pc = f.fn_entrypoint then (
    debug "\tentrypoint\n";
    true)
  else
    match PTree.get pc f.fn_code with
    | Some i ->
        let res =
          List.exists
            (fun pred ->
              let transp = transp_inst ckind i in
              debug "\ttransp is %b\n" transp;
              let dsafe = PMap.get pred (get_dsafe_CM_cand cand) in
              debug "\tdsafe is %b and before is %b\n" dsafe before;
              (not transp) || ((not dsafe) && before))
            preds_list
        in
        debug "\tconcluding %b" res;
        res
    | None -> false

module OrdPS = Set.Make (struct
  let compare = P.compare

  type t = P.t
end)

let forward_round_robin f tf ckind cand preds =
  let sol = ref (PMap.init false) in
  let wl =
    ref (OrdPS.of_list (List.map (fun t -> fst t) (PTree.elements f.fn_code)))
  in
  let rec fixpoint () =
    match OrdPS.max_elt_opt !wl with
    | None -> ()
    | Some pc ->
        wl := OrdPS.remove pc !wl;
        let inst = get_some @@ PTree.get pc f.fn_code in
        let succs_list = successors_instr inst in
        let before = ref false in
        let preds_list =
          match PTree.get pc preds with Some l -> l | None -> []
        in
        before := List.exists (fun pred -> PMap.get pred !sol) preds_list;
        let out = tf f ckind cand preds_list pc !before in
        sol := PMap.set pc out !sol;
        List.iter
          (fun succ ->
            let preds_list = get_some @@ PTree.get succ preds in
            if List.length preds_list = 1 then (
              sol := PMap.set succ out !sol;
              wl := OrdPS.union !wl (OrdPS.singleton succ)))
          succs_list;
        fixpoint ()
  in
  fixpoint ();
  !sol

let backward_round_robin f tf ckind cand preds =
  let sol = ref (PMap.init false) in
  let wl =
    ref (OrdPS.of_list (List.map (fun t -> fst t) (PTree.elements f.fn_code)))
  in
  let rec fixpoint () =
    match OrdPS.min_elt_opt !wl with
    | None -> ()
    | Some pc ->
        wl := OrdPS.remove pc !wl;
        let inst = get_some @@ PTree.get pc f.fn_code in
        let succs_list = successors_instr inst in
        let after = ref true in
        if List.length succs_list = 0 then after := false
        else after := List.for_all (fun succ -> PMap.get succ !sol) succs_list;
        let out = tf f ckind cand pc !after in
        sol := PMap.set pc out !sol;
        List.iter
          (fun succ ->
            let preds_list = get_some @@ PTree.get succ preds in
            if List.length preds_list = 1 then (
              sol := PMap.set succ out !sol;
              wl := OrdPS.union !wl (OrdPS.singleton succ)))
          succs_list;
        fixpoint ()
  in
  fixpoint ();
  !sol

let vars_body_node header pc = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Icond (_, _, _, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      ()
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      Hashtbl.replace loop_vars header
        (PSet.add dst (Hashtbl.find loop_vars header))
  | Ibuiltin (_, _, bdst, _) ->
      List.iter
        (fun dst ->
          Hashtbl.replace loop_vars header
            (PSet.add dst (Hashtbl.find loop_vars header)))
        (AST.params_of_builtin_res bdst)

let update_cands pc = function
  | Iop (op, [ r1; r2 ], _, _) -> (
      if is_candidate_operator_rv op then
        let cand1 = cand_of_var r1 true in
        let cand2 = cand_of_var r2 true in
        let mult2 = Mult2 (cand1, cand2) in
        match Hashtbl.find_opt candidates mult2 with
        | None -> Hashtbl.replace candidates mult2 (mk_cand pc)
        | Some old_cand -> old_cand.lhs_s <- PSet.add pc old_cand.lhs_s)
  | _ -> ()

let rec analyse_inner_loops code f = function
  | [] -> ()
  | (header, nodes) :: l ->
      List.iter
        (fun pc ->
          let node = get_some @@ PTree.get pc code in
          f header pc node)
        (PSet.elements nodes);
      analyse_inner_loops code f l

let find_candidates f lil =
  let visited = ref (PTree.map (fun _ _ -> false) f.fn_code) in
  let rec traverse_rec code pc =
    if not (get_some @@ PTree.get pc !visited) then (
      visited := PTree.set pc true !visited;
      let node = get_some @@ PTree.get pc f.fn_code in
      update_cands pc node;
      let succs_list = successors_instr node in
      List.iter (fun pc' -> traverse_rec code pc') succs_list)
    else ()
  in
  traverse_rec f.fn_code f.fn_entrypoint

let print_loop_vars () =
  let sk = ref PSet.empty in
  Hashtbl.iter
    (fun k v ->
      if not (PSet.contains !sk k) then (
        sk := PSet.add k !sk;
        debug "for loop %d: " (p2i k);
        List.iter (fun p -> debug "%d " (p2i p)) (PSet.elements v);
        debug "\n"))
    loop_vars

let print_candidates () =
  Hashtbl.iter
    (fun ckind cand ->
      print_cand ckind cand;
      debug "\n")
    candidates

let init_loop_tbls lil =
  List.iter (fun (h, _) -> Hashtbl.replace loop_vars h PSet.empty) lil

let name_me_later f =
  Hashtbl.iter
    (fun ckind cand ->
      let preds = make_predecessors f.fn_code successors_instr in
      let dsafe_map = backward_round_robin f dsafe_tf ckind cand preds in
      set_dsafe_CM_cand dsafe_map cand;
      let earliest_map = forward_round_robin f earliest_tf ckind cand preds in
      set_earliest_CM_cand earliest_map cand;
      compute_insert_CM f.fn_code cand;
      let insert_map = get_insert_CM_cand cand in
      debug "End FP for cand ";
      print_cand ckind cand;
      debug "\n";
      List.iter
        (fun (n, _) ->
          let dsafe = PMap.get n dsafe_map in
          let earliest = PMap.get n earliest_map in
          let insert = PMap.get n insert_map in
          debug "%d -> [%b; %b; %b]\n" (p2i n) dsafe earliest insert)
        (List.sort
           (fun (a, _) (b, _) -> compare (p2i a) (p2i b))
           (PTree.elements f.fn_code)))
    candidates

let proto_test_manual =
  Hashtbl.clear loop_vars;
  Hashtbl.clear candidates;
  debug_flag := true;
  (*let f = example_earliest in*)
  let f = Renumber.transf_function example_earliest in
  print_code f.fn_code;
  let open LICMaux in
  debug "Inner Loops:\n";
  print_inner_loops stderr f;
  let lil =
    PTree.elements
      (let _, _, l = inner_loops f in
       l)
  in

  if List.length lil > 0 then (
    init_loop_tbls lil;
    analyse_inner_loops f.fn_code vars_body_node lil);
  find_candidates f lil;
  debug "Start debug SRproto...\n";
  print_loop_vars ();
  print_candidates ();
  name_me_later f;
  debug_flag := false
