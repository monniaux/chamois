open RTLcommonaux
open Maps
open AST
open RTL
open Camlcoq
open Op
open HashedSet
open Printf
open DebugPrint
open Lattice
open Kildall
open! Integers

type rid = Const of BinNums.positive | Var of BinNums.positive

type mult2_cand = { ops : rid * rid; mutable lhs_s : PSet.t }

type predicates = {
  mutable dsafe_CM : bool PMap.t option;
  mutable earliest_CM : bool PMap.t option;
  mutable insert_CM : bool PMap.t option;
}

type cand = Mult2 of mult2_cand * predicates

let get_rid_id = function Var p | Const p -> p

let mk_def_predicates () =
  { dsafe_CM = None; earliest_CM = None; insert_CM = None }

let mk_mult2 c1 c2 pc =
  let pset = PSet.empty in
  Mult2 ({ ops = (c1, c2); lhs_s = PSet.add pc pset }, mk_def_predicates ())

let compare_cand c1 c2 =
  match (c1, c2) with Mult2 (m1, _), Mult2 (m2, _) -> m1.ops = m2.ops

let print_pset pp ps =
  List.iter (fun p -> fprintf pp "%d " (p2i p)) (PSet.elements ps)

let print_rid pp = function
  | Const c -> fprintf pp "Const %d " (p2i c)
  | Var c -> fprintf pp "Var %d " (p2i c)

let print_cand = function
  | Mult2 (m, _) ->
      let r1, r2 = m.ops in
      debug "(n=[%a], %a * %a) / " print_pset m.lhs_s print_rid r1 print_rid r2

let cand_of_var p = function true -> Var p | false -> Const p

let is_cand_node pc = function Mult2 (m, _) -> PSet.contains m.lhs_s pc

let get_dsafe_CM_cand = function Mult2 (_, p) -> get_some @@ p.dsafe_CM

let get_earliest_CM_cand = function Mult2 (_, p) -> get_some @@ p.earliest_CM

let get_insert_CM_cand = function Mult2 (_, p) -> get_some @@ p.insert_CM

let set_dsafe_CM_cand m = function Mult2 (_, p) -> p.dsafe_CM <- Some m

let set_earliest_CM_cand m = function Mult2 (_, p) -> p.earliest_CM <- Some m

let set_insert_CM_cand m = function Mult2 (_, p) -> p.insert_CM <- Some m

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

let loop_vars = Hashtbl.create 100

let loop_cands = Hashtbl.create 100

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

module BDS = Backward_Dataflow_Solver (LBoolean) (NodeSetBackward)
module FDS = Dataflow_Solver (LBoolean) (NodeSetForward)

let transp_dst dst = function
  | Mult2 (m, _) ->
      let c1, c2 = m.ops in
      get_rid_id c1 != dst && get_rid_id c2 != dst

let rec transp_list args cand_set =
  match args with
  | [] -> true
  | p :: l -> transp_dst p cand_set && transp_list l cand_set

let transp_inst cand = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Icond (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      true
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      transp_dst dst cand
  | Ibuiltin (_, _, bdst, _) ->
      transp_list (AST.params_of_builtin_res bdst) cand

let dsafe_tf f cand pc after =
  match PTree.get pc f.fn_code with
  | Some i -> if is_cand_node pc cand then true else transp_inst cand i && after
  | None -> false

let earliest_tf f cand preds pc before =
  if pc = f.fn_entrypoint then true
  else
    match PTree.get pc f.fn_code with
    | Some i ->
        let preds_list = get_some @@ PTree.get pc preds in
        List.exists
          (fun pred ->
            let transp = transp_inst cand i in
            let dsafe = PMap.get pred (get_dsafe_CM_cand cand) in
            (not transp) || ((not dsafe) && before))
          preds_list
    | None -> false

let vars_body_node header pc = function
  | Inop _
  | Istore (_, _, _, _, _)
  | Itailcall (_, _, _)
  | Icond (_, _, _, _, _)
  | Ijumptable (_, _)
  | Ireturn _ ->
      ()
  | Iop (_, _, dst, _) | Iload (_, _, _, _, dst, _) | Icall (_, _, _, dst, _) ->
      Hashtbl.add loop_vars header
        (PSet.add dst (Hashtbl.find loop_vars header))
  | Ibuiltin (_, _, bdst, _) ->
      List.iter
        (fun dst ->
          Hashtbl.add loop_vars header
            (PSet.add dst (Hashtbl.find loop_vars header)))
        (AST.params_of_builtin_res bdst)

(* TODO remove? *)
let add_candidate cands pc = function
  | Iop (op, args, dst, _) ->
      if is_candidate_operator_rv op then PSet.add pc cands else cands
  | _ -> cands

let update_cands header pc = function
  | Iop (op, [ r1; r2 ], _, _) -> (
      if is_candidate_operator_rv op then
        let vars = Hashtbl.find loop_vars header in
        let vars_r1 = PSet.contains vars r1 in
        let vars_r2 = PSet.contains vars r2 in
        if not (vars_r1 && vars_r2) then
          let olds = Hashtbl.find loop_cands header in
          let cand1 = cand_of_var r1 vars_r1 in
          let cand2 = cand_of_var r2 vars_r2 in
          let mult2 = mk_mult2 cand1 cand2 pc in
          if not (List.exists (fun c -> compare_cand c mult2) olds) then
            Hashtbl.add loop_cands header (mult2 :: olds)
          else
            let old_cand = List.find (fun c -> compare_cand c mult2) olds in
            match old_cand with
            | Mult2 (old_mult2, _) ->
                old_mult2.lhs_s <- PSet.add pc old_mult2.lhs_s)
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
  let sk = ref PSet.empty in
  Hashtbl.iter
    (fun k v ->
      if not (PSet.contains !sk k) then (
        sk := PSet.add k !sk;
        debug "for loop %d: " (p2i k);
        List.iter (fun c -> print_cand c) v;
        debug "\n"))
    loop_cands

let init_loop_trees lil =
  List.iter
    (fun (h, _) ->
      Hashtbl.add loop_vars h PSet.empty;
      Hashtbl.add loop_cands h [])
    lil

let name_me_later f =
  let sk = ref PSet.empty in
  Hashtbl.iter
    (fun k v ->
      if not (PSet.contains !sk k) then (
        sk := PSet.add k !sk;
        List.iter
          (fun cand ->
            let dsafe_map =
              get_some
              @@ BDS.fixpoint f.fn_code successors_instr (dsafe_tf f cand)
            in
            set_dsafe_CM_cand dsafe_map cand;
            let preds = make_predecessors f.fn_code successors_instr in
            let earliest_map =
              get_some
              @@ FDS.fixpoint f.fn_code successors_instr
                   (earliest_tf f cand preds) f.fn_entrypoint LBoolean.top
            in
            set_earliest_CM_cand earliest_map cand;
            compute_insert_CM f.fn_code cand;
            let insert_map = get_insert_CM_cand cand in
            debug "End FP for cand ";
            print_cand cand;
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
          v))
    loop_cands

let proto_test_manual =
  Hashtbl.clear loop_vars;
  Hashtbl.clear loop_cands;
  let f = example_earliest in
  let open LICMaux in
  print_inner_loops stderr f;
  let lil =
    PTree.elements
      (let _, _, l = inner_loops f in
       l)
  in
  init_loop_trees lil;
  analyse_inner_loops f.fn_code vars_body_node lil;
  analyse_inner_loops f.fn_code update_cands lil;
  debug_flag := true;
  debug "Start debug SRproto...\n";
  print_loop_vars ();
  print_candidates ();
  name_me_later f;
  debug_flag := false
