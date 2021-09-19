open RTLcommonaux
open Maps
open AST
open RTL
open Camlcoq
open Op
open HashedSet
open DebugPrint
open! Integers

type cand = Const of BinNums.positive | Var of BinNums.positive

let cand_of_var p = function true -> Var p | false -> Const p

let loop_vars = Hashtbl.create 100

let loop_cands = Hashtbl.create 100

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

(*type predicate =*)
(*| Used | Transp | SRTransp | Injured*)

(*module DSafe =*)
(*struct*)
(*type t =*)
(*| *)

(*module FDFS = Dataflow_Solver*)
(*
 * let transp res =
 *
 *
 * let transp_list res = false
 *
 * let dsafe_tf f pc after =
 *   match PTree.get pc f.fn_code with
 *     | Some i -> (
 *           match i with
 *                 | Inop _ -> after
 *                       | Iop (op, args, res, _) ->
 *                                 if is_candidate_operator_rv op then (
 *                                             let sk = ref PSet.empty in
 *                                                         let in_loop = ref None in
 *                                                                     Hashtbl.iter
 *                                                                                   (fun k v ->
 *                                                                                                   if not (PSet.contains !sk k) then (
 *                                                                                                                     sk := PSet.add k !sk;
 *                                                                                                                                       if PSet.contains v pc then in_loop := Some v))
 *                                                                                                                                                     loop_vars;
 *                                                                                                                                                                 match !in_loop with
 *                                                                                                                                                                             | None -> transp_list args && after
 *                                                                                                                                                                                         | Some vars -> (
 *                                                                                                                                                                                                         match args with
 *                                                                                                                                                                                                                         | [ r1; r2 ] ->
 *                                                                                                                                                                                                                                             let vars_r1 = PSet.contains vars r1 in
 *                                                                                                                                                                                                                                                                 let vars_r2 = PSet.contains vars r2 in
 *                                                                                                                                                                                                                                                                                     not (vars_r1 && vars_r2)
 *                                                                                                                                                                                                                                                                                                     | _ -> failwith "dsafe_tf: wrong number of args in Op"))
 *                                                                                                                                                                                                                                                                                                               else transp res && after
 *                                                                                                                                                                                                                                                                                                                     | Iload (_, _, _, _, dest, _) -> transp dest && after
 *                                                                                                                                                                                                                                                                                                                           | Istore (_, _, _, _, _) -> after
 *                                                                                                                                                                                                                                                                                                                                 | Icall (_, _, _, res, _) -> transp res && after
 *                                                                                                                                                                                                                                                                                                                                       | Ibuiltin (_, _, res, _) ->
 *                                                                                                                                                                                                                                                                                                                                                 transp_list (AST.params_of_builtin_res res) && after
 *                                                                                                                                                                                                                                                                                                                                                       | Icond (_, _, _, _, _)
 *                                                                                                                                                                                                                                                                                                                                                             | Itailcall (_, _, _)
 *                                                                                                                                                                                                                                                                                                                                                                   | Ijumptable (_, _)
 *                                                                                                                                                                                                                                                                                                                                                                         | Ireturn _ ->
 *                                                                                                                                                                                                                                                                                                                                                                                   after)
 *                                                                                                                                                                                                                                                                                                                                                                                     | None -> false*)

let vars_body_node header = function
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

let add_candidate cands pc = function
  | Iop (op, args, dst, _) ->
      if is_candidate_operator_rv op then PSet.add pc cands else cands
  | _ -> cands

let update_cands header pc node =
  match node with
  | Iop (op, [ r1; r2 ], _, _) ->
      if is_candidate_operator_rv op then
        let vars = Hashtbl.find loop_vars header in
        let vars_r1 = PSet.contains vars r1 in
        let vars_r2 = PSet.contains vars r2 in
        if not (vars_r1 && vars_r2) then
          let olds = Hashtbl.find loop_cands header in
          let cand1 = cand_of_var r1 vars_r1 in
          let cand2 = cand_of_var r2 vars_r2 in
          if not (List.exists (fun (c1, c2) -> c1 = cand1 && c2 = cand2) olds)
          then Hashtbl.add loop_cands header ((cand1, cand2) :: olds)
  | _ -> ()

let rec find_candidates code = function
  | [] -> ()
  | (header, nodes) :: l ->
      List.iter
        (fun pc ->
          let node = get_some @@ PTree.get pc code in
          update_cands header pc node)
        (PSet.elements nodes);
      find_candidates code l

let rec compute_loop_vars code = function
  | [] -> ()
  | (header, nodes) :: l ->
      List.iter
        (fun pc ->
          let node = get_some @@ PTree.get pc code in
          vars_body_node header node)
        (PSet.elements nodes);
      compute_loop_vars code l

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

let print_cand_var = function
  | Const c -> debug "Const %d " (p2i c)
  | Var c -> debug "Var %d " (p2i c)

let print_candidates () =
  let sk = ref PSet.empty in
  Hashtbl.iter
    (fun k v ->
      if not (PSet.contains !sk k) then (
        sk := PSet.add k !sk;
        debug "for loop %d: " (p2i k);
        List.iter
          (fun (c1, c2) ->
            print_cand_var c1;
            print_cand_var c2;
            debug "/ ")
          v;
        debug "\n"))
    loop_cands

let init_loop_trees lil =
  List.iter
    (fun (h, _) ->
      Hashtbl.add loop_vars h PSet.empty;
      Hashtbl.add loop_cands h [])
    lil

let proto_test_manual =
  Hashtbl.clear loop_vars;
  Hashtbl.clear loop_cands;
  let open LICMaux in
  let lil =
    PTree.elements
      (let _, _, l = inner_loops example_knoop in
       l)
  in
  init_loop_trees lil;
  compute_loop_vars example_knoop.fn_code lil;
  find_candidates example_knoop.fn_code lil;
  debug_flag := true;
  print_loop_vars ();
  print_candidates ();
  debug_flag := false
