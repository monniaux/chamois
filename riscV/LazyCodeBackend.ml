open Op
open BTL
open BTL_Invariants
open BTLcommonaux
open Camlcoq
open LazyCodeCore

let is_constant_op op =
  match op with
  | Ointconst _ -> false (* TODO future work for now we only focus on long *)
  | Olongconst _ -> true
  | _ -> false

(* When the candidate is a pattern, this function is call on the first SRcons
 * (i.e. the last one when iterating, which is ending with SRnil).
 * If the instruction does not contains an immediate argument, then we
 * ensure one of the input register is detected as a constant. *)
let is_injuring_op op args cargs =
  match op with
  | Oaddimm _ -> false (* TODO future work *)
  | Oadd -> false (* TODO future work *)
  | Oaddlimm _ -> List.exists (P.( = ) (List.hd args)) cargs
  | Oaddl ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && not is_c2 then false
      else
        let ax = if is_c1 then a2 else a1 in
        List.exists (P.( = ) ax) cargs
  | _ -> false

(* Auxiliary function for candidate detection: the [sr_pattern] parameter
 * is a reference containing the current sequence, which will be either:
 * - continued if [sr_pattern] + [op, args, dst] is a valid pattern
 * - stopped (by writing [SRnil] in [sr_pattern]) if the triplet is
 *   a new candidate outside the pattern or if it is not a candidate. *)

(* - ~Insert /\ Continue = pattern valide, mais pas SR donc on attend l'instruction suivante...
 * - Insert /\ Continue = on est valide en SR, et potentiel pattern (shift seul par ex)
 * - ~Insert /\ ~Continue = on passe en CM
 * - Insert /\ ~Continue = SR valide mais pattern perdu (on insère et écrase) *)
let is_sr_candidate_op op args dst sr_pattern =
  if !ok_sr then
    match (op, args) with
    | Omul, [ a1; a2 ] -> (false, false) (* TODO future work *)
    | Oshllimm l, [ a1 ] -> (
        match !sr_pattern with
        | SRnil -> (true, true)
        | SRcons (Oshllimm _, _, _, SRnil) -> (false, true)
        | _ ->
            sr_pattern := SRnil;
            (true, false))
    | Omull, [ a1; a2 ] ->
        sr_pattern := SRnil;
        let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
        (is_c1 || is_c2, false)
    | Oaddl, [ a1; a2 ] -> (
        match !sr_pattern with
        | SRcons (Oshllimm _, [ s2 ], d2, SRcons (Oshllimm _, [ s1 ], d1, SRnil))
          ->
            (s1 = s2 && a1 = d1 && a2 = d2, false)
        | SRcons (Oshllimm _, [ s ], d, SRnil) ->
            ((s = a1 && d = a2) || (s = a2 && d = a1), false)
        | _ -> (false, false))
    | _ -> (false, false)
  else (false, false)

let is_immediate_sr_op = function Oshllimm _ -> true | _ -> false

let get_const_from_reg r =
  match Hashtbl.find constants r with
  | Olongconst l -> Camlcoq.camlint64_of_coqint l
  | _ -> failwith "get_const_from_reg: unsupported constant"

(* Extracting the constant value from a SR key. *)
let extract_ckey_const = function
  (* Single shift *)
  | CSR (SRcons (Oshllimm l, _, _, SRnil)) ->
      Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l))
  (* A shift of n where the result is added with n (odd multiplication) *)
  | CSR (SRcons (Oaddl, _, _, SRcons (Oshllimm l, _, _, SRnil))) ->
      Int64.add
        (Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l)))
        1L
  (* Two combined shifts (instruction selection) *)
  | CSR
      (SRcons
        ( Oaddl,
          _,
          _,
          SRcons (Oshllimm l1, _, _, SRcons (Oshllimm l2, _, _, SRnil)) )) ->
      Int64.add
        (Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l1)))
        (Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l2)))
  (* General case *)
  | CSR (SRcons (_, args, _, SRnil)) ->
      let r = List.find is_constant_reg args in
      get_const_from_reg r
  | _ -> failwith "extract_ckey_const: unsupported ckey"

(* Extracting the arguments to consider when looking a candidate.
 * For instance, when the candidate is the (shift + shift) pattern,
 * we first assert that arguments for both shifts are equal, and we
 * ignore the argument of the add, as it is simply the combination
 * of the shifts results. *)
let extract_ckey_args_sr = function
  | CSR (SRcons (Oaddl, _, _, SRcons (Oshllimm _, args, _, SRnil))) -> args
  | CSR
      (SRcons
        ( Oaddl,
          _,
          _,
          SRcons (Oshllimm _, args1, _, SRcons (Oshllimm _, args2, _, SRnil)) ))
    ->
      assert (args1 = args2);
      args1
  | CSR (SRcons (_, args, _, _)) -> args
  | _ -> failwith "extract_ckey_args_sr: invalid ckey"

let match_injuring_op op args dst r =
  match op with
  | Oaddlimm l ->
      if List.hd args = r && r = dst then Some (Camlcoq.camlint64_of_coqint l)
      else None
  | Oaddl ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && not is_c2 then None
      else
        let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
        if ax = r && r = dst then Some (get_const_from_reg ac) else None
  | _ -> None

(* This is the operation that we will use to insert an update in SR *)
let sr_update_op l = Oaddlimm l

let rec build_inst_from_csr lvaux csr it =
  match csr with
  | SRcons (op, args, dst, SRnil) ->
      let dst = List.hd lvaux in
      Bop (op, args, dst, def_iinfo ())
  | SRcons (Oaddl, _, dst, (SRcons (_, args, _, SRnil) as csr)) ->
      let dst = List.hd lvaux and tl = List.tl lvaux in
      let args = tl @ args in
      Bseq
        ( build_inst_from_csr tl csr (it + 1),
          Bop (Oaddl, args, dst, def_iinfo ()) )
      (*| SRcons (Oaddl, args, dst, (SRcons (_, _, _, SRcons (_, _, _, _)) as csr)) ->*)
      (*let dst = List.hd lvaux and args = List.tl lvaux in*)
      (*Bseq (build_inst_from_csr args csr, Bop (Oaddl, args, dst, def_iinfo ()))*)
  | SRcons (op, args, dst, csr) ->
      let dst = List.hd lvaux
      and args = if it = 0 then List.tl lvaux else args in
      Bseq
        ( build_inst_from_csr (List.tl lvaux) csr (it + 1),
          Bop (op, args, dst, def_iinfo ()) )
  | SRnil -> failwith "build_inst_from_csr: SRnil"

let rec build_ival_list_from_csr input lvaux ckey it =
  match ckey with
  | SRcons (op, args, dst, SRnil) ->
      let dst = List.hd lvaux in
      [ (Iop (Rop op, List.map (mk_ir input) args), dst) ]
  | SRcons (Oaddl, _, dst, (SRcons (_, args, _, SRnil) as csr)) ->
      let input' = if it = 0 then false else input and tl = List.tl lvaux in
      let args = tl @ args in
      (Iop (Rop Oaddl, List.map (mk_ir input') args), List.hd lvaux)
      :: build_ival_list_from_csr input tl csr (it + 1)
  | SRcons (op, args, dst, csr) ->
      let input', args =
        if it = 0 then (false, List.tl lvaux) else (input, args)
      in
      (Iop (Rop op, List.map (mk_ir input') args), List.hd lvaux)
      :: build_ival_list_from_csr input (List.tl lvaux) csr (it + 1)
  | SRnil -> []
