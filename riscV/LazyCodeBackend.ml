open Op
open Camlcoq
open LazyCodeCore

let is_constant_op op =
  match op with
  | Ointconst _ -> false (* TODO for now we only focus on long *)
  | Olongconst _ -> true
  | _ -> false

let is_injuring_op op args cargs =
  match op with
  | Oaddimm _ -> false (* TODO *)
  | Oadd -> false (* TODO *)
  | Oaddlimm _ -> List.exists (P.( = ) (List.hd args)) cargs
  | Oaddl ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && not is_c2 then false
      else
        let ax = if is_c1 then a2 else a1 in
        List.exists (P.( = ) ax) cargs
  | _ -> false

let is_sr_candidate_op op args dst sr_pattern =
  if !is_SR then
    match (op, args) with
    | Omul, [ a1; a2 ] -> false (* TODO *)
    | Oshllimm l, [ a1 ] -> (
        match !sr_pattern with
        | SRnil | SRcons (Oshllimm _, _, _, SRnil) -> true
        | _ ->
            sr_pattern := SRnil;
            true)
    | Omull, [ a1; a2 ] ->
        sr_pattern := SRnil;
        let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
        is_c1 || is_c2
    | Oaddl, [ a1; a2 ] -> (
        match !sr_pattern with
        | SRcons (Oshllimm _, [ s2 ], d2, SRcons (Oshllimm _, [ s1 ], d1, SRnil))
          ->
            s1 = s2 && a1 = d1 && a2 = d2
        | _ -> false)
    | _ -> false
  else false

let is_immediate_sr_op = function Oshllimm _ -> true | _ -> false

let get_const_from_reg r =
  match Hashtbl.find constants r with
  | Olongconst l -> Camlcoq.camlint64_of_coqint l
  | _ -> failwith "get_const_from_reg: unsupported constant"

let extract_ckey_const = function
  | CSR (SRcons (Oshllimm l, _, _, SRnil)) ->
      Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l))
  | CSR
      (SRcons
        ( Oaddl,
          _,
          _,
          SRcons (Oshllimm l1, _, _, SRcons (Oshllimm l2, _, _, SRnil)) )) ->
      Int64.add
        (Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l1)))
        (Int64.shift_left 1L (Int32.to_int (Camlcoq.camlint_of_coqint l2)))
  | CSR (SRcons (_, args, _, SRnil)) ->
      let r = List.find is_constant_reg args in
      get_const_from_reg r
  | _ -> failwith "extract_ckey_const: unsupported ckey"

let extract_ckey_args = function
  | CSR
      (SRcons
        ( Oaddl,
          _,
          _,
          SRcons (Oshllimm _, args1, _, SRcons (Oshllimm _, args2, _, SRnil)) ))
    ->
      assert (args1 = args2);
      args1
  | CSR (SRcons (_, args, _, _))
  | CCM (CMop (_, _, args))
  | CCM (CMload (_, _, _, args)) ->
      args
  | CSR SRnil -> failwith "extract_ckey_args: SRnil"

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

let sr_update_op l = Oaddlimm l
