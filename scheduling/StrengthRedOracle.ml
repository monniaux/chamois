open RTLcommonaux
open BTLcommonaux
open Maps
open RTL
open Camlcoq
open Op
open HashedSet
open DebugPrint
open Kildall
open! BTL
open BTLtypes
open StrengthRedCore

(** #Architecture dependent functions *)

(** Recognized operators for now (depend on arch, TODO gourdinl move elsewhere) *)
let is_candidate_operator_rv = function Omul | Omull -> true | _ -> false

(** Detect constants *)
let is_constant_rv op =
  match op with
  | Ointconst _ | Olongconst _ -> true
  | Ofloatconst _ | Osingleconst _ -> false (* TODO Support this later! *)
  | _ -> false

(** TODO
 * Pour le moment, pour tester rapidement le proto, on ne regarde que les
 * variables qui peuvent être maj avec une addition immédiate. A terme, il
 * faudrait supporter plus:
 * si une variable est multipliée par un flottant, on pourrait faire un
 * chargement de constante flottante c * d puis une addition flottante sur le
 * résultat, pour augmenter la portée de l'algo... *)

(** TODO : for now we will only support injuring ops of the
 * form v + c where v is a variable and c a constant
 * In the future, we may support substractions and form where both
 * operands are variables, if it scales on large programs... *)
let is_injuring_operator_rv = function
  | Oaddimm _ | Oaddlimm _ -> true
  | _ -> false

(** This function takes a constant and an injuring operation, and returns a
 * tuple (n, d) where n is the constant and d the injuring value. *)
let get_injuring_values_rv const inj =
  let cop = get_some @@ Hashtbl.find_opt constants const in
  match (cop, inj) with
  | Ointconst n, Some (Oaddimm d) -> (InjInt, n, d)
  | Olongconst n, Some (Oaddimm d)
  | Ointconst n, Some (Oaddlimm d)
  | Olongconst n, Some (Oaddlimm d) ->
      (InjLong, n, d)
  | _, _ -> (InjInt, Z.of_sint 0, Z.of_sint 0)

let create_injuring_operator_rv nv = function
  | InjInt -> Oaddimm nv
  | InjLong -> Oaddlimm nv

(** #Predicates computation functions *)

(** [compute_bwand cand p q r] computes bitwise and from predicates [p] and [q]
 * of cand, and stores the result in predicate [r] of cand. *)
let compute_bwand cand p q r =
  let p = get_predicate_cand cand p and q = get_predicate_cand cand q in
  let r_bv = Bitv.bw_and p q in
  set_predicate_cand cand r_bv r

let compute_insertR1 cand =
  let insertSR_bv = get_predicate_cand cand InsertSR
  and critical_bv = get_predicate_cand cand Critical
  and insertCM_bv = get_predicate_cand cand InsertCM
  and substcrit_bv = get_predicate_cand cand SubstCrit in
  let insertR1_bv =
    Bitv.bw_or
      (Bitv.bw_and insertSR_bv (Bitv.bw_not critical_bv))
      (Bitv.bw_and insertCM_bv substcrit_bv)
  in
  set_predicate_cand cand insertR1_bv InsertR1

let compute_insdelR2 cand =
  let latest_bv = get_predicate_cand cand Latest
  and isolated_bv = get_predicate_cand cand Isolated in
  let insertR2_bv = Bitv.bw_and latest_bv (Bitv.bw_not isolated_bv) in
  let delete_bv = Bitv.bw_not (Bitv.bw_and latest_bv isolated_bv) in
  set_predicate_cand cand insertR2_bv InsertR2;
  set_predicate_cand cand delete_bv Delete

(** Transp predicate on register [dst] *)
let transp_dst dst ckind =
  match ckind with
  | Mult2 (_, c1, c2) | Any2 (_, c1, c2) ->
      (not (P.( = ) (get_rid_id c1) dst)) && not (P.( = ) (get_rid_id c2) dst)
  | Any1 (_, c) -> not (P.( = ) (get_rid_id c) dst)
  | _ -> true

let rec transp_list args ck_set =
  match args with
  | [] -> true
  | p :: l -> transp_dst p ck_set && transp_list l ck_set

let rec transp_bb ckind = function
  | Bnop _
  | Bstore (_, _, _, _, _)
  | BF (Btailcall (_, _, _), _)
  | BF (Bjumptable (_, _), _)
  | BF (Breturn _, _)
  | BF (Bgoto _, _) ->
      true
  | Bop (_, _, dst, _)
  | Bload (_, _, _, _, dst, _)
  | BF (Bcall (_, _, _, dst, _), _) ->
      transp_dst dst ckind
  | BF (Bbuiltin (_, _, bdst, _), _) ->
      transp_list (AST.params_of_builtin_res bdst) ckind
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      transp_bb ckind ib1 && transp_bb ckind ib2

let rec injured_bb ckind = function
  | Bop (op, [ c ], dst, _) -> is_injuring_operator_rv op
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      injured_bb ckind ib1 || injured_bb ckind ib2
  | _ -> false

(** SRTransp or Transp predicate depending on [p], returns a tuple where fst
 * is tp/srtp and snd is the injuring predicate (in the SR case only). *)
let transp_compute ckind pc ib p =
  let tp =
    match PTree.get pc !transp with Some b -> b | None -> transp_bb ckind ib
  in
  if is_SR_predicate p && not tp then (false, injured_bb ckind ib)
  else (tp, false)

(** #Predicates transfer functions (to be used with round-robin algorithm) *)

(** Dsafe transfer function *)
let dsafe_tf (f : BTL.coq_function) revm succs_list predicate ckind cand pc ibf
    sol =
  debug "Dsafe analyzing %d\n" (p2i pc);
  let res =
    if List.length succs_list = 0 then false
    else if is_cand_node pc cand then true
    else
      let tp, inj = transp_compute ckind pc ibf.entry predicate in
      if inj then Bitv.set (get_predicate_cand cand Injured) (pget pc revm) inj;
      let after =
        List.for_all (fun succ -> Bitv.get sol (pget succ revm)) succs_list
      in
      debug "\ttransp is %b; after is %b\n" tp after;
      tp && after
  in
  debug "\tconcluding %b\n" res;
  res

(** Earliest transfer function *)
let earliest_tf (f : BTL.coq_function) revm preds_list predicate ckind cand pc
    ibf sol =
  debug "Earl analyzing %d\n" (p2i pc);
  if pc = f.fn_entrypoint then (
    debug "\tentrypoint\n";
    true)
  else
    let res =
      List.exists
        (fun pred ->
          let ipred = pget pred f.fn_code in
          let dsafe =
            let dsafe_p =
              if is_SR_predicate predicate then DsafeSR else DsafeCM
            in
            Bitv.get (get_predicate_cand cand dsafe_p) (pget pred revm)
          in
          let tp, _ = transp_compute ckind pred ipred.entry predicate in
          let before = Bitv.get sol (pget pred revm) in
          debug "\ttransp is %b, dsafe is %b and before is %b\n" tp dsafe before;
          (not tp) || ((not dsafe) && before))
        preds_list
    in
    debug "\tconcluding %b\n" res;
    res

(** Update transfer function *)
let update_tf (f : BTL.coq_function) revm succs_list predicate ckind cand pc ibf
    sol =
  debug "Update analyzing %d\n" (p2i pc);
  let res =
    if is_cand_node pc cand then true
    else
      List.exists
        (fun succ ->
          let insert =
            Bitv.get (get_predicate_cand cand InsertR1) (p2id succ)
          in
          let after = Bitv.get sol (p2id succ) in
          debug "\t insert is %b and after is %b\n" insert after;
          (not insert) && after)
        succs_list
  in
  debug "\tconcluding %b\n" res;
  res

(** Critical transfer function *)
let critical_tf (f : BTL.coq_function) revm succs_list predicate ckind cand pc
    ibf sol =
  debug "Critical analyzing %d\n" (p2i pc);
  let res =
    let ntp = not (fst (transp_compute ckind pc ibf.entry DsafeCM)) in
    let nused = not (is_cand_node pc cand) in
    let after =
      List.exists (fun succ -> Bitv.get sol (pget succ revm)) succs_list
    in
    debug "\tnused is %b, ntp is %b, and after is %b\n" nused ntp after;
    nused && (ntp || after)
  in
  debug "\tconcluding %b\n" res;
  res

(** SubstCrit transfer function *)
let substcrit_tf (f : BTL.coq_function) revm preds_list predicate ckind cand pc
    ibf sol =
  debug "SubstCrit analyzing %d\n" (p2i pc);
  let res =
    if Bitv.get (get_predicate_cand cand CritIns) (pget pc revm) then (
      debug "\tCritIns is true\n";
      true)
    else
      List.exists
        (fun pred ->
          let nused = not (is_cand_node pred cand) in
          let before = Bitv.get sol (pget pred revm) in
          debug "\tnused is %b and before is %b\n" nused before;
          nused && before)
        preds_list
  in
  debug "\tconcluding %b\n" res;
  res

(** Delay transfer function *)
let delay_tf (f : BTL.coq_function) revm preds_list predicate ckind cand pc ibf
    sol =
  debug "Delay analyzing %d\n" (p2i pc);
  let insertP =
    if !is_SR && is_SR_candidate ckind then InsertR1 else InsertCM
  in
  if Bitv.get (get_predicate_cand cand insertP) (pget pc revm) then (
    debug "\tinsertP is true, returns true\n";
    true)
  else if pc = f.fn_entrypoint then false
  else
    let res =
      List.for_all
        (fun pred ->
          let nused = not (is_cand_node pred cand) in
          let before = Bitv.get sol (pget pred revm) in
          debug "\tnused is %b and before is %b\n" nused before;
          nused && before)
        preds_list
    in
    debug "\tconcluding %b\n" res;
    res

(** Isolated transfer function *)
let isolated_tf (f : BTL.coq_function) revm succs_list predicate ckind cand pc
    ibf sol =
  debug "Isolated analyzing %d\n" (p2i pc);
  let res =
    List.for_all
      (fun succ ->
        let latest = Bitv.get (get_predicate_cand cand Latest) (pget succ revm)
        and nused = not (is_cand_node succ cand)
        and after = Bitv.get sol (pget succ revm) in
        debug "\tlatest is %b, nused is %b and after is %b\n" latest nused after;
        latest || (nused && after))
      succs_list
  in
  debug "\tconcluding %b\n" res;
  res

(** #Dataflow analysis part *)

(** Main dataflow function: a unidirectionnal round-robin worklist based
 * dataflow algorithm taking a transfer function as parameter, and working on
 * a single candidate at a time *)
let round_robin (f : BTL.coq_function) tf wl revm card predicate ckind cand
    preds =
  (* The worklist is made from CFG nodes *)
  let wl = ref wl
  and visited = Bitv.create card false
  (* The output will be a bitvector *)
  and is_fwd = is_fwd_predicate predicate
  and def = default_predicate_value predicate in
  let sol = Bitv.create card def in
  (* Pick function depends on forward/backward analysis: on a renumbered code,
   * for forward analysis, we select the max elt first, and for backward, the min *)
  let pick = if is_fwd then OrdPS.max_elt_opt else OrdPS.min_elt_opt in
  (* Try to converge on a fixpoint *)
  let rec fixpoint () =
    match pick !wl with
    | None -> ()
    | Some pc ->
        let bitvi = pget pc revm in
        wl := OrdPS.remove pc !wl;
        let ibf = pget pc f.fn_code in
        let succs_list = ibf.binfo.bb_successors
        and preds_list = pget pc f.fn_info.predecessors in
        let alist = if is_fwd then preds_list else succs_list in
        (* Apply the transfer function here *)
        let old_out = Bitv.get sol bitvi in
        let out = tf f revm alist predicate ckind cand pc ibf sol in
        if old_out != out || not (Bitv.get visited bitvi) then (
          Bitv.set visited bitvi true;
          let nlist = if is_fwd then succs_list else preds_list in
          Bitv.set sol bitvi out;
          wl := OrdPS.union !wl (OrdPS.of_list nlist));
        fixpoint ()
  in
  fixpoint ();
  sol

(*
let round_robin (f : BTL.coq_function) tf worklist card predicate ckind cand
    preds =
  (* The worklist is made from CFG nodes *)
  let wl = ref worklist
  and visited = ref (PTree.map (fun _ _ -> false) f.fn_info.fn_rtl_code)
  (* The output will be a bitvector *)
  and is_fwd = is_fwd_predicate predicate
  and def = default_predicate_value predicate in
  let sol = Bitv.create card def in
  (* Pick function depends on forward/backward analysis: on a renumbered code,
   * for forward analysis, we select the max elt first, and for backward, the min *)
  let pick = if is_fwd then OrdPS.max_elt_opt else OrdPS.min_elt_opt in
  (* Try to converge on a fixpoint *)
  let rec fixpoint () =
    match pick !wl with
    | None -> ()
    | Some pc ->
        wl := OrdPS.remove pc !wl;
        let inst = pget pc f.fn_info.fn_rtl_code in
        let succs_list = successors_instr inst in
        let preds_list =
          match PTree.get pc preds with Some l -> l | None -> []
        in
        let alist = if is_fwd then preds_list else succs_list in
        (* Apply the transfer function here *)
        let old_out = Bitv.get sol (p2id pc) in
        let out = tf f ckind cand alist predicate pc sol in
        if old_out != out || not (pget pc !visited) then (
          visited := PTree.set pc true !visited;
          let nlist = if is_fwd then succs_list else preds_list in
          Bitv.set sol (p2id pc) out;
          List.iter (fun n -> wl := OrdPS.union !wl (OrdPS.singleton n)) nlist);
        fixpoint ()
  in
  fixpoint ();
  sol
*)

(** Finds loop's variables (transfer function to be used with analyse_inner_loops) *)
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
        (OrdPS.add dst (Hashtbl.find loop_vars header))
  | Ibuiltin (_, _, bdst, _) ->
      List.iter
        (fun dst ->
          Hashtbl.replace loop_vars header
            (OrdPS.add dst (Hashtbl.find loop_vars header)))
        (AST.params_of_builtin_res bdst)

(*
let is_loop_var r =
  Seq.fold_left
    (fun res nodes -> res || PSet.contains nodes r)
    false
    (Hashtbl.to_seq_values loop_vars)
*)

(** TODO improve this algorithm to detect constants at a point and not whole constants...
 * Update the constants table (auxililary function) *)
let detect_constants_aux dst oop =
  let const = Const dst in
  if Option.is_some (Hashtbl.find_opt constants const) then
    Hashtbl.remove constants const
  else
    match oop with
    | Some op -> if is_constant_rv op then Hashtbl.replace constants const op
    | None -> ()

(** Detect constants (transfer function to be used with analyse_whole_function) *)

let rec detect_constants pc = function
  | Bop (op, _, dst, _) -> detect_constants_aux dst (Some op)
  | Bload (_, _, _, _, dst, _) | BF (Bcall (_, _, _, dst, _), _) ->
      detect_constants_aux dst None
  | BF (Bbuiltin (_, _, bdst, _), _) ->
      List.iter
        (fun dst -> detect_constants_aux dst None)
        (AST.params_of_builtin_res bdst)
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      detect_constants pc ib1;
      detect_constants pc ib2
  | _ -> ()

(** Checks if at least one of the operands is a constant *)
let loop_vars_check r1 r2 =
  let is_lv_r1 = Option.is_none (Hashtbl.find_opt constants (Const r1)) in
  let is_lv_r2 = Option.is_none (Hashtbl.find_opt constants (Const r2)) in
  debug "r1=%d and r2=%d [%b; %b]\n" (p2i r1) (p2i r2) is_lv_r1 is_lv_r2;
  if is_lv_r1 && is_lv_r2 then None
  else Some (cand_of_var r1 is_lv_r1, cand_of_var r2 is_lv_r2)

let build_cand1 op r =
  let is_lv_r = Option.is_none (Hashtbl.find_opt constants (Const r)) in
  Any1 (op, cand_of_var r is_lv_r)

let build_cand2 op r1 r2 =
  let is_lv_r1 = Option.is_none (Hashtbl.find_opt constants (Const r1))
  and is_lv_r2 = Option.is_none (Hashtbl.find_opt constants (Const r2)) in
  let c1 = cand_of_var r1 is_lv_r1 and c2 = cand_of_var r2 is_lv_r2 in
  if is_candidate_operator_rv op && not (is_lv_r1 && is_lv_r2) then (
    debug "build_cand2: is_candidate_operator_rv=%b\n"
      (is_candidate_operator_rv op);
    Mult2 (op, c1, c2))
  else Any2 (op, c1, c2)

let insert_cand cand pc =
  match Hashtbl.find_opt candidates cand with
  | None -> Hashtbl.replace candidates cand (mk_cand pc)
  | Some old_cand -> old_cand.lhs_s <- OrdPS.add pc old_cand.lhs_s

(** Update cands (transfer function to be used with analyse_whole_function) *)
let update_cands pc ib =
  let smashed_before = ref OrdPS.empty in
  let smashed_regs = function
    | Bop (_, _, dst, _) | Bload (_, _, _, _, dst, _) ->
        smashed_before := OrdPS.add dst !smashed_before
    | _ -> ()
  in
  let rec update_cands_rec pc ib =
    smashed_regs ib;
    match ib with
    | Bop (op, [], _, _) -> insert_cand (Any0 op) pc
    | Bop (op, [ r ], _, _) ->
        if Option.is_none (OrdPS.find_opt r !smashed_before) then
          let cand = build_cand1 op r in
          insert_cand cand pc
    | Bop (op, [ r1; r2 ], _, _) ->
        if
          (Option.is_none (OrdPS.find_opt r1 !smashed_before))
          && Option.is_none (OrdPS.find_opt r2 !smashed_before)
        then
          let cand = build_cand2 op r1 r2 in
          insert_cand cand pc
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        update_cands_rec pc ib1;
        update_cands_rec pc ib2
    | _ -> ()
  in
  update_cands_rec pc ib

let compute_latest revm cand pc ibf =
  let delay_bv = get_predicate_cand cand Delay in
  let delay_n = Bitv.get delay_bv (pget pc revm)
  and used_n = is_cand_node pc cand
  and latest_bv = get_predicate_cand cand Latest in
  let delay_succs =
    List.for_all
      (fun succ -> Bitv.get delay_bv (pget succ revm))
      (ibf.binfo.bb_successors)
  in
  Bitv.set latest_bv (pget pc revm) (delay_n && (used_n || not delay_succs))

let compute_accumulating ebb_predicates preds cand f pc node =
  let update = Bitv.get (get_predicate_cand cand Update) (p2id pc)
  and used = is_cand_node pc cand
  and is_entry = Bitv.get ebb_predicates.entries (p2id pc) in
  let is_exit = Bitv.get ebb_predicates.exits (p2id pc)
  and accumulating_bv = get_predicate_cand cand Accumulating
  and accumterm_bv = get_predicate_cand cand AccumTerm
  and preds_list = if not is_entry then pget pc preds else [] in
  let used_preds =
    List.exists (fun pred -> is_cand_node pred cand) preds_list
  in
  Bitv.set accumulating_bv (p2id pc) (update && (used || is_exit));
  Bitv.set accumterm_bv (p2id pc) (is_entry || used_preds)

let entries_extd_bb ebb_predicates preds (f : BTL.coq_function) pc node =
  let is_entry =
    if pc = f.fn_entrypoint then true
    else
      let preds_list = pget pc preds in
      List.exists
        (fun pred ->
          let ipred = pget pred f.fn_info.fn_rtl_code in
          let succs_list = successors_instr ipred in
          let card =
            List.fold_right
              (fun succ n ->
                let preds_of_succ = pget succ preds in
                List.length preds_of_succ + n)
              succs_list 0
          in
          card > 1)
        preds_list
  in
  Bitv.set ebb_predicates.entries (p2id pc) is_entry

let exits_extd_bb ebb_predicates f pc node =
  let succs_list = successors_instr node in
  let is_exit =
    if List.length succs_list = 0 then true
    else
      List.exists
        (fun succ -> Bitv.get ebb_predicates.entries (p2id succ))
        succs_list
  in
  Bitv.set ebb_predicates.exits (p2id pc) is_exit

(** Generic function taking a transfer function to apply on each loop node,
 * for each detected inner loop *)
let rec analyse_inner_loops (f : BTL.coq_function) tf = function
  | [] -> ()
  | (header, nodes) :: l ->
      List.iter
        (fun pc ->
          let node = pget pc f.fn_info.fn_rtl_code in
          tf header pc node)
        (PSet.elements nodes);
      analyse_inner_loops f tf l

(** Analyze the whole RTL function based on a given transfer function *)
let analyse_whole_function (f : BTL.coq_function) tf =
  let visited = ref (PTree.map (fun _ _ -> false) f.fn_info.fn_rtl_code) in
  let rec traverse_rec code pc =
    if not (pget pc !visited) then (
      visited := PTree.set pc true !visited;
      let node = pget pc f.fn_info.fn_rtl_code in
      tf f pc node;
      let succs_list = successors_instr node in
      List.iter (fun pc' -> traverse_rec code pc') succs_list)
    else ()
  in
  traverse_rec f.fn_info.fn_rtl_code f.fn_entrypoint

(** Main dataflow analysis *)
let dataflow_analysis (f : BTL.coq_function) preds =
  let revm = ref PTree.empty and last_id = ref 0 in
  List.iter
    (fun (n, _) ->
      revm := PTree.set n !last_id !revm;
      last_id := !last_id + 1)
    (PTree.elements f.fn_code);
  let wl =
    OrdPS.of_list (List.map (fun t -> fst t) (PTree.elements f.fn_code))
  in
  let card = OrdPS.cardinal wl in
  debug "cardinal is %d\n" card;
  Hashtbl.iter
    (fun ckind cand ->
      let dsafeCM_bv =
        round_robin f dsafe_tf wl !revm card DsafeCM ckind cand preds
      in
      set_predicate_cand cand dsafeCM_bv DsafeCM;
      let earliestCM_bv =
        round_robin f earliest_tf wl !revm card EarliestCM ckind cand preds
      in
      set_predicate_cand cand earliestCM_bv EarliestCM;
      compute_bwand cand DsafeCM EarliestCM InsertCM;

      if !is_SR && is_SR_candidate ckind then (
        set_predicate_cand cand (Bitv.create card false) Injured;
        let dsafeSR_bv =
          round_robin f dsafe_tf wl !revm card DsafeSR ckind cand preds
        in
        set_predicate_cand cand dsafeSR_bv DsafeSR;
        let earliestSR_bv =
          round_robin f earliest_tf wl !revm card EarliestSR ckind cand preds
        in
        set_predicate_cand cand earliestSR_bv EarliestSR;
        compute_bwand cand DsafeSR EarliestSR InsertSR;

        let critical_bv =
          round_robin f critical_tf wl !revm card Critical ckind cand preds
        in
        set_predicate_cand cand critical_bv Critical;
        compute_bwand cand InsertSR Critical CritIns;

        let substcrit_bv =
          round_robin f substcrit_tf wl !revm card SubstCrit ckind cand preds
        in
        set_predicate_cand cand substcrit_bv SubstCrit;
        compute_insertR1 cand;

        let update_bv =
          round_robin f update_tf wl !revm card Update ckind cand preds
        in
        set_predicate_cand cand update_bv Update;
        compute_bwand cand Injured Update InsUpd);

      let delay_bv =
        round_robin f delay_tf wl !revm card Delay ckind cand preds
      in
      set_predicate_cand cand delay_bv Delay;

      set_predicate_cand cand (Bitv.create card false) Latest;
      apply_over_function f.fn_code (compute_latest !revm cand);

      let isolated_bv =
        round_robin f isolated_tf wl !revm card Isolated ckind cand preds
      in
      set_predicate_cand cand isolated_bv Isolated;

      compute_insdelR2 cand;

      if !is_SR && is_SR_candidate ckind then (
        let ebb_predicates = mk_extd_bb_predicates card in
        analyse_whole_function f (entries_extd_bb ebb_predicates preds);
        analyse_whole_function f (exits_extd_bb ebb_predicates);

        set_predicate_cand cand (Bitv.create card false) Accumulating;
        set_predicate_cand cand (Bitv.create card false) AccumTerm;
        analyse_whole_function f
          (compute_accumulating ebb_predicates preds cand);

        print_extd_blocks_predicates ebb_predicates))
    candidates

(** #Strength-reduction update functions *)

let extract_injuring_op code pc =
  match pget pc code with Iop (inj, [ r ], _, _) -> Some inj | _ -> None

let eff cand pc n d =
  if Bitv.get (get_predicate_cand cand Injured) (p2id pc) then Z.( * ) n d
  else Z.of_sint 0

let rec accum_eff code cand pc preds inj_fct c =
  debug "AccumEff called for pc=%d\n" (p2i pc);
  let update_bv = get_predicate_cand cand Update in
  if not (Bitv.get update_bv (p2id pc)) then (Z.of_sint 0, InjInt)
  else
    let sop = extract_injuring_op code pc in
    let sz, n, d = inj_fct (Const c) sop in
    let accumterm_bv = get_predicate_cand cand AccumTerm in
    if Bitv.get accumterm_bv (p2id pc) then (eff cand pc n d, sz)
    else
      let pred = List.hd (pget pc preds) in
      let acc, sz' = accum_eff code cand pred preds inj_fct c in
      let eff = Z.( + ) (eff cand pc n d) acc in
      (eff, sz')

(** Extract a candidate constant and compute accum_eff if all verifications
 * are valid for replacement. *)
let check_eff_update code preds inj_fct pc c1 c2 cand =
  match (c1, c2) with
  | Var _, Const c | Const c, Var _ | Const c, Const _ ->
      accum_eff code cand pc preds inj_fct c
  | _, _ -> failwith "check_eff_update: can't have two variables"

(** Generate the full update assignment for an injuried induction variable *)
let get_update_assignment upd_op_fct pc h nv sz =
  let op = upd_op_fct nv sz in
  Iop (op, [ h ], h, pc)

(** #CFG manipulation functions *)

(** Insert a new node in the CFG *)
let insert_node code inst ins_target entry =
  let new_pos = n2pi () in
  (* Insert it *)
  let preds = make_predecessors !code successors_instr in
  code := PTree.set new_pos inst !code;
  (* Change predecessors of original node to point on the new variable *)
  match PTree.get ins_target preds with
  | Some preds_list ->
      debug "preds of %d are [" (p2i ins_target);
      List.iter
        (fun p ->
          debug "%d " (p2i p);
          let inst = pget p !code in
          let new_inst = change_successor ins_target new_pos inst in
          code := PTree.set p new_inst !code)
        preds_list;
      debug "]\n"
  | None ->
      assert (!entry = ins_target);
      entry := new_pos

(* Replace original candidates by a move using the new auxiliary variable *)
let replace_original_occurences code cand dst =
  List.iter
    (fun cand_pos ->
      if Bitv.get (get_predicate_cand cand Delete) (p2id cand_pos) then
        (* Replace every original occurence by vaux *)
        let orig_cand = pget cand_pos !code in
        let succ = List.hd (successors_instr orig_cand) in
        let target_dst = List.hd (get_regs_inst orig_cand) in
        let repl_inst = Iop (Omove, [ dst ], target_dst, succ) in
        code := PTree.set cand_pos repl_inst !code)
    (OrdPS.elements cand.lhs_s)

(** Aux function for code motion *)
let code_motion count_rep code new_entry cand op args dst =
  let dst_used = ref false in
  let insertR2_bv = get_predicate_cand cand InsertR2 in
  (* For each node *)
  Bitv.iteri_true
    (fun i ->
      count_rep := !count_rep + 1;
      let ins_target = i2pi i in
      debug "CMREP with ins_target=%d\n" (i + 1);
      dst_used := true;
      (* Make an auxiliary variable holding the candidate *)
      let vaux = Iop (op, args, dst, ins_target) in
      insert_node code vaux ins_target new_entry)
    insertR2_bv;
  !dst_used

let strength_reduction count_rep preds rtl_code new_code new_entry cand op c1 c2
    dst =
  let dst_used = ref false in
  let insertR2_bv = get_predicate_cand cand InsertR2 in
  let accumulating_bv = get_predicate_cand cand Accumulating in
  (* For each node *)
  Bitv.iteri
    (fun i accumulating ->
      count_rep := !count_rep + 1;
      let was_upd = ref false in
      (if accumulating then
       let ins_target = i2pi i in
       let nv, sz =
         check_eff_update rtl_code preds get_injuring_values_rv ins_target c1 c2
           cand
       in
       if not (Z.( = ) nv (Z.of_sint 0)) then (
         debug "UPDATE bitv ind is %d; ins_target is %d\n" i (p2i ins_target);
         (* Make an update variable *)
         let updinst =
           get_update_assignment create_injuring_operator_rv ins_target dst nv
             sz
         in
         was_upd := true;
         insert_node new_code updinst ins_target new_entry));
      if Bitv.get insertR2_bv i then (
        debug "SRREP\n";
        dst_used := true;
        let ins_target = if !was_upd then n2p () else i2pi i in
        debug "INSERT bitv ind is %d; ins_target is %d\n" i (p2i ins_target);
        (* Make an auxiliary variable holding the candidate *)
        let vaux =
          Iop (op, [ get_rid_id c1; get_rid_id c2 ], dst, ins_target)
        in
        insert_node new_code vaux ins_target new_entry))
    accumulating_bv;
  !dst_used

(** Apply the transformation based on previous analysis *)
let rewrite_graph (f : BTL.coq_function) preds =
  let rtl_code = f.fn_info.fn_rtl_code in
  let new_code = ref f.fn_info.fn_rtl_code in
  let new_entry = ref f.fn_entrypoint in
  let count_rep = ref 0 in
  Hashtbl.iter
    (fun ckind cand ->
      debug "applying for candidate ";
      print_cand ckind cand;
      debug "\n";
      let dst = r2pi () in
      let dst_used =
        match ckind with
        | Mult2 (op, c1, c2) | Any2 (op, c1, c2) ->
            if !is_SR && is_SR_candidate ckind then
              strength_reduction count_rep preds rtl_code new_code new_entry
                cand op c1 c2 dst
            else
              code_motion count_rep new_code new_entry cand op
                [ get_rid_id c1; get_rid_id c2 ]
                dst
        | Any1 (op, c) ->
            code_motion count_rep new_code new_entry cand op
              [ get_rid_id c ]
              dst
        | Any0 op -> code_motion count_rep new_code new_entry cand op [] dst
      in
      if dst_used then replace_original_occurences new_code cand dst
      else regd ())
    candidates;
  (!new_code, !new_entry)

(** #Main *)
let lazy_optim (f : BTL.coq_function) =
  (*Hashtbl.clear loop_vars;*)
  Hashtbl.clear constants;
  Hashtbl.clear candidates;
  (* TODO gourdinl add a real CompCert pass here *)
  (*let open StrengthRedExamples in*)
  (*let f = Renumber.transf_function example_knoop in*)
  (*debug_flag := true;*)
  (*let f_synth =*)
  (*Renumber.transf_function (insert_synthetic_nodes f)*)
  (*in*)
  (*let entry = f.fn_entrypoint in*)
  let rtl_code = f.fn_info.fn_rtl_code in
  let preds = make_predecessors rtl_code successors_instr in

  (*debug_flag := false;*)
  (*let open LICMaux in*)
  (*let lil =*)
  (*PTree.elements*)
  (*(let _, _, l = inner_loops entry rtl_code in*)
  (*l)*)
  (*in*)

  (*init_loop_tbls lil;*)
  (*analyse_inner_loops f vars_body_node lil;*)
  debug "Start debug SRproto...\n";
  (*print_loop_vars ();*)
  apply_over_function f.fn_code (tf_ibf_ib detect_constants);
  apply_over_function f.fn_code (tf_ibf_ib update_cands);
  print_constants ();
  print_candidates ();
  debug_flag := true;
  (*debug_flag := false;*)
  dataflow_analysis f preds;
  (*print_predicates f map_example_knoop_nbr check_example_knoop_result;*)
  find_last_node_reg (PTree.elements rtl_code);
  let code_sr, entry_sr = rewrite_graph f preds in
  if rtl_code != code_sr then (
    debug "old entry was %d\n and new one is %d\n" (p2i f.fn_entrypoint)
      (p2i entry_sr);
    debug "btl orig code\n";
    let open PrintBTL in
    print_btl_code stderr f.fn_code;
    debug "rtl orig code\n";
    print_code rtl_code;
    debug "trans code\n";
    print_code code_sr;
    (*print_predicates rtl_code (fun i -> i) (fun _ -> ());*)
    debug_flag := false);
  f

let proto_test_manual (f : BTL.coq_function) =
  match !Clflags.option_srproto with
  | "none" | "" -> f
  | "SR" -> lazy_optim f
  | "CM" ->
      is_SR := false;
      lazy_optim f
  | xxx -> failwith (Printf.sprintf "unknown -srproto: %s" xxx)
