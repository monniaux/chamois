open RTLcommonaux
open BTLcommonaux
open Maps
open Camlcoq
open Op
open AST
open PrintBTL
open Printf
open! BTL
open BTLtypes
open BTL_Liveness
open Registers
open LazyCodeCore
open BTL_Invariants
open BTL_SyntheticNodes
open PrepassSchedulingOracleDeps

let is_constant_op op =
  match op with
  | Ointconst _ | Olongconst _ -> true
  | Ofloatconst _ | Osingleconst _ -> false (* TODO Support this later! *)
  | _ -> false

let is_injuring_op op args cargs =
  match op with
  | Oaddimm _ | Oaddlimm _ ->
      List.exists (P.(=) (List.hd args)) cargs
  | Oadd | Oaddl ->
    let a1 = List.nth args 0 and a2 = List.nth args 1 in
    let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
    if not is_c1 && not is_c2 then false
    else let ax = if is_c1 then a2 else a1 in List.exists (P.(=) ax) cargs
  | _ -> false

let is_sr_candidate_op op args =
  if !is_SR then
    match (op, args) with
    | Omul, [ a1; a2 ] | Omull, [ a1; a2 ] ->
        let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
        if is_c1 || is_c2 then Some [ (a1, is_c1); (a2, is_c2) ] else None
    | _ -> None
  else None

(** Detection, construction and insertion of candidates *)

let build_op_cand trap op args =
  (match trap with
  | TRAP -> stat_incr stat_nb_cand_trap
  | NOTRAP -> stat_incr stat_nb_cand_notrap);
  CMop (trap, op, args)

let build_op_cand trap op args =
  match is_sr_candidate_op op args with
  | Some lrid -> SR (op, lrid)
  | None -> build_op_cand trap op args

let build_load_cand trap chk addr args =
  stat_incr stat_nb_cand_trap;
  CMload (trap, chk, addr, args)

let insert_cand cand pc memdep =
  let ipc = p2i pc in
  match Hashtbl.find_opt candidates cand with
  | None -> Hashtbl.add candidates cand (mk_cand ipc memdep)
  | Some old_cand -> old_cand.lhs_s <- OrdIS.add ipc old_cand.lhs_s

(** Detect constants (transfer function to be used with apply_over_function) *)
let detect_constants_aux oop dst =
  if is_constant_reg dst then Hashtbl.remove constants dst
  else
    match oop with
    | Some op -> if is_constant_op op then Hashtbl.add constants dst op
    | None -> ()

let detect_constants pc = function
  | Bop (op, _, dst, _) -> detect_constants_aux (Some op) dst
  | Bload (_, _, _, _, dst, _) | BF (Bcall (_, _, _, dst, _), _) ->
      detect_constants_aux None dst
  | BF (Bbuiltin (_, _, bdst, _), _) ->
      List.iter (detect_constants_aux None) (AST.params_of_builtin_res bdst)
  | _ -> ()

(** Detect candidates (transfer function to be used with apply_over_function) *)
let rec detect_candidates pc = function
  | Bop (op, args, dst, _) ->
      let is_trap = is_trapping_op op in
      if candidate_op_filter op && ((is_trap && !ok_trap) || not is_trap) then
        let trap = if is_trap then TRAP else NOTRAP in
        let cand = build_op_cand trap op args in
        insert_cand cand pc (op_depends_on_memory op)
  | Bload (trap, chk, addr, args, dst, _) ->
      if !ok_trap then
        let cand = build_load_cand trap chk addr args in
        insert_cand cand pc true
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      detect_candidates pc ib1;
      detect_candidates pc ib2
  | _ -> ()

(** Extraction and match functions for candidates *)

let filter_candidates () =
  let clen = Hashtbl.length candidates in
  if !nlimit != 0 && clen > !nlimit then (
    let counter = ref 0 and opweights = OpWeights.get_opweights () in
    let larray =
      Hashtbl.fold
        (fun k v a ->
          a.(!counter) <-
            (match k with
            | CMop (_, op, args) ->
                (opweights.latency_of_op op (List.length args), Some k)
            | CMload (trap, chk, addr, args) ->
                ( opweights.latency_of_load trap chk addr (List.length args),
                  Some k )
            | _ -> (0, None));
          counter := !counter + 1;
          a)
        candidates
        (Array.make clen (0, None))
    in
    Array.sort (fun a b -> compare (fst a) (fst b)) larray;
    for i = 0 to clen - !nlimit - 1 do
      Hashtbl.remove candidates (get_some @@ snd @@ larray.(i))
    done;
    llog 1
      "Too many candidates! Filtered map: (clen=%d, nlimit=%d, newlen=%d)\n"
      clen !nlimit
      (Hashtbl.length candidates))

(** Extraction and match functions for candidates *)

let extract_candidate_args = function
  | CMop (_, _, args) | CMload (_, _, _, args) -> args
  | _ -> failwith "TODO: not yet supported"

let match_op_cand op args = function
  | CMop (_, op', args') -> op = op' && args = args'
  | _ -> false

let match_load_cand trap chk addr args = function
  | CMload (trap', chk', addr', args') ->
      trap = trap' && chk = chk' && addr = addr' && args = args'
  | _ -> false

(** Static analysis part *)

let initialize_static_predicates card cand =
  let tp = Bitv.create card (default_predicate_value P_tp)
  and ncomp = Bitv.create card (default_predicate_value P_ncomp)
  and xcomp = Bitv.create card (default_predicate_value P_xcomp)
  and n_earliest = Bitv.create card (default_predicate_value P_nearl)
  and x_earliest = Bitv.create card (default_predicate_value P_xearl)
  and n_latest = Bitv.create card (default_predicate_value P_nlat)
  and x_latest = Bitv.create card (default_predicate_value P_xlat) in
  set_predicate_cand cand tp P_tp;
  set_predicate_cand cand ncomp P_ncomp;
  set_predicate_cand cand xcomp P_xcomp;
  set_predicate_cand cand n_earliest P_nearl;
  set_predicate_cand cand x_earliest P_xearl;
  set_predicate_cand cand n_latest P_nlat;
  set_predicate_cand cand x_latest P_xlat

(** This function is parametrized with a transfer function [tf],
 to apply when encountering the candidate ([ckind], [cand]) in the block [ib].
 It updates 3 pointers:
 - [offset]: is equal to the number of BTL instruction at the end
 - [border]: indicates the point separating the entry part from the exit part
 - [first_smash]: contains the offset of the first instruction smashing the
   candidate dependencies *)
let traverse_ib_and_match_cand ckind cand offset border first_smash tf ib =
  let inc_offset () = offset := !offset + 1
  and cargs = extract_candidate_args ckind in
  let is_smashing dst _memdep =
    (cand.memdep && _memdep) || List.exists (P.( = ) dst) cargs in
  let is_smashing_op op args dst =
    if is_smashing dst false then
      (not (is_sr_candidate ckind) || not (is_injuring_op op args cargs))
    else false
  and update_smashing () =
    border := !offset;
    if !first_smash = 0 then first_smash := !offset;
    tf None
  in
  let apply_tf () =
    if !offset <= !first_smash || !border = 0 then tf (Some true)
    else if !border != 0 && !offset > !border then tf (Some false)
  in
  let rec find_exit_part_border ib =
    inc_offset ();
    match ib with
    | Bop (op, args, dst, _) ->
        if is_smashing_op op args dst then update_smashing ();
        if match_op_cand op args ckind then apply_tf ()
    | Bload (trap, chk, addr, args, dst, _) ->
        if is_smashing dst false then update_smashing ();
        if match_load_cand trap chk addr args ckind then apply_tf ()
    | Bstore (_, _, _, _, _) -> if cand.memdep then update_smashing ()
    | BF (Bcall (_, _, _, dst, _), _) ->
        if is_smashing dst true then update_smashing ()
    | BF (Bbuiltin (_, _, bdst, _), _) ->
        if
          cand.memdep
          || List.exists
               (fun dst -> is_smashing dst false)
               (AST.params_of_builtin_res bdst)
        then update_smashing ()
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        find_exit_part_border ib1;
        find_exit_part_border ib2
    | _ -> ()
  in
  find_exit_part_border ib

let static_predicates_for_cand ckind cand blk2id pc ib =
  let blkid = pget pc blk2id
  and offset = ref 0
  and border = ref 0
  and first_smash = ref 0
  and tp_bv = get_predicate_cand cand P_tp
  and x_comp_bv = get_predicate_cand cand P_xcomp
  and n_comp_bv = get_predicate_cand cand P_ncomp in
  let tf = function
    | Some true -> Bitv.set n_comp_bv blkid true
    | Some false -> Bitv.set x_comp_bv blkid true
    | None ->
        Bitv.set tp_bv blkid false;
        Bitv.set x_comp_bv blkid false
  in
  traverse_ib_and_match_cand ckind cand offset border first_smash tf ib

let static_analysis btl blk2id wl card =
  llog 2 "static_analysis over %d candidates\n" (Hashtbl.length candidates);
  Hashtbl.iter
    (fun ckind cand ->
      check_time ();
      initialize_static_predicates card cand;
      apply_over_function btl
        (tf_ibf_ib (static_predicates_for_cand ckind cand blk2id)))
    candidates

(** Predicates transfer functions (to be used with round-robin algorithm) *)

(** D_Safe transfer function
 sols.(0) should be x_d_safe and sols.(1) should be n_d_safe *)
let d_safe_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "D_Safe analyzing %d\n" (p2i pc);
  let x_d_safe =
    let xcomp = Bitv.get (get_predicate_cand cand P_xcomp) bitvi in
    if xcomp then xcomp (*else if List.length succs_list = 0 then false*)
    else
      List.for_all
        (fun succ ->
          let n_d_safe = Bitv.get sols.(1) (pget succ blk2id) in
          llog 3 "n_d_safe for succ %d is %b\n" (p2i succ) n_d_safe;
          n_d_safe)
        succs_list
  in
  llog 3 "x_d_safe is %b\n" x_d_safe;
  let n_d_safe =
    let ncomp = Bitv.get (get_predicate_cand cand P_ncomp) bitvi in
    if ncomp then ncomp
    else
      let transp = Bitv.get (get_predicate_cand cand P_tp) bitvi in
      llog 3 "transp is %b and x_d_safe is %b\n" transp x_d_safe;
      transp && x_d_safe
  in
  llog 3 "n_d_safe is %b\n" n_d_safe;
  [| x_d_safe; n_d_safe |]

(** U_Safe transfer function
 sols.(0) should be n_u_safe and sols.(1) should be x_u_safe *)
let u_safe_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "U_Safe analyzing %d\n" (p2i pc);
  let n_u_safe =
    if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = Bitv.get (get_predicate_cand cand P_xcomp) predi in
          let x_u_safe = Bitv.get sols.(1) predi in
          xcomp || x_u_safe)
        preds_list
  in
  llog 3 "n_u_safe is %b\n" n_u_safe;
  let x_u_safe =
    let transp = Bitv.get (get_predicate_cand cand P_tp) bitvi in
    let ncomp = Bitv.get (get_predicate_cand cand P_ncomp) bitvi in
    transp && (ncomp || n_u_safe)
  in
  llog 3 "x_u_safe is %b\n" x_u_safe;
  [| n_u_safe; x_u_safe |]

(** Delayed transfer function
 sols.(0) should be n_delayed and sols.(1) should be x_delayed *)
let delayed_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "Delayed analyzing %d\n" (p2i pc);
  let n_delayed =
    let n_earliest = Bitv.get (get_predicate_cand cand P_nearl) bitvi in
    if n_earliest then n_earliest
    else if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = Bitv.get (get_predicate_cand cand P_xcomp) predi in
          let x_delayed = Bitv.get sols.(1) predi in
          llog 3 "xcomp is %b and x_delayed is %b\n" xcomp x_delayed;
          (not xcomp) && x_delayed)
        preds_list
  in
  llog 3 "n_delayed is %b\n" n_delayed;
  let x_delayed =
    let x_earliest = Bitv.get (get_predicate_cand cand P_xearl) bitvi in
    if x_earliest then x_earliest
    else if not n_delayed then n_delayed
    else
      let ncomp = Bitv.get (get_predicate_cand cand P_ncomp) bitvi in
      not ncomp
  in
  llog 3 "x_delayed is %b\n" x_delayed;
  [| n_delayed; x_delayed |]

(** Isolated transfer function
 sols.(0) should be x_isolated and sols.(1) should be n_isolated *)
let isolated_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Isolated analyzing %d\n" (p2i pc);
  let x_isolated =
    List.for_all
      (fun succ ->
        let succi = pget succ blk2id in
        let n_earliest = Bitv.get (get_predicate_cand cand P_nearl) succi in
        if n_earliest then n_earliest
        else
          let ncomp = Bitv.get (get_predicate_cand cand P_ncomp) succi in
          if ncomp then not ncomp else Bitv.get sols.(1) succi)
      succs_list
  in
  llog 3 "x_isolated is %b\n" x_isolated;
  let n_isolated =
    if x_isolated then x_isolated
    else Bitv.get (get_predicate_cand cand P_xearl) bitvi
  in
  llog 3 "n_isolated is %b\n" n_isolated;
  [| x_isolated; n_isolated |]

(** Dataflow analysis part *)

(** Main dataflow function: a unidirectionnal round-robin worklist (in [wl])
 based dataflow algorithm taking a transfer function [tf] as parameter,
 and working on a single candidate [cand] at a time. The [predicates] parameter
 is an array containing the dataflow predicates to evaluate. *)
let round_robin btl tf wl blk2id card predicates cand =
  (* The worklist is made from CFG nodes *)
  let wl = ref wl
  and visited = Bitv.create card false
  (* The output will be a bitvector *)
  and is_fwd = is_fwd_predicate predicates.(0) in
  let sols =
    Array.map
      (fun predicate -> Bitv.create card (default_predicate_value predicate))
      predicates
  in
  (* Pick function depends on forward/backward analysis: on a renumbered code,
     for forward analysis, we select the max elt first,
     and for backward, the min *)
  let pick = if is_fwd then OrdIS.max_elt_opt else OrdIS.min_elt_opt in
  (* Try to converge on a fixpoint *)
  let rec fixpoint () =
    match pick !wl with
    | None -> ()
    | Some ipc ->
        llog 3 "fixpoint()\n";
        check_time ();
        let pc = i2p ipc in
        let bitvi = pget pc blk2id in
        wl := OrdIS.remove ipc !wl;
        let ibf = pget pc btl in
        let succs_list = ibf.binfo.successors
        and preds_list = ibf.binfo.predecessors in
        let alist = if is_fwd then preds_list else succs_list in
        (* Apply the transfer function here *)
        let old_outs = Array.map (fun sol -> Bitv.get sol bitvi) sols in
        let outs = tf blk2id alist cand pc bitvi sols in
        if
          Array.exists2 (fun a b -> a != b) outs old_outs
          || not (Bitv.get visited bitvi)
        then (
          llog 3 "update!\n";
          Bitv.set visited bitvi true;
          let nlist = if is_fwd then succs_list else preds_list in
          Array.iteri
            (fun i out ->
              llog 3 "set i=%d out=%b\n" i out;
              Bitv.set sols.(i) bitvi out)
            outs;
          wl := OrdIS.union !wl (plist2IS nlist));
        fixpoint ()
  in
  fixpoint ();
  sols

(** Computation of predicates based on dataflow equations *)

let compute_earliestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let n_earliest =
        let n_d_safe = Bitv.get (get_predicate_cand cand P_nds) bitvi in
        if not n_d_safe then n_d_safe
        else
          let preds = (pget pc btl).binfo.predecessors in
          List.for_all
            (fun pred ->
              let predi = pget pred blk2id in
              let x_d_safe =
                Bitv.get (get_predicate_cand cand P_xds) predi
              in
              let x_u_safe =
                Bitv.get (get_predicate_cand cand P_xus) predi
              in
              not (x_d_safe || x_u_safe))
            preds
      in
      if n_earliest then
        Bitv.set (get_predicate_cand cand P_nearl) bitvi n_earliest;
      let x_earliest =
        let x_d_safe = Bitv.get (get_predicate_cand cand P_xds) bitvi in
        let transp = Bitv.get (get_predicate_cand cand P_tp) bitvi in
        x_d_safe && not transp
      in
      if x_earliest then
        Bitv.set (get_predicate_cand cand P_xearl) bitvi x_earliest)
    wl

let compute_latestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let n_latest =
        let n_delayed = Bitv.get (get_predicate_cand cand P_ndelay) bitvi in
        if not n_delayed then n_delayed
        else
          let ncomp = Bitv.get (get_predicate_cand cand P_ncomp) bitvi in
          n_delayed && ncomp
      in
      if n_latest then
        Bitv.set (get_predicate_cand cand P_nlat) bitvi n_latest;
      let x_latest =
        let x_delayed = Bitv.get (get_predicate_cand cand P_xdelay) bitvi in
        if not x_delayed then x_delayed
        else
          let xcomp = Bitv.get (get_predicate_cand cand P_xcomp) bitvi in
          if xcomp then xcomp
          else
            let succs = (pget pc btl).binfo.successors in
            List.exists
              (fun succ ->
                let n_delayed =
                  Bitv.get
                    (get_predicate_cand cand P_ndelay)
                    (pget succ blk2id)
                in
                not n_delayed)
              succs
      in
      if x_latest then
        Bitv.set (get_predicate_cand cand P_xlat) bitvi x_latest)
    wl

(** Computation of insertion points:
 - Non trapping operations:
      Insert(n) = Latest(n) /\ not Isolated(n)
 - Trapping operations (and loads): custom algorithm (explained below) *)

(** Set insertion and replacement points in the candidate record *)
let set_lcm_targets cand n_insert_bv x_insert_bv n_replace_bv x_replace_bv =
  set_predicate_cand cand n_insert_bv P_nins;
  set_predicate_cand cand x_insert_bv P_xins;
  set_predicate_cand cand n_replace_bv P_nrep;
  set_predicate_cand cand x_replace_bv P_xrep

let compute_lcm_targets_notrap cand =
  let n_latest_bv = get_predicate_cand cand P_nlat
  and x_latest_bv = get_predicate_cand cand P_xlat
  and n_isolated_bv = get_predicate_cand cand P_nisol
  and x_isolated_bv = get_predicate_cand cand P_xisol
  and n_comp_bv = get_predicate_cand cand P_ncomp
  and x_comp_bv = get_predicate_cand cand P_xcomp in
  let n_insert_bv = Bitv.bw_and n_latest_bv (Bitv.bw_not n_isolated_bv)
  and x_insert_bv = Bitv.bw_and x_latest_bv (Bitv.bw_not x_isolated_bv)
  and n_replace_bv =
    Bitv.bw_and n_comp_bv (Bitv.bw_not (Bitv.bw_and n_latest_bv n_isolated_bv))
  and x_replace_bv =
    Bitv.bw_and x_comp_bv (Bitv.bw_not (Bitv.bw_and x_latest_bv x_isolated_bv))
  in
  set_lcm_targets cand n_insert_bv x_insert_bv n_replace_bv x_replace_bv

let compute_lcm_targets_trap btl entry blk2id card cand =
  llog 2 "compute_lcm_targets_load\n";
  List.iter (fun (_, ibf) -> ibf.binfo.visited <- false) (PTree.elements btl);
  let transp_bv = get_predicate_cand cand P_tp
  and n_comp_bv = get_predicate_cand cand P_ncomp
  and x_comp_bv = get_predicate_cand cand P_xcomp
  and n_u_safe_bv = get_predicate_cand cand P_nus
  and n_insert_bv = Bitv.create card false
  and x_insert_bv = Bitv.create card false
  and n_replace_bv = Bitv.create card false
  and x_replace_bv = Bitv.create card false in
  let get_ins_rep_bvs b =
    if b then (n_insert_bv, n_replace_bv) else (x_insert_bv, x_replace_bv)
  and pot_replace = ref OrdIS.empty in
  let find_ir_points_to target =
    let ptarget = i2p target in
    llog 2 "find_ir_points_to %d \n" target;
    OrdIS.filter
      (fun ipc ->
        llog 2 "filter function with ipc %d\n" ipc;
        let visited = ref OrdIS.empty in
        let rec reachable_from isfst = function
          | [] -> false
          | s :: l ->
              let si = p2i s in
              llog 2 "reachable_from %b %d\n" isfst si;
              let seen = OrdIS.mem si !visited in
              if (not isfst) && s = ptarget then true
              else if seen then reachable_from false l
              else (
                visited := OrdIS.add si !visited;
                llog 2 "else reach\n";
                let transp = Bitv.get transp_bv (pget s blk2id) in
                if (not isfst) && (OrdIS.mem si cand.lhs_s || not transp) then
                  reachable_from false l
                else
                  let succs = (pget s btl).binfo.successors in
                  reachable_from false (succs @ l))
        in
        let res = reachable_from true [ i2p ipc ] in
        llog 2 "res is %b\n" res;
        res)
      cand.lhs_s
  in
  let rec visit_code_fwd pc =
    llog 2 "TT node is %d\n" (p2i pc);
    let ibf = pget pc btl in
    if ibf.binfo.visited then ()
    else (
      llog 2 "TT not visited\n";
      ibf.binfo.visited <- true;
      let bitvi = pget pc blk2id in
      let ncomp = Bitv.get n_comp_bv bitvi
      and n_u_safe = Bitv.get n_u_safe_bv bitvi in
      if ncomp && n_u_safe then pot_replace := OrdIS.add (p2i pc) !pot_replace;
      List.iter (fun s -> visit_code_fwd s) ibf.binfo.successors)
  in
  visit_code_fwd entry;
  llog 2 "will compute ir_points...\n";
  OrdIS.iter
    (fun pot_rep ->
      llog 2 "for pot rep %d\n" pot_rep;
      let ir_points = find_ir_points_to pot_rep in
      (if OrdIS.cardinal ir_points > 0 then
       let bitvi = pget (i2p pot_rep) blk2id in
       Bitv.set n_replace_bv bitvi true);
      OrdIS.iter
        (fun irpt ->
          let bitvi = pget (i2p irpt) blk2id in
          let xcomp = Bitv.get x_comp_bv bitvi in
          let insert_bv, replace_bv = get_ins_rep_bvs (not xcomp) in
          Bitv.set insert_bv bitvi true;
          Bitv.set replace_bv bitvi true)
        ir_points)
    !pot_replace;
  if
    false
    && Bitv.all_zeros
         (Bitv.bw_and
            (Bitv.bw_not (Bitv.bw_or n_insert_bv x_insert_bv))
            (Bitv.bw_or n_replace_bv x_replace_bv))
  then
    let false_bv = Bitv.create card false in
    set_lcm_targets cand false_bv false_bv false_bv false_bv
  else set_lcm_targets cand n_insert_bv x_insert_bv n_replace_bv x_replace_bv

(** Main dataflow analysis *)
let dataflow_analysis btl entry blk2id id2blk wl card =
  Hashtbl.iter
    (fun ckind cand ->
      llog 2 "dataflow_analysis for candidate";
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckind, cand);
      let dsafe_preds = [| P_xds; P_nds |] in
      let dsafe_sols =
        round_robin btl d_safe_tf wl blk2id card dsafe_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand dsafe_sols.(i) p)
        dsafe_preds;

      let usafe_preds = [| P_nus; P_xus |] in
      let usafe_sols =
        round_robin btl u_safe_tf wl blk2id card usafe_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand usafe_sols.(i) p)
        usafe_preds;

      compute_earliestness btl blk2id wl cand;

      let delayed_preds = [| P_ndelay; P_xdelay |] in
      let delayed_sols =
        round_robin btl delayed_tf wl blk2id card delayed_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand delayed_sols.(i) p)
        delayed_preds;

      compute_latestness btl blk2id wl cand;

      let isolated_preds = [| P_xisol; P_nisol |] in
      let isolated_sols =
        round_robin btl isolated_tf wl blk2id card isolated_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand isolated_sols.(i) p)
        isolated_preds;

      if not (is_trapping_cand ckind) then compute_lcm_targets_notrap cand
      else compute_lcm_targets_trap btl entry blk2id card cand)
    candidates

(** Rewriting part (modifying the CFG once analysis is done) *)

(** Insert [inst] in [ib] at [offset_target], using [offset] as iterator *)
let rec insert_node inst offset offset_target ib =
  offset := !offset + 1;
  llog 2 "insert_node_tf: new offset is %d, offset_target is %d and inst is "
    !offset offset_target;
  if log_lvl >= 2 then print_btl_inst stderr ib;
  llog 2 "\n";
  if !offset = offset_target then Bseq (inst, ib)
  else
    match ib with
    | Bseq (ib1, ib2) ->
        let ib1' = insert_node inst offset offset_target ib1
        and ib2' = insert_node inst offset offset_target ib2 in
        Bseq (ib1', ib2')
    | _ -> ib

(** Replace the occurence of [ckind] at [offset_target] in [ib] by a move of
 the content in [vaux], using [offset] as iterator *)
let rec replace_original_occurence offset offset_target ckind vaux ib =
  offset := !offset + 1;
  let ok_replace = !offset = offset_target in
  match ib with
  | Bop (op, args, dst, _) ->
      if match_op_cand op args ckind && dst != vaux && ok_replace then
        Bop (Omove, [ vaux ], dst, def_iinfo ())
      else ib
  | Bload (trap, chk, addr, args, dst, _) ->
      if match_load_cand trap chk addr args ckind && dst != vaux && ok_replace
      then Bop (Omove, [ vaux ], dst, def_iinfo ())
      else ib
  | Bseq (ib1, ib2) ->
      let ib1' = replace_original_occurence offset offset_target ckind vaux ib1
      and ib2' =
        replace_original_occurence offset offset_target ckind vaux ib2
      in
      Bseq (ib1', ib2')
  | _ -> ib

(** Compute the insertion point for a given basic-block and candidate *)
let compute_insertion_point ckind cand ib is_entry =
  let offset = ref 0
  and border = ref 0
  and first_smash = ref 0
  and insertion_point_N = ref 0
  and insertion_point_X = ref 0 in
  let tf = function
    | Some true -> if !insertion_point_N = 0 then insertion_point_N := !offset
    | Some false -> insertion_point_X := !offset
    | None -> ()
  in
  traverse_ib_and_match_cand ckind cand offset border first_smash tf ib;
  if !insertion_point_N = 0 then
    if !first_smash > 0 then insertion_point_N := !first_smash
    else insertion_point_N := !offset;
  if !insertion_point_X = 0 then
    if !border != 0 then insertion_point_X := !border + 1
    else insertion_point_X := !offset;
  if is_entry then !insertion_point_N else !insertion_point_X

(** Translate a virtual candidate to a concrete BTL instruction *)
let build_inst_from_ckind vaux = function
  | CMop (_, op, args) -> Bop (op, args, vaux, def_iinfo ())
  | CMload (trap, chk, addr, args) ->
      Bload (trap, chk, addr, args, vaux, def_iinfo ())
  | _ -> failwith "TODO: not yet supported"

(** Applies code motion using the information in [insert_pred] and
 [replace_pred] *)
let code_motion_gen btl id2blk ckind cand vaux insert_pred replace_pred is_entry
    =
  let commit_new_block blk_target ib ibf =
    let ibf' = mk_ibinfo ib ibf.binfo in
    (* Commit modification to the code *)
    btl := PTree.set blk_target ibf' !btl
  in
  Bitv.iteri
    (fun i insert ->
      let replace = Bitv.get replace_pred i in
      if insert || replace then (
        let blk_target = IM.find i id2blk in
        let ibf = pget blk_target !btl in
        let ib = ref ibf.entry in
        let insertion_point =
          ref (compute_insertion_point ckind cand !ib is_entry)
        and offset = ref 0 in
        if insert then (
          stat_entry_ckind is_entry ckind true;
          offset := 0;
          llog 2
            "code_motion_gen: i is %d, blk_target is %d, insertion_point is %d\n"
            i (p2i blk_target) !insertion_point;
          let inst = build_inst_from_ckind vaux ckind in
          ib := insert_node inst offset !insertion_point !ib;
          insertion_point := !insertion_point + 2);
        if replace then (
          stat_entry_ckind is_entry ckind false;
          offset := 0;
          ib :=
            replace_original_occurence offset !insertion_point ckind vaux !ib);
        commit_new_block blk_target !ib ibf))
    insert_pred

(** Code motion transformation for a given candidate *)
let code_motion btl id2blk ckind cand =
  let n_insert = get_predicate_cand cand P_nins
  and x_insert = get_predicate_cand cand P_xins
  and n_replace = get_predicate_cand cand P_nrep
  and x_replace = get_predicate_cand cand P_xrep in
  let ok_insert = not (Bitv.all_zeros n_insert && Bitv.all_zeros x_insert) in
  if ok_insert then (
    let vaux = r2pi () in
    cand.vaux <- Some vaux;
    llog 2 "code_motion_gen() for n_insert\n";
    code_motion_gen btl id2blk ckind cand vaux n_insert n_replace true;
    llog 2 "code_motion_gen() for x_insert\n";
    code_motion_gen btl id2blk ckind cand vaux x_insert x_replace false)

(** Apply the transformation based on previous analysis *)
let rewrite_graph btl id2blk =
  let btl_optim = ref btl in
  (*and new_entry = ref f.fn_entrypoint*)
  Hashtbl.iter
    (fun ckind cand ->
      llog 2 "applying for candidate ";
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckind, cand);
      llog 2 "\n";
      code_motion btl_optim id2blk ckind cand)
    candidates;
  !btl_optim

(** Invariant construction part *)

let build_candidate_rsv = function
  | CMop (_, op, _) -> Rop op
  | CMload (trap, chk, addr, _) -> Rload (trap, chk, addr)
  | _ -> failwith "TODO: not yet supported"

(** Build a liveness bitvector for an auxiliary variable [vaux] *)
let liveness_pred_for_vaux btl card vaux blk2id =
  let live_bv = Bitv.create card false in
  apply_over_function btl (fun n ibf ->
      let bitvi = pget n blk2id in
      let is_live = Regset.mem vaux ibf.binfo.input_regs in
      Bitv.set live_bv bitvi is_live);
  live_bv

(** Build all the needed invariants for LCM *)
let build_invariants btl entry card blk2id id2blk =
  let gm = ref PTree.empty in
  Hashtbl.iter
    (fun ckind cand ->
      llog 2 "invariants for candidate ";
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckind, cand);
      llog 2 "\n";
      match cand.vaux with
      | Some vaux ->
          let n_insert = get_predicate_cand cand P_nins
          and n_replace = get_predicate_cand cand P_nrep
          (*and ncomp = get_predicate_cand cand P_ncomp*)
          and n_isolated = get_predicate_cand cand P_nisol
          and n_delayed = get_predicate_cand cand P_ndelay
          (*and n_u_safe = get_predicate_cand cand P_nus*)
          and vlive = liveness_pred_for_vaux btl card vaux blk2id in
          let n_not_delayed_nor_isolated =
            Bitv.bw_and (Bitv.bw_not n_isolated) (Bitv.bw_not n_delayed)
          (*and x_not_delayed_nor_isolated =*)
          (*Bitv.bw_and (Bitv.bw_not x_isolated) (Bitv.bw_not x_delayed)*)
          and n_replace_and_not_insert =
            Bitv.bw_and n_replace (Bitv.bw_not n_insert)
            (*and x_replace_and_not_insert =*)
            (*Bitv.bw_and x_replace (Bitv.bw_not x_insert)*)
          in
          let preserv_pts_op =
            (*Bitv.bw_or*)
            Bitv.bw_or n_replace_and_not_insert n_not_delayed_nor_isolated
            (*(Bitv.bw_or x_replace_and_not_insert x_not_delayed_nor_isolated)*)
          in
          let preserv_pts =
            if is_trapping_cand ckind then Bitv.bw_and vlive preserv_pts_op
              (*Bitv.bw_and preservation_points (Bitv.bw_or ncomp n_u_safe)*)
            else preserv_pts_op
          in
          Bitv.iteri_true
            (fun i ->
              let blk_target = IM.find i id2blk in
              if not (P.( = ) blk_target entry) then
                let lir =
                  List.map
                    (fun arg -> mk_ir true arg)
                    (extract_candidate_args ckind)
                in
                let iv = Iop (build_candidate_rsv ckind, lir) in
                gm := add_aseq_in_gm blk_target !gm vaux iv Gluing)
            preserv_pts
      | None -> ())
    candidates;
  !gm

(** Main part *)

(** This function builds two mappings from block ids to bitvector ids
 and its reverse, to facilitate bitvector manipulation *)
let identify_blocks btl =
  let last_id = ref 0 in
  let blk2id =
    List.fold_left
      (fun pm (n, ibf) ->
        let pm' = PTree.set n !last_id pm in
        last_id := !last_id + 1;
        pm')
      PTree.empty (PTree.elements btl)
  in
  let id2blk = PTree.fold (fun pm k v -> IM.add v k pm) blk2id IM.empty in
  (blk2id, id2blk)

let initialize () =
  is_SR := false;
  Hashtbl.clear candidates;
  tstart := Unix.gettimeofday ();
  tcounter := 0;
  ok_trap := !Clflags.option_flct_trap;
  tlimit := !Clflags.option_flct_tlimit;
  nlimit := !Clflags.option_flct_nlimit;
  reset_stats ()

let prepare_data btl entry =
  llog 1 "detect_constants...\n";
  apply_over_function btl (tf_ibf_ib detect_constants);
  llog 1 "detect_candidates...\n";
  apply_over_function btl (tf_ibf_ib detect_candidates);
  filter_candidates ();
  llog 1 "compute elts and surrounding blocks\n";
  let elts = PTree.elements btl in
  compute_surrounding_blocks btl entry;
  llog 1 "identify_blocks...\n";
  let blk2id, id2blk = identify_blocks btl in
  llog 1 "making elts map...\n";
  let keys = List.map (fun t -> fst t) elts in
  llog 1 "making worklist...\n";
  let wl = plist2IS keys in
  llog 1 "making cardinal...\n";
  let card = OrdIS.cardinal wl in
  (elts, blk2id, id2blk, wl, card)

let lazy_optim btl entry elts blk2id id2blk wl card =
  llog 1 "Start static_analysis...\n";
  static_analysis btl blk2id wl card;
  llog 1 "Start dataflow_analysis...\n";
  dataflow_analysis btl entry blk2id id2blk wl card;
  (*debug_flag:=true;*)
  find_last_node elts;
  find_last_reg_btl elts;
  llog 1 "Start rewrite_graph...\n";
  rewrite_graph btl id2blk

(** Launch according to cli args *)
let lazy_code_oracle btl entry =
  initialize ();
  llog 1 "Start Lazy Code Oracle...\n";
  let elts, blk2id, id2blk, wl, card = prepare_data btl entry in
  let btl_optim, ok_lazy_optim =
    try
      let btl' = lazy_optim btl entry elts blk2id id2blk wl card in
      (btl', true)
    with TimeLimitReached ->
      llog 1 "TimeLimitReached exception! LCM aborted!\n";
      (btl, false)
  in
  llog 1 "Start build_invariants...\n";
  let need_dce = update_liveness_btl btl_optim in
  let btl_dce =
    if need_dce then btl_simple_dead_code_elimination btl_optim else btl_optim
  in
  let gm_seq =
    if ok_lazy_optim then build_invariants btl_dce entry card blk2id id2blk
    else PTree.empty
  in
  let gm_full = build_liveness_invariants (PTree.elements btl_dce) gm_seq in

  (*
  let open DebugPrint in
  debug_flag := true;
  if btl != btl_dce then (
    print_predicates wl blk2id;
    debug "entry is %d\n" (p2i entry);
    llog 2 "btl orig code\n";
    print_btl_code stderr btl;
    llog 2 "trans code (lazy_optim + simple dce)\n";
    print_btl_code stderr btl_dce;
    print_gluemap gm_full);
  debug_flag := false;
     *)
  stat_lct_exec_time := Unix.gettimeofday () -. !tstart;
  if save_stats then write_stats ();
  if log_lvl >= 1 then
    eprintf "Stats: %a%a" fprint_stats_header () fprint_stats ();
  llog 1 "End Lazy Code Oracle...\n";
  (btl_dce, gm_full)
