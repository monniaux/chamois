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
open HashedSet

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

(** Detection, construction and insertion of candidates *)

let build_op_ckey trap op args dst sr_pattern =
  if is_sr_candidate_op op args dst sr_pattern then (
    sr_pattern := SRcons (op, args, dst, !sr_pattern);
    CSR !sr_pattern)
  else (
    sr_pattern := SRnil;
    (match trap with
    | TRAP -> stat_incr stat_nb_cand_trap
    | NOTRAP -> stat_incr stat_nb_cand_notrap);
    CCM (CMop (trap, op, args)))

let build_load_ckey trap chk addr args =
  stat_incr stat_nb_cand_trap;
  CCM (CMload (trap, chk, addr, args))

let insert_cand ckey pc memdep =
  let insert_cand_aux target_ckey =
    let ipc = p2i pc in
    match Hashtbl.find_opt candidates target_ckey with
    | None -> Hashtbl.add candidates ckey (mk_cand ipc memdep)
    | Some old_cand ->
        Hashtbl.remove candidates target_ckey;
        Hashtbl.add candidates ckey old_cand;
        old_cand.lhs_s <- OrdIS.add ipc old_cand.lhs_s
  in
  match ckey with
  | CCM ccm -> insert_cand_aux ckey
  | CSR (SRcons (_, _, _, csr)) -> insert_cand_aux (CSR csr)
  | CSR SRnil -> failwith "insert_cand: found CSR SRnil key"

(** Detect constants *)

let detect_constants elts =
  let ps = ref PSet.empty in
  let detect_constants_aux oop dst =
    if PSet.contains !ps dst then Hashtbl.remove constants dst
    else
      match oop with
      | Some op ->
          ps := PSet.add dst !ps;
          if is_constant_op op then Hashtbl.add constants dst op
      | None -> ()
  in
  let rec detect_constants_rec pc = function
    | Bop (op, _, dst, _) -> detect_constants_aux (Some op) dst
    | Bload (_, _, _, _, dst, _) | BF (Bcall (_, _, _, dst, _), _) ->
        detect_constants_aux None dst
    | BF (Bbuiltin (_, _, bdst, _), _) ->
        List.iter (detect_constants_aux None) (AST.params_of_builtin_res bdst)
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        detect_constants_rec pc ib1;
        detect_constants_rec pc ib2
    | _ -> ()
  in
  List.iter (fun (n, ibf) -> tf_ibf_ib detect_constants_rec n ibf) elts

(** Detect candidates (transfer function to be used with apply_over_function) *)
let detect_candidates pc ibf =
  let sr_pattern = ref SRnil in
  let rec detect_candidates_rec pc = function
    | Bop (op, args, dst, _) ->
        let is_trap = is_trapping_op op in
        if candidate_op_filter op && ((is_trap && !ok_trap) || not is_trap) then
          let trap = if is_trap then TRAP else NOTRAP in
          let ckey = build_op_ckey trap op args dst sr_pattern in
          insert_cand ckey pc (op_depends_on_memory op)
    | Bload (trap, chk, addr, args, dst, _) ->
        if !ok_trap then
          let ckey = build_load_ckey trap chk addr args in
          insert_cand ckey pc true
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        detect_candidates_rec pc ib1;
        detect_candidates_rec pc ib2
    | _ -> ()
  in
  tf_ibf_ib detect_candidates_rec pc ibf

(** Extraction and match functions for candidates *)

let filter_candidates () =
  let clen = Hashtbl.length candidates in
  Printf.eprintf "CLEN IS %d\n" clen;
  flush stderr;
  if !nlimit != 0 && clen > !nlimit then (
    let counter = ref 0 and opweights = OpWeights.get_opweights () in
    let larray =
      Hashtbl.fold
        (fun k v a ->
          a.(!counter) <-
            (match k with
            | CCM (CMop (_, op, args)) ->
                (opweights.latency_of_op op (List.length args), Some k)
            | CCM (CMload (trap, chk, addr, args)) ->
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

let match_op_ckey op args = function
  | CCM (CMop (_, op', args')) -> op = op' && args = args'
  | CSR (SRcons (op', args', _, csr)) -> op = op' && args = args'
  | _ -> false

let match_load_ckey trap chk addr args = function
  | CCM (CMload (trap', chk', addr', args')) ->
      trap = trap' && chk = chk' && addr = addr' && args = args'
  | _ -> false

let rec match_injuring_inst op args dst = function
  | CSR (SRcons (_, args', _, SRnil)) -> (
      let r = List.find (fun b -> is_constant_reg b |> not) args' in
      match op with
      | Oaddlimm l ->
          if List.hd args = r && r = dst then
            Some (Camlcoq.camlint64_of_coqint l)
          else None
      | Oaddl ->
          let a1 = List.nth args 0 and a2 = List.nth args 1 in
          let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
          if (not is_c1) && not is_c2 then None
          else
            let ax, ac = if is_c1 then (a2, a1) else (a1, a2) in
            if ax = r && r = dst then Some (get_const_from_reg ac) else None
      | _ -> None)
  | CSR (SRcons (_, _, _, csr)) -> match_injuring_inst op args dst (CSR csr)
  | _ -> None

(** Static analysis part *)

let initialize_static_predicates card ckey cand =
  let transp = Bitv.create card (default_predicate_value P_transp)
  and ncomp = Bitv.create card (default_predicate_value P_ncomp)
  and xcomp = Bitv.create card (default_predicate_value P_xcomp)
  and nearliest = Bitv.create card (default_predicate_value P_nearliest)
  and x_earliest = Bitv.create card (default_predicate_value P_xearliest)
  and nlatest = Bitv.create card (default_predicate_value P_nlatest)
  and xlatest = Bitv.create card (default_predicate_value P_xlatest) in
  set_predicate_cand cand transp P_transp;
  set_predicate_cand cand ncomp P_ncomp;
  set_predicate_cand cand xcomp P_xcomp;
  set_predicate_cand cand nearliest P_nearliest;
  set_predicate_cand cand x_earliest P_xearliest;
  set_predicate_cand cand nlatest P_nlatest;
  set_predicate_cand cand xlatest P_xlatest;
  if is_sr_ckey ckey then
    let injured = Bitv.create card (default_predicate_value P_injured) in
    set_predicate_cand cand injured P_injured

type bb_tf_event_t = E_matchN | E_matchX | E_smash | E_injure | E_end

(** TODO 
 * This function is parametrized with a transfer function [tf],
 to apply when encountering the candidate ([ckey], [cand]) in the block [ib].
 It updates 3 pointers:
 - [offset]: is equal to the number of BTL instruction at the end
 - [border]: indicates the point separating the entry part from the exit part
 - [first_smash]: contains the offset of the first instruction smashing the
   candidate dependencies *)

(* TODO modify this to be far more adaptative in order to support LSR,
 * ie, we want to have a more flexible tf, and less reference parameters... *)
let bb_analysis ckey cand tf ib =
  let offset = ref 0 and border = ref 0 and first_smash = ref 0 in
  let inc_offset () = offset := !offset + 1
  and cargs = extract_ckey_args ckey in
  let is_smashing dst w_mem =
    (cand.memdep && w_mem) || List.exists (P.( = ) dst) cargs
  and update_smashing e =
    border := !offset;
    if !first_smash = 0 then first_smash := !offset;
    tf !offset !border !first_smash e
  in
  let apply_tf () =
    if !offset <= !first_smash || !border = 0 then
      tf !offset !border !first_smash E_matchN
    else if !border != 0 && !offset > !border then
      tf !offset !border !first_smash E_matchX
  in
  let rec find_exit_part_border ib =
    inc_offset ();
    match ib with
    | Bop (op, args, dst, _) ->
        if is_smashing dst false then
          if is_sr_ckey ckey && is_injuring_op op args cargs then
            update_smashing E_injure
          else update_smashing E_smash;
        if match_op_ckey op args ckey then apply_tf ()
    | Bload (trap, chk, addr, args, dst, _) ->
        if is_smashing dst false then update_smashing E_smash;
        if match_load_ckey trap chk addr args ckey then apply_tf ()
    | Bstore (_, _, _, _, _) -> if cand.memdep then update_smashing E_smash
    | BF (Bcall (_, _, _, dst, _), _) ->
        if is_smashing dst true then update_smashing E_smash
    | BF (Bbuiltin (_, _, bdst, _), _) ->
        if
          cand.memdep
          || List.exists
               (fun dst -> is_smashing dst false)
               (AST.params_of_builtin_res bdst)
        then update_smashing E_smash
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        find_exit_part_border ib1;
        find_exit_part_border ib2
    | _ -> ()
  in
  find_exit_part_border ib;
  tf !offset !border !first_smash E_end

let static_predicates_for_cand ckey cand blk2id pc ib =
  let blkid = pget pc blk2id
  and transp_bv = get_predicate_cand cand P_transp
  and xcomp_bv = get_predicate_cand cand P_xcomp
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and injured_bv = cand.state.injured in
  let tf _ _ _ = function
    | E_matchN -> Bitv.set ncomp_bv blkid true
    | E_matchX -> Bitv.set xcomp_bv blkid true
    | E_smash ->
        Bitv.set transp_bv blkid false;
        Bitv.set xcomp_bv blkid false
    | E_injure ->
        Bitv.set xcomp_bv blkid false;
        Bitv.set (get_some injured_bv) blkid true
    | E_end -> ()
  in
  bb_analysis ckey cand tf ib

let static_analysis btl blk2id wl card =
  llog 2 "static_analysis over %d candidates\n" (Hashtbl.length candidates);
  Hashtbl.iter
    (fun ckey cand ->
      check_time ();
      initialize_static_predicates card ckey cand;
      apply_over_function btl
        (tf_ibf_ib (static_predicates_for_cand ckey cand blk2id)))
    candidates

(** Predicates transfer functions (to be used with round-robin algorithm) *)

(** D_Safe transfer function
 sols.(0) should be xdsafe and sols.(1) should be ndsafe *)
let d_safe_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "D_Safe analyzing %d\n" (p2i pc);
  let xdsafe =
    let xcomp = get_predicate_value cand bitvi P_xcomp in
    if xcomp then xcomp (*else if List.length succs_list = 0 then false*)
    else
      List.for_all
        (fun succ ->
          let ndsafe = Bitv.get sols.(1) (pget succ blk2id) in
          llog 3 "ndsafe for succ %d is %b\n" (p2i succ) ndsafe;
          ndsafe)
        succs_list
  in
  llog 3 "xdsafe is %b\n" xdsafe;
  let ndsafe =
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    if ncomp then ncomp
    else
      let transp = get_predicate_value cand bitvi P_transp in
      llog 3 "transp is %b and xdsafe is %b\n" transp xdsafe;
      transp && xdsafe
  in
  llog 3 "ndsafe is %b\n" ndsafe;
  [| xdsafe; ndsafe |]

(** U_Safe transfer function
 sols.(0) should be nusafe and sols.(1) should be xusafe *)
let u_safe_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "U_Safe analyzing %d\n" (p2i pc);
  let nusafe =
    if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xusafe = Bitv.get sols.(1) predi in
          xcomp || xusafe)
        preds_list
  in
  llog 3 "nusafe is %b\n" nusafe;
  let xusafe =
    let transp = get_predicate_value cand bitvi P_transp in
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    transp && (ncomp || nusafe)
  in
  llog 3 "xusafe is %b\n" xusafe;
  [| nusafe; xusafe |]

(** Delayed transfer function
 sols.(0) should be ndelayed and sols.(1) should be xdelayed *)
let delayed_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "Delayed analyzing %d\n" (p2i pc);
  let ndelayed =
    let nearliest = get_predicate_value cand bitvi P_nearliest in
    if nearliest then nearliest
    else if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xdelayed = Bitv.get sols.(1) predi in
          llog 3 "xcomp is %b and xdelayed is %b\n" xcomp xdelayed;
          (not xcomp) && xdelayed)
        preds_list
  in
  llog 3 "ndelayed is %b\n" ndelayed;
  let xdelayed =
    let x_earliest = get_predicate_value cand bitvi P_xearliest in
    if x_earliest then x_earliest
    else if not ndelayed then ndelayed
    else
      let ncomp = get_predicate_value cand bitvi P_ncomp in
      not ncomp
  in
  llog 3 "xdelayed is %b\n" xdelayed;
  [| ndelayed; xdelayed |]

(** Isolated transfer function
 sols.(0) should be xisolated and sols.(1) should be nisolated *)
let isolated_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Isolated analyzing %d\n" (p2i pc);
  let xisolated =
    List.for_all
      (fun succ ->
        let succi = pget succ blk2id in
        let nearliest = get_predicate_value cand succi P_nearliest in
        if nearliest then nearliest
        else
          let ncomp = get_predicate_value cand succi P_ncomp in
          if ncomp then not ncomp else Bitv.get sols.(1) succi)
      succs_list
  in
  llog 3 "xisolated is %b\n" xisolated;
  let nisolated =
    if xisolated then xisolated else get_predicate_value cand bitvi P_xearliest
  in
  llog 3 "nisolated is %b\n" nisolated;
  [| xisolated; nisolated |]

(** Critical transfer function
 sols.(0) should be xcritical and sols.(1) should be ncritical *)
let critical_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Critical analyzing %d\n" (p2i pc);
  let xcritical =
    (not (get_predicate_value cand bitvi P_xcomp))
    && List.exists
         (fun succ ->
           let succi = pget succ blk2id in
           Bitv.get sols.(1) succi)
         succs_list
  in
  llog 3 "xcritical is %b\n" xcritical;
  let ncritical =
    let transp =
      get_predicate_value cand bitvi P_transp
      && not (get_predicate_value cand bitvi P_injured)
    in
    (not (get_predicate_value cand bitvi P_ncomp)) && ((not transp) || xcritical)
  in
  llog 3 "ncritical is %b\n" ncritical;
  [| xcritical; ncritical |]

(** Subst-Crit transfer function
 sols.(0) should be nsubstcrit and sols.(1) should be xsubstcrit *)
let substcrit_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "Subst-crit analyzing %d\n" (p2i pc);
  let nsubstcrit =
    let ncritinsert = get_predicate_value cand bitvi P_ncritinsert in
    if ncritinsert then ncritinsert
    else
      List.exists
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xsubstcrit = Bitv.get sols.(1) predi in
          llog 3 "xcomp is %b and xsubstcrit is %b\n" xcomp xsubstcrit;
          (not xcomp) && xsubstcrit)
        preds_list
  in
  llog 3 "nsubstcrit is %b\n" nsubstcrit;
  let xsubstcrit =
    let xcritinsert = get_predicate_value cand bitvi P_xcritinsert in
    if xcritinsert then xcritinsert
    else if not nsubstcrit then nsubstcrit
    else
      let ncomp = get_predicate_value cand bitvi P_ncomp in
      not ncomp
  in
  llog 3 "xsubstcrit is %b\n" xsubstcrit;
  [| nsubstcrit; xsubstcrit |]

(** Update transfer function
 sols.(0) should be xupdate and sols.(1) should be nupdate *)
let update_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Update analyzing %d\n" (p2i pc);
  let xupdate =
    let xcomp = get_predicate_value cand bitvi P_xcomp in
    if xcomp then xcomp
    else
      List.exists
        (fun succ ->
          let succi = pget succ blk2id in
          let ninsert = get_predicate_value cand succi P_ninsert in
          let nupdate = Bitv.get sols.(1) succi in
          llog 3 "ninsert is %b and nupdate is %b\n" ninsert nupdate;
          (not ninsert) && nupdate)
        succs_list
  in
  llog 3 "xupdate is %b\n" xupdate;
  let nupdate =
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    if ncomp then ncomp
    else
      let xinsert = get_predicate_value cand bitvi P_xinsert in
      if xinsert then not xinsert else xupdate
  in
  llog 3 "nupdate is %b\n" nupdate;
  [| xupdate; nupdate |]

let update_tf' blk2id succs_list cand pc bitvi sols =
  let ncomp = get_predicate_value cand bitvi P_ncomp
  and xcomp = get_predicate_value cand bitvi P_xcomp in
  let update =
    if ncomp || xcomp then true
    else
      List.exists
        (fun succ ->
          let succi = pget succ blk2id in
          let ninsert = get_predicate_value cand succi P_ninsert in
          let xinsert = get_predicate_value cand succi P_xinsert in
          let update = Bitv.get sols.(0) succi in
          (not ninsert) && (not xinsert) && update)
        succs_list
  in
  [| update |]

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
      let nearliest =
        let ndsafe = get_predicate_value cand bitvi P_ndsafe in
        if not ndsafe then ndsafe
        else
          let preds = (pget pc btl).binfo.predecessors in
          List.for_all
            (fun pred ->
              let predi = pget pred blk2id in
              let xdsafe = get_predicate_value cand predi P_xdsafe in
              let xusafe = get_predicate_value cand predi P_xusafe in
              not (xdsafe || xusafe))
            preds
      in
      if nearliest then set_predicate_value cand bitvi P_nearliest nearliest;
      let x_earliest =
        let xdsafe = get_predicate_value cand bitvi P_xdsafe in
        let transp = get_predicate_value cand bitvi P_transp in
        xdsafe && not transp
      in
      if x_earliest then set_predicate_value cand bitvi P_xearliest x_earliest)
    wl

let compute_latestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let nlatest =
        let ndelayed = get_predicate_value cand bitvi P_ndelayed in
        if not ndelayed then ndelayed
        else
          let ncomp = get_predicate_value cand bitvi P_ncomp in
          ndelayed && ncomp
      in
      if nlatest then set_predicate_value cand bitvi P_nlatest nlatest;
      let xlatest =
        let xdelayed = get_predicate_value cand bitvi P_xdelayed in
        if not xdelayed then xdelayed
        else
          let xcomp = get_predicate_value cand bitvi P_xcomp in
          if xcomp then xcomp
          else
            let succs = (pget pc btl).binfo.successors in
            List.exists
              (fun succ ->
                let ndelayed =
                  get_predicate_value cand (pget succ blk2id) P_ndelayed
                in
                not ndelayed)
              succs
      in
      if xlatest then set_predicate_value cand bitvi P_xlatest xlatest)
    wl

let compute_critical_insertion cand =
  let ncritinsert_bv =
    Bitv.bw_and
      (get_predicate_cand cand P_ninsert)
      (get_predicate_cand cand P_ncritical)
  and xcritinsert_bv =
    Bitv.bw_and
      (get_predicate_cand cand P_xinsert)
      (get_predicate_cand cand P_xcritical)
  in
  set_predicate_cand cand ncritinsert_bv P_ncritinsert;
  set_predicate_cand cand xcritinsert_bv P_xcritinsert

(** Computation of insertion points:
 - Non trapping operations:
      Insert(n) = Latest(n) /\ not Isolated(n)
 - Trapping operations (and loads): custom algorithm (explained below) *)

(** Set insertion and replacement points in the candidate record *)
let set_lcm_targets cand ninsert_bv xinsert_bv nreplace_bv xreplace_bv =
  set_predicate_cand cand ninsert_bv P_ninsert;
  set_predicate_cand cand xinsert_bv P_xinsert;
  set_predicate_cand cand nreplace_bv P_nreplace;
  set_predicate_cand cand xreplace_bv P_xreplace

let find_substcrit_targets btl blk2id id2blk cand =
  let ninsert_bv = get_predicate_cand cand P_ninsert
  and xinsert_bv = get_predicate_cand cand P_xinsert
  and ncritical_bv = get_predicate_cand cand P_ncritical
  (* TODO I am not sure about this algorithm, should we push insertion
   * targets forward a node with non-critial but substitution-critical end part? *)
  (*and xcritical_bv = get_predicate_cand cand P_xcritical*)
  and nsubstcrit_bv = get_predicate_cand cand P_nsubstcrit
  (*and xsubstcrit_bv = get_predicate_cand cand P_xsubstcrit*)
  and ncritinsert_bv = get_predicate_cand cand P_ncritinsert
  and xcritinsert_bv = get_predicate_cand cand P_xcritinsert in
  let rec find_substcrit_targets_rec pc =
    let ibf = pget pc btl in
    let succs_list = ibf.binfo.successors in
    List.iter
      (fun succ ->
        let succi = pget succ blk2id in
        llog 1 "iterate over succ=%d\n" (p2i succ);
        if (not (Bitv.get ncritical_bv succi)) && Bitv.get nsubstcrit_bv succi
        then (
          llog 1 "not ncrit && nsubstcrit\n";
          Bitv.set ninsert_bv succi true
          (*else if*)
          (*(not (Bitv.get xcritical_bv succi)) && Bitv.get xsubstcrit_bv succi*)
          (*then (llog 1 "not xcrit && xsubstcrit\n"; Bitv.set xinsert_bv succi true)*))
        else (
          llog 1 "recursive call\n";
          find_substcrit_targets_rec succ))
      succs_list
  in
  let find_substcrit_targets_gen ins_bv ins_crit_bv =
    Bitv.iteri_true
      (fun bitvi ->
        Bitv.set ins_bv bitvi false;
        let pc = IM.find bitvi id2blk in
        llog 1 "will call find_substcrit_targets_rec for pc=%d\n" (p2i pc);
        find_substcrit_targets_rec pc)
      ins_crit_bv
  in
  if not (Bitv.all_zeros ncritinsert_bv) then (
    llog 1 "find_substcrit_targets_gen for N\n";
    find_substcrit_targets_gen ninsert_bv ncritinsert_bv);
  if not (Bitv.all_zeros xcritinsert_bv) then (
    llog 1 "find_substcrit_targets_gen for X\n";
    find_substcrit_targets_gen xinsert_bv xcritinsert_bv);
  set_predicate_cand cand ninsert_bv P_ninsert;
  set_predicate_cand cand xinsert_bv P_xinsert

let compute_lcm_targets_notrap cand =
  llog 2 "compute_lcm_targets_notrap\n";
  let nlatest_bv = get_predicate_cand cand P_nlatest
  and xlatest_bv = get_predicate_cand cand P_xlatest
  and nisolated_bv = get_predicate_cand cand P_nisolated
  and xisolated_bv = get_predicate_cand cand P_xisolated
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and xcomp_bv = get_predicate_cand cand P_xcomp in
  let ninsert_bv = Bitv.bw_and nlatest_bv (Bitv.bw_not nisolated_bv)
  and xinsert_bv = Bitv.bw_and xlatest_bv (Bitv.bw_not xisolated_bv)
  and nreplace_bv =
    Bitv.bw_and ncomp_bv (Bitv.bw_not (Bitv.bw_and nlatest_bv nisolated_bv))
  and xreplace_bv =
    Bitv.bw_and xcomp_bv (Bitv.bw_not (Bitv.bw_and xlatest_bv xisolated_bv))
  in
  set_lcm_targets cand ninsert_bv xinsert_bv nreplace_bv xreplace_bv

let compute_lcm_targets_trap btl entry blk2id card cand =
  llog 2 "compute_lcm_targets_trap\n";
  List.iter (fun (_, ibf) -> ibf.binfo.visited <- false) (PTree.elements btl);
  let transp_bv = get_predicate_cand cand P_transp
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and xcomp_bv = get_predicate_cand cand P_xcomp
  and nusafe_bv = get_predicate_cand cand P_nusafe
  and ninsert_bv = Bitv.create card false
  and xinsert_bv = Bitv.create card false
  and nreplace_bv = Bitv.create card false
  and xreplace_bv = Bitv.create card false in
  let get_ins_rep_bvs b =
    if b then (ninsert_bv, nreplace_bv) else (xinsert_bv, xreplace_bv)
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
              if isfst && s = ptarget then false
              else if s = ptarget then true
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
      let ncomp = Bitv.get ncomp_bv bitvi
      and nusafe = Bitv.get nusafe_bv bitvi in
      if ncomp && nusafe then pot_replace := OrdIS.add (p2i pc) !pot_replace;
      List.iter (fun s -> visit_code_fwd s) ibf.binfo.successors)
  in
  visit_code_fwd entry;
  OrdIS.iter (fun i -> llog 1 "%d " i) !pot_replace;
  llog 2 "will compute ir_points...\n";
  OrdIS.iter
    (fun pot_rep ->
      llog 2 "for pot rep %d\n" pot_rep;
      let ir_points = find_ir_points_to pot_rep in
      (if OrdIS.cardinal ir_points > 0 then
       let bitvi = pget (i2p pot_rep) blk2id in
       Bitv.set nreplace_bv bitvi true);
      OrdIS.iter
        (fun irpt ->
          let bitvi = pget (i2p irpt) blk2id in
          let xcomp = Bitv.get xcomp_bv bitvi in
          let ins_bv, rep_bv = get_ins_rep_bvs (not xcomp) in
          Bitv.set ins_bv bitvi true;
          Bitv.set rep_bv bitvi true)
        ir_points)
    !pot_replace;
  if
    Bitv.all_zeros
      (Bitv.bw_and
         (Bitv.bw_not (Bitv.bw_or ninsert_bv xinsert_bv))
         (Bitv.bw_or nreplace_bv xreplace_bv))
  then
    let false_bv = Bitv.create card false in
    set_lcm_targets cand false_bv false_bv false_bv false_bv
  else set_lcm_targets cand ninsert_bv xinsert_bv nreplace_bv xreplace_bv

let set_predicates_array cand preds sols =
  Array.iteri (fun i p -> set_predicate_cand cand sols.(i) p) preds

(** Main dataflow analysis *)
let dataflow_analysis btl entry blk2id id2blk wl card =
  Hashtbl.iter
    (fun ckey cand ->
      llog 2 "dataflow_analysis for candidate";
      let sr_ckey = is_sr_ckey ckey in
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckey, cand);
      let dsafe_preds = [| P_xdsafe; P_ndsafe |] in
      let dsafe_sols =
        round_robin btl d_safe_tf wl blk2id card dsafe_preds cand
      in
      set_predicates_array cand dsafe_preds dsafe_sols;

      let usafe_preds = [| P_nusafe; P_xusafe |] in
      let usafe_sols =
        round_robin btl u_safe_tf wl blk2id card usafe_preds cand
      in
      set_predicates_array cand usafe_preds usafe_sols;

      compute_earliestness btl blk2id wl cand;

      let delayed_preds = [| P_ndelayed; P_xdelayed |] in
      let delayed_sols =
        round_robin btl delayed_tf wl blk2id card delayed_preds cand
      in
      set_predicates_array cand delayed_preds delayed_sols;

      compute_latestness btl blk2id wl cand;

      let isolated_preds = [| P_xisolated; P_nisolated |] in
      let isolated_sols =
        round_robin btl isolated_tf wl blk2id card isolated_preds cand
      in
      set_predicates_array cand isolated_preds isolated_sols;

      (if sr_ckey then
       let critical_preds = [| P_xcritical; P_ncritical |] in
       let critical_sols =
         round_robin btl critical_tf wl blk2id card critical_preds cand
       in
       set_predicates_array cand critical_preds critical_sols);

      if not (is_trapping_ckey ckey) then compute_lcm_targets_notrap cand
      else (
        assert (not sr_ckey);
        compute_lcm_targets_trap btl entry blk2id card cand);
      if sr_ckey then (
        compute_critical_insertion cand;
        let substcrit_preds = [| P_nsubstcrit; P_xsubstcrit |] in
        let substcrit_sols =
          round_robin btl substcrit_tf wl blk2id card substcrit_preds cand
        in
        set_predicates_array cand substcrit_preds substcrit_sols;
        find_substcrit_targets btl blk2id id2blk cand;
        let update_preds = [| P_nupdate |] in
        (*let update_preds = [| P_xupdate; P_nupdate |] in*)
        let update_sols =
          round_robin btl update_tf' wl blk2id card update_preds cand
        in
        set_predicates_array cand update_preds update_sols))
    candidates

(** Rewriting part (modifying the CFG once analysis is done) *)

(** Insert [inst] in [ib] at [offset_target], using [offset] as iterator *)
let insert_node inst offset_target ib =
  let offset = ref 0 in
  let rec insert_node_rec ib =
    offset := !offset + 1;
    llog 2 "insert_node_tf: new offset is %d, offset_target is %d and inst is "
      !offset offset_target;
    if log_lvl >= 2 then print_btl_inst stderr ib;
    llog 2 "\n";
    if !offset = offset_target then Bseq (inst, ib)
    else
      match ib with
      | Bseq (ib1, ib2) ->
          let ib1' = insert_node_rec ib1 and ib2' = insert_node_rec ib2 in
          Bseq (ib1', ib2')
      | _ -> ib
  in
  insert_node_rec ib

(** Replace the occurence of [ckey] at [offset_target] in [ib] by a move of
 the content in [vaux], using [offset] as iterator *)
let replace_original_occurence offset_target ckey vaux ib =
  let offset = ref 0 in
  let rec replace_original_occurence_rec ib =
    offset := !offset + 1;
    let ok_replace = !offset = offset_target in
    match ib with
    | Bop (op, args, dst, _) ->
        if match_op_ckey op args ckey && dst != vaux && ok_replace then
          Bop (Omove, [ vaux ], dst, def_iinfo ())
        else ib
    | Bload (trap, chk, addr, args, dst, _) ->
        if match_load_ckey trap chk addr args ckey && dst != vaux && ok_replace
        then Bop (Omove, [ vaux ], dst, def_iinfo ())
        else ib
    | Bseq (ib1, ib2) ->
        let ib1' = replace_original_occurence_rec ib1
        and ib2' = replace_original_occurence_rec ib2 in
        Bseq (ib1', ib2')
    | _ -> ib
  in
  replace_original_occurence_rec ib

(** Compute the insertion point for a given basic-block and candidate *)
let compute_insertion_point ckey cand ib is_entry =
  let insertion_point_N = ref 0 and insertion_point_X = ref 0 in
  let tf offset border first_smash = function
    | E_matchN -> if !insertion_point_N = 0 then insertion_point_N := offset
    | E_matchX -> insertion_point_X := offset
    | E_end ->
        if !insertion_point_N = 0 then
          if first_smash > 0 then insertion_point_N := first_smash
          else insertion_point_N := offset;
        if !insertion_point_X = 0 then
          if border != 0 then insertion_point_X := border + 1
          else insertion_point_X := offset
    | _ -> ()
  in
  bb_analysis ckey cand tf ib;
  if is_entry then !insertion_point_N else !insertion_point_X

(** Translate a virtual candidate to a concrete BTL instruction *)
let rec build_inst_from_ckey ovaux ckey =
  match ckey with
  | CCM (CMop (_, op, args)) -> Bop (op, args, get_some ovaux, def_iinfo ())
  | CCM (CMload (trap, chk, addr, args)) ->
      Bload (trap, chk, addr, args, get_some ovaux, def_iinfo ())
  | CSR (SRcons (op, args, dst, SRnil)) ->
      let dst = match ovaux with Some vaux -> vaux | None -> dst in
      Bop (op, args, dst, def_iinfo ())
  | CSR (SRcons (op, args, dst, csr)) ->
      let dst = match ovaux with Some vaux -> vaux | None -> dst in
      Bseq
        (build_inst_from_ckey None (CSR csr), Bop (op, args, dst, def_iinfo ()))
  | CSR SRnil -> failwith "build_inst_from_ckey: SRnil"

let strength_reduce_update vaux ckey const ib =
  let was_updated = ref false in
  let rec strength_reduce_update_rec ib =
    match ib with
    | Bop (op, args, dst, _) ->
        if dst != vaux && not !was_updated then
          match match_injuring_inst op args dst ckey with
          | Some vinj ->
              llog 2 "strength_reduce_update: update\n";
              was_updated := true;
              Bseq
                ( Bop
                    ( Oaddlimm
                        (Camlcoq.coqint_of_camlint64 (Int64.mul const vinj)),
                      [ vaux ],
                      vaux,
                      def_iinfo () ),
                  ib )
          | None -> ib
        else ib
    | Bseq (ib1, ib2) ->
        let ib1' = strength_reduce_update_rec ib1
        and ib2' = strength_reduce_update_rec ib2 in
        Bseq (ib1', ib2')
    | _ -> ib
  in
  strength_reduce_update_rec ib

let commit_new_block btl blk_target ib ibf =
  let ibf' = mk_ibinfo ib ibf.binfo in
  (* Commit modification to the code *)
  btl := PTree.set blk_target ibf' !btl

(** Applies code motion using the information in [insert_pred] and
 [replace_pred] *)
let code_motion_gen btl id2blk ckey cand vaux insert_pred replace_pred is_entry
    =
  Bitv.iteri
    (fun i insert ->
      let replace = Bitv.get replace_pred i in
      if insert || replace then (
        let blk_target = IM.find i id2blk in
        let ibf = pget blk_target !btl in
        let ib = ref ibf.entry in
        let insertion_point =
          ref (compute_insertion_point ckey cand !ib is_entry)
        in
        if insert then (
          stat_entry_ckey is_entry ckey true;
          llog 2
            "code_motion_gen: insert with i is %d, blk_target is %d, \
             insertion_point is %d\n"
            i (p2i blk_target) !insertion_point;
          let inst = build_inst_from_ckey (Some vaux) ckey in
          ib := insert_node inst !insertion_point !ib;
          insertion_point := !insertion_point + 2);
        if replace then (
          stat_entry_ckey is_entry ckey false;
          llog 2
            "code_motion_gen: replace with i is %d, blk_target is %d, \
             insertion_point is %d\n"
            i (p2i blk_target) !insertion_point;
          ib := replace_original_occurence !insertion_point ckey vaux !ib);
        commit_new_block btl blk_target !ib ibf))
    insert_pred

let strength_reduction btl id2blk ckey cand vaux =
  let update_bv = get_predicate_cand cand P_nupdate in
  let injured_bv = get_predicate_cand cand P_injured in
  Bitv.iteri_true
    (fun i ->
      let blk_target = IM.find i id2blk in
      let ibf = pget blk_target !btl in
      let const = extract_ckey_const ckey in
      let ib = strength_reduce_update vaux ckey const ibf.entry in

      let open DebugPrint in
      debug_flag := true;
      debug "SROKFLAG\n";
      (*print_iblock stderr true "   " ib;*)
      debug_flag := false;
      commit_new_block btl blk_target ib ibf)
    (Bitv.bw_and update_bv injured_bv)

(** Code motion transformation for a given candidate *)
let code_motion btl id2blk ckey cand =
  let ninsert = get_predicate_cand cand P_ninsert
  and xinsert = get_predicate_cand cand P_xinsert
  and nreplace = get_predicate_cand cand P_nreplace
  and xreplace = get_predicate_cand cand P_xreplace in
  let ok_insert = not (Bitv.all_zeros ninsert && Bitv.all_zeros xinsert) in
  if ok_insert then (
    let vaux = r2pi () in
    cand.vaux <- Some vaux;
    llog 2 "code_motion_gen() for ninsert\n";
    code_motion_gen btl id2blk ckey cand vaux ninsert nreplace true;
    llog 2 "code_motion_gen() for xinsert\n";
    code_motion_gen btl id2blk ckey cand vaux xinsert xreplace false;
    if is_sr_ckey ckey then strength_reduction btl id2blk ckey cand vaux)

(** Apply the transformation based on previous analysis *)
let rewrite_graph btl id2blk =
  let btl_optim = ref btl in
  (*and new_entry = ref f.fn_entrypoint*)
  Hashtbl.iter
    (fun ckey cand ->
      llog 2 "applying for candidate ";
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckey, cand);
      llog 2 "\n";
      code_motion btl_optim id2blk ckey cand)
    candidates;
  !btl_optim

(** Invariant construction part *)

let rec build_ival_list_from_ckey input ovaux ckey =
  match ckey with
  | CCM (CMop (_, op, args)) ->
      [ (Iop (Rop op, List.map (mk_ir input) args), get_some ovaux) ]
  | CCM (CMload (trap, chk, addr, args)) ->
      [ (Iop (Rload (trap, chk, addr), List.map (mk_ir input) args), get_some ovaux) ]
  | CSR (SRcons (op, args, dst, (SRcons (_, _, _, _) as csr))) ->
    let dst, input' = match ovaux with Some vaux -> vaux, false | None -> dst, input in
      (Iop (Rop op, List.map (mk_ir input') args), dst)
      :: build_ival_list_from_ckey input None (CSR csr)
  | CSR (SRcons (op, args, dst, SRnil)) ->
    let dst = match ovaux with Some vaux -> vaux | None -> dst in
      [ (Iop (Rop op, List.map (mk_ir input) args), dst) ]
  | CSR SRnil -> failwith "build_rsv_from_ckey: SRnil"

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
    (fun ckey cand ->
      llog 2 "invariants for candidate ";
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckey, cand);
      llog 2 "\n";
      match cand.vaux with
      | Some vaux ->
          let ninsert = get_predicate_cand cand P_ninsert
          and nreplace = get_predicate_cand cand P_nreplace
          (*and ncomp = get_predicate_cand cand P_ncomp*)
          and nisolated = get_predicate_cand cand P_nisolated
          and ndelayed = get_predicate_cand cand P_ndelayed
          and nusafe = get_predicate_cand cand P_nusafe in
          let n_not_delayed_nor_isolated =
            Bitv.bw_and (Bitv.bw_not nisolated) (Bitv.bw_not ndelayed)
          (*and x_not_delayed_nor_isolated =*)
          (*Bitv.bw_and (Bitv.bw_not xisolated) (Bitv.bw_not xdelayed)*)
          and n_replace_and_not_insert =
            Bitv.bw_and nreplace (Bitv.bw_not ninsert)
            (*and x_replace_and_not_insert =*)
            (*Bitv.bw_and xreplace (Bitv.bw_not xinsert)*)
          in
          let preserv_pts_op =
            (*Bitv.bw_or*)
            Bitv.bw_or n_replace_and_not_insert n_not_delayed_nor_isolated
            (*(Bitv.bw_or x_replace_and_not_insert x_not_delayed_nor_isolated)*)
          in
          let preserv_pts =
            if is_trapping_ckey ckey then
              let vlive = liveness_pred_for_vaux btl card vaux blk2id in
              Bitv.bw_and vlive preserv_pts_op
              (*Bitv.bw_and preservation_points (Bitv.bw_or ncomp nusafe)*)
            else preserv_pts_op
          in
          Bitv.iteri
            (fun i b ->
              (* TODO add something to remember where (which block) the constant has been seen for the first time *)
              let blk_target = IM.find i id2blk in
              if not (P.( = ) blk_target entry) then (
                (match ckey with
                | CSR (SRcons (op, args, _, SRnil)) ->
                    if not (is_immediate_sr_op op) then (
                      let r = List.find is_constant_reg args in
                      let hiv = Iop (Rop (Hashtbl.find constants r), []) in
                      gm := add_aseq_in_gm blk_target !gm r hiv History;
                      gm :=
                        add_outputs_in_gm blk_target !gm (Regset.singleton r)
                          History)
                | _ -> ());
                if b then
                  let input = not (is_sr_ckey ckey && Bitv.get nusafe i) in
                  let lgiv = build_ival_list_from_ckey input (Some vaux) ckey in
                  List.iter
                    (fun (giv, dst) ->
                      gm := add_aseq_in_gm blk_target !gm dst giv Gluing)
                    lgiv))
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
  Hashtbl.clear constants;
  Hashtbl.clear candidates;
  tstart := Unix.gettimeofday ();
  tcounter := 0;
  ok_trap := !Clflags.option_flct_trap;
  tlimit := !Clflags.option_flct_tlimit;
  nlimit := !Clflags.option_flct_nlimit;
  reset_stats ()

let prepare_data btl entry =
  let elts = PTree.elements btl in
  if !is_SR then (
    llog 1 "detect_constants...\n";
    detect_constants elts;
    if log_lvl >= 2 then print_constants ());
  llog 1 "detect_candidates...\n";
  apply_over_function btl detect_candidates;
  filter_candidates ();
  llog 1 "compute surrounding blocks\n";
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
  (*let open LazyCodeExamples in*)
  (*let btl, entry = example_sr in*)
  (*debug_flag := true;*)
  (*print_btl_code stderr btl;*)
  (*debug_flag := false;*)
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

  let open DebugPrint in
  debug_flag := true;
  if btl != btl_dce || true then (
    print_predicates wl blk2id;
    llog 2 "entry is %d\n" (p2i entry);
    llog 2 "btl orig code\n";
    print_btl_code stderr btl;
    llog 2 "trans code (lazy_optim + simple dce)\n";
    print_btl_code stderr btl_dce;
    print_gluemap gm_full);
  debug_flag := false;

  stat_lct_exec_time := Unix.gettimeofday () -. !tstart;
  if save_stats then write_stats ();
  if log_lvl >= 1 then
    eprintf "Stats: %a%a" fprint_stats_header () fprint_stats ();
  llog 1 "End Lazy Code Oracle...\n";
  (btl_dce, gm_full)
