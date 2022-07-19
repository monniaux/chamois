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
  | Oaddimm _ | Oaddlimm _ -> List.exists (P.( = ) (List.hd args)) cargs
  | Oadd | Oaddl ->
      let a1 = List.nth args 0 and a2 = List.nth args 1 in
      let is_c1 = is_constant_reg a1 and is_c2 = is_constant_reg a2 in
      if (not is_c1) && not is_c2 then false
      else
        let ax = if is_c1 then a2 else a1 in
        List.exists (P.( = ) ax) cargs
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
  match is_sr_candidate_op op args with
  | Some lrid -> SR (op, lrid)
  | None ->
      (match trap with
      | TRAP -> stat_incr stat_nb_cand_trap
      | NOTRAP -> stat_incr stat_nb_cand_notrap);
      CMop (trap, op, args)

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

let rec detect_constants pc = function
  | Bop (op, _, dst, _) -> detect_constants_aux (Some op) dst
  | Bload (_, _, _, _, dst, _) | BF (Bcall (_, _, _, dst, _), _) ->
      detect_constants_aux None dst
  | BF (Bbuiltin (_, _, bdst, _), _) ->
      List.iter (detect_constants_aux None) (AST.params_of_builtin_res bdst)
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      detect_constants pc ib1;
      detect_constants pc ib2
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
  | SR (_, lrid) -> List.map fst lrid

let match_op_cand op args = function
  | CMop (_, op', args') -> op = op' && args = args'
  | SR (op', lrid) -> op = op' && List.map fst lrid = args
  | _ -> false

let match_load_cand trap chk addr args = function
  | CMload (trap', chk', addr', args') ->
      trap = trap' && chk = chk' && addr = addr' && args = args'
  | _ -> false

(** Static analysis part *)

let initialize_static_predicates card ckind cand =
  let tp = Bitv.create card (default_predicate_value P_tp)
  and ncomp = Bitv.create card (default_predicate_value P_ncomp)
  and xcomp = Bitv.create card (default_predicate_value P_xcomp)
  and nearl = Bitv.create card (default_predicate_value P_nearl)
  and x_earliest = Bitv.create card (default_predicate_value P_xearl)
  and nlat = Bitv.create card (default_predicate_value P_nlat)
  and xlat = Bitv.create card (default_predicate_value P_xlat) in
  set_predicate_cand cand tp P_tp;
  set_predicate_cand cand ncomp P_ncomp;
  set_predicate_cand cand xcomp P_xcomp;
  set_predicate_cand cand nearl P_nearl;
  set_predicate_cand cand x_earliest P_xearl;
  set_predicate_cand cand nlat P_nlat;
  set_predicate_cand cand xlat P_xlat;
  if is_sr_candidate ckind then
    let inj = Bitv.create card (default_predicate_value P_inj) in
    set_predicate_cand cand inj P_inj

type bb_tf_event_t = E_matchN | E_matchX | E_smash | E_injure | E_end

(** TODO 
 * This function is parametrized with a transfer function [tf],
 to apply when encountering the candidate ([ckind], [cand]) in the block [ib].
 It updates 3 pointers:
 - [offset]: is equal to the number of BTL instruction at the end
 - [border]: indicates the point separating the entry part from the exit part
 - [first_smash]: contains the offset of the first instruction smashing the
   candidate dependencies *)

(* TODO modify this to be far more adaptative in order to support LSR,
 * ie, we want to have a more flexible tf, and less reference parameters... *)
let bb_analysis ckind cand tf ib =
  let offset = ref 0 and border = ref 0 and first_smash = ref 0 in
  let inc_offset () = offset := !offset + 1
  and cargs = extract_candidate_args ckind in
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
          if is_sr_candidate ckind && is_injuring_op op args cargs then
            update_smashing E_injure
          else update_smashing E_smash;
        if match_op_cand op args ckind then apply_tf ()
    | Bload (trap, chk, addr, args, dst, _) ->
        if is_smashing dst false then update_smashing E_smash;
        if match_load_cand trap chk addr args ckind then apply_tf ()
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

let static_predicates_for_cand ckind cand blk2id pc ib =
  let blkid = pget pc blk2id
  and tp_bv = get_predicate_cand cand P_tp
  and xcomp_bv = get_predicate_cand cand P_xcomp
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and inj_bv = cand.state.inj in
  let tf _ _ _ = function
    | E_matchN -> Bitv.set ncomp_bv blkid true
    | E_matchX -> Bitv.set xcomp_bv blkid true
    | E_smash ->
        Bitv.set tp_bv blkid false;
        Bitv.set xcomp_bv blkid false
    | E_injure ->
        Bitv.set xcomp_bv blkid false;
        Bitv.set (get_some inj_bv) blkid true
    | E_end -> ()
  in
  bb_analysis ckind cand tf ib

let static_analysis btl blk2id wl card =
  llog 2 "static_analysis over %d candidates\n" (Hashtbl.length candidates);
  Hashtbl.iter
    (fun ckind cand ->
      check_time ();
      initialize_static_predicates card ckind cand;
      apply_over_function btl
        (tf_ibf_ib (static_predicates_for_cand ckind cand blk2id)))
    candidates

(** Predicates transfer functions (to be used with round-robin algorithm) *)

(** D_Safe transfer function
 sols.(0) should be xds and sols.(1) should be nds *)
let d_safe_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "D_Safe analyzing %d\n" (p2i pc);
  let xds =
    let xcomp = get_predicate_value cand bitvi P_xcomp in
    if xcomp then xcomp (*else if List.length succs_list = 0 then false*)
    else
      List.for_all
        (fun succ ->
          let nds = Bitv.get sols.(1) (pget succ blk2id) in
          llog 3 "nds for succ %d is %b\n" (p2i succ) nds;
          nds)
        succs_list
  in
  llog 3 "xds is %b\n" xds;
  let nds =
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    if ncomp then ncomp
    else
      let transp = get_predicate_value cand bitvi P_tp in
      llog 3 "transp is %b and xds is %b\n" transp xds;
      transp && xds
  in
  llog 3 "nds is %b\n" nds;
  [| xds; nds |]

(** U_Safe transfer function
 sols.(0) should be nus and sols.(1) should be xus *)
let u_safe_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "U_Safe analyzing %d\n" (p2i pc);
  let nus =
    if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xus = Bitv.get sols.(1) predi in
          xcomp || xus)
        preds_list
  in
  llog 3 "nus is %b\n" nus;
  let xus =
    let transp = get_predicate_value cand bitvi P_tp in
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    transp && (ncomp || nus)
  in
  llog 3 "xus is %b\n" xus;
  [| nus; xus |]

(** Delayed transfer function
 sols.(0) should be ndelay and sols.(1) should be xdelay *)
let delayed_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "Delayed analyzing %d\n" (p2i pc);
  let ndelay =
    let nearl = get_predicate_value cand bitvi P_nearl in
    if nearl then nearl
    else if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xdelay = Bitv.get sols.(1) predi in
          llog 3 "xcomp is %b and xdelay is %b\n" xcomp xdelay;
          (not xcomp) && xdelay)
        preds_list
  in
  llog 3 "ndelay is %b\n" ndelay;
  let xdelay =
    let x_earliest = get_predicate_value cand bitvi P_xearl in
    if x_earliest then x_earliest
    else if not ndelay then ndelay
    else
      let ncomp = get_predicate_value cand bitvi P_ncomp in
      not ncomp
  in
  llog 3 "xdelay is %b\n" xdelay;
  [| ndelay; xdelay |]

(** Isolated transfer function
 sols.(0) should be xisol and sols.(1) should be nisol *)
let isolated_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Isolated analyzing %d\n" (p2i pc);
  let xisol =
    List.for_all
      (fun succ ->
        let succi = pget succ blk2id in
        let nearl = get_predicate_value cand succi P_nearl in
        if nearl then nearl
        else
          let ncomp = get_predicate_value cand succi P_ncomp in
          if ncomp then not ncomp else Bitv.get sols.(1) succi)
      succs_list
  in
  llog 3 "xisol is %b\n" xisol;
  let nisol = if xisol then xisol else get_predicate_value cand bitvi P_xearl in
  llog 3 "nisol is %b\n" nisol;
  [| xisol; nisol |]

(** Critical transfer function
 sols.(0) should be xcrit and sols.(1) should be ncrit *)
let critical_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Critical analyzing %d\n" (p2i pc);
  let xcrit =
    (not (get_predicate_value cand bitvi P_xcomp))
    && List.exists
         (fun succ ->
           let succi = pget succ blk2id in
           Bitv.get sols.(1) succi)
         succs_list
  in
  llog 3 "xcrit is %b\n" xcrit;
  let ncrit =
    let tp =
      get_predicate_value cand bitvi P_tp
      && not (get_predicate_value cand bitvi P_inj)
    in
    (not (get_predicate_value cand bitvi P_ncomp)) && ((not tp) || xcrit)
  in
  llog 3 "ncrit is %b\n" ncrit;
  [| xcrit; ncrit |]

(** Subst-Crit transfer function
 sols.(0) should be nscrit and sols.(1) should be xscrit *)
let substcrit_tf blk2id preds_list cand pc bitvi sols =
  llog 3 "Subst-crit analyzing %d\n" (p2i pc);
  let nscrit =
    let ncrins = get_predicate_value cand bitvi P_ncrins in
    if ncrins then ncrins
    else
      List.exists
        (fun pred ->
          let predi = pget pred blk2id in
          let xcomp = get_predicate_value cand predi P_xcomp in
          let xscrit = Bitv.get sols.(1) predi in
          llog 3 "xcomp is %b and xscrit is %b\n" xcomp xscrit;
          (not xcomp) && xscrit)
        preds_list
  in
  llog 3 "nscrit is %b\n" nscrit;
  let xscrit =
    let xcrins = get_predicate_value cand bitvi P_xcrins in
    if xcrins then xcrins
    else if not nscrit then nscrit
    else
      let ncomp = get_predicate_value cand bitvi P_ncomp in
      not ncomp
  in
  llog 3 "xscrit is %b\n" xscrit;
  [| nscrit; xscrit |]

(** Update transfer function
 sols.(0) should be xupd and sols.(1) should be nupd *)
let update_tf blk2id succs_list cand pc bitvi sols =
  llog 3 "Update analyzing %d\n" (p2i pc);
  let xupd =
    let xcomp = get_predicate_value cand bitvi P_xcomp in
    if xcomp then xcomp
    else
      List.exists
        (fun succ ->
          let succi = pget succ blk2id in
          let nins = get_predicate_value cand succi P_nins in
          let nupd = Bitv.get sols.(1) succi in
          llog 3 "nins is %b and nupd is %b\n" nins nupd;
          (not nins) && nupd)
        succs_list
  in
  llog 3 "xupd is %b\n" xupd;
  let nupd =
    let ncomp = get_predicate_value cand bitvi P_ncomp in
    if ncomp then ncomp
    else
      let xins = get_predicate_value cand bitvi P_xins in
      if xins then not xins else xupd
  in
  llog 3 "nupd is %b\n" nupd;
  [| xupd; nupd |]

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
      let nearl =
        let nds = get_predicate_value cand bitvi P_nds in
        if not nds then nds
        else
          let preds = (pget pc btl).binfo.predecessors in
          List.for_all
            (fun pred ->
              let predi = pget pred blk2id in
              let xds = get_predicate_value cand predi P_xds in
              let xus = get_predicate_value cand predi P_xus in
              not (xds || xus))
            preds
      in
      if nearl then set_predicate_value cand bitvi P_nearl nearl;
      let x_earliest =
        let xds = get_predicate_value cand bitvi P_xds in
        let transp = get_predicate_value cand bitvi P_tp in
        xds && not transp
      in
      if x_earliest then set_predicate_value cand bitvi P_xearl x_earliest)
    wl

let compute_latestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let nlat =
        let ndelay = get_predicate_value cand bitvi P_ndelay in
        if not ndelay then ndelay
        else
          let ncomp = get_predicate_value cand bitvi P_ncomp in
          ndelay && ncomp
      in
      if nlat then set_predicate_value cand bitvi P_nlat nlat;
      let xlat =
        let xdelay = get_predicate_value cand bitvi P_xdelay in
        if not xdelay then xdelay
        else
          let xcomp = get_predicate_value cand bitvi P_xcomp in
          if xcomp then xcomp
          else
            let succs = (pget pc btl).binfo.successors in
            List.exists
              (fun succ ->
                let ndelay =
                  get_predicate_value cand (pget succ blk2id) P_ndelay
                in
                not ndelay)
              succs
      in
      if xlat then set_predicate_value cand bitvi P_xlat xlat)
    wl

let compute_critical_insertion cand =
  let ncrins_bv =
    Bitv.bw_and
      (get_predicate_cand cand P_nins)
      (get_predicate_cand cand P_ncrit)
  and xcrins_bv =
    Bitv.bw_and
      (get_predicate_cand cand P_xins)
      (get_predicate_cand cand P_xcrit)
  in
  set_predicate_cand cand ncrins_bv P_ncrins;
  set_predicate_cand cand xcrins_bv P_xcrins

(** Computation of insertion points:
 - Non trapping operations:
      Insert(n) = Latest(n) /\ not Isolated(n)
 - Trapping operations (and loads): custom algorithm (explained below) *)

(** Set insertion and replacement points in the candidate record *)
let set_lcm_targets cand nins_bv xins_bv nrep_bv xrep_bv =
  set_predicate_cand cand nins_bv P_nins;
  set_predicate_cand cand xins_bv P_xins;
  set_predicate_cand cand nrep_bv P_nrep;
  set_predicate_cand cand xrep_bv P_xrep

let find_substcrit_targets btl blk2id id2blk cand =
  let nins_bv = get_predicate_cand cand P_nins
  and xins_bv = get_predicate_cand cand P_xins
  and ncrit_bv = get_predicate_cand cand P_ncrit
  and xcrit_bv = get_predicate_cand cand P_xcrit
  and nscrit_bv = get_predicate_cand cand P_nscrit
  and xscrit_bv = get_predicate_cand cand P_xscrit in
  let rec find_substcrit_targets_rec pc =
    let ibf = pget pc btl in
    let succs_list = ibf.binfo.successors in
    List.iter (fun succ ->
      let succi = pget succ blk2id in
      if (not (Bitv.get ncrit_bv succi)) && Bitv.get nscrit_bv succi then
        Bitv.set nins_bv succi true
      else if (not (Bitv.get xcrit_bv succi)) && Bitv.get xscrit_bv succi then
        Bitv.set xins_bv succi true
      else find_substcrit_targets_rec succ
    ) succs_list in
  let find_substcrit_targets_gen ins_bv ins_crit_bv =
    Bitv.iteri_true (fun bitvi ->
        Bitv.set ins_bv bitvi false;
        let pc = IM.find bitvi id2blk in
        find_substcrit_targets_rec pc) ins_crit_bv in
  let nins_ncrit_bv = Bitv.bw_and nins_bv ncrit_bv in
  let xins_xcrit_bv = Bitv.bw_and xins_bv xcrit_bv in
  if not (Bitv.all_zeros nins_ncrit_bv) then
    find_substcrit_targets_gen nins_bv nins_ncrit_bv;
  if not (Bitv.all_zeros xins_xcrit_bv) then
    find_substcrit_targets_gen xins_bv xins_xcrit_bv;
  set_predicate_cand cand nins_bv P_nins;
  set_predicate_cand cand xins_bv P_xins

let compute_lcm_targets_notrap cand =
  llog 2 "compute_lcm_targets_notrap\n";
  let nlat_bv = get_predicate_cand cand P_nlat
  and xlat_bv = get_predicate_cand cand P_xlat
  and nisol_bv = get_predicate_cand cand P_nisol
  and xisol_bv = get_predicate_cand cand P_xisol
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and xcomp_bv = get_predicate_cand cand P_xcomp in
  let nins_bv = Bitv.bw_and nlat_bv (Bitv.bw_not nisol_bv)
  and xins_bv = Bitv.bw_and xlat_bv (Bitv.bw_not xisol_bv)
  and nrep_bv =
    Bitv.bw_and ncomp_bv (Bitv.bw_not (Bitv.bw_and nlat_bv nisol_bv))
  and xrep_bv =
    Bitv.bw_and xcomp_bv (Bitv.bw_not (Bitv.bw_and xlat_bv xisol_bv))
  in
  set_lcm_targets cand nins_bv xins_bv nrep_bv xrep_bv

let compute_lcm_targets_trap btl entry blk2id card cand =
  llog 2 "compute_lcm_targets_trap\n";
  List.iter (fun (_, ibf) -> ibf.binfo.visited <- false) (PTree.elements btl);
  let tp_bv = get_predicate_cand cand P_tp
  and ncomp_bv = get_predicate_cand cand P_ncomp
  and xcomp_bv = get_predicate_cand cand P_xcomp
  and nus_bv = get_predicate_cand cand P_nus
  and nins_bv = Bitv.create card false
  and xins_bv = Bitv.create card false
  and nrep_bv = Bitv.create card false
  and xrep_bv = Bitv.create card false in
  let get_ins_rep_bvs b = if b then (nins_bv, nrep_bv) else (xins_bv, xrep_bv)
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
                let transp = Bitv.get tp_bv (pget s blk2id) in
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
      let ncomp = Bitv.get ncomp_bv bitvi and nus = Bitv.get nus_bv bitvi in
      if ncomp && nus then pot_replace := OrdIS.add (p2i pc) !pot_replace;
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
       Bitv.set nrep_bv bitvi true);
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
    false
    && Bitv.all_zeros
         (Bitv.bw_and
            (Bitv.bw_not (Bitv.bw_or nins_bv xins_bv))
            (Bitv.bw_or nrep_bv xrep_bv))
  then
    let false_bv = Bitv.create card false in
    set_lcm_targets cand false_bv false_bv false_bv false_bv
  else set_lcm_targets cand nins_bv xins_bv nrep_bv xrep_bv

let set_predicates_array cand preds sols =
  Array.iteri (fun i p -> set_predicate_cand cand sols.(i) p) preds

(** Main dataflow analysis *)
let dataflow_analysis btl entry blk2id id2blk wl card =
  Hashtbl.iter
    (fun ckind cand ->
      llog 2 "dataflow_analysis for candidate";
      let sr_cand = is_sr_candidate ckind in
      if log_lvl >= 2 then eprintf "%a\n" print_cand (ckind, cand);
      let dsafe_preds = [| P_xds; P_nds |] in
      let dsafe_sols =
        round_robin btl d_safe_tf wl blk2id card dsafe_preds cand
      in
      set_predicates_array cand dsafe_preds dsafe_sols;

      let usafe_preds = [| P_nus; P_xus |] in
      let usafe_sols =
        round_robin btl u_safe_tf wl blk2id card usafe_preds cand
      in
      set_predicates_array cand usafe_preds usafe_sols;

      compute_earliestness btl blk2id wl cand;

      let delayed_preds = [| P_ndelay; P_xdelay |] in
      let delayed_sols =
        round_robin btl delayed_tf wl blk2id card delayed_preds cand
      in
      set_predicates_array cand delayed_preds delayed_sols;

      compute_latestness btl blk2id wl cand;

      let isolated_preds = [| P_xisol; P_nisol |] in
      let isolated_sols =
        round_robin btl isolated_tf wl blk2id card isolated_preds cand
      in
      set_predicates_array cand isolated_preds isolated_sols;

      (if sr_cand then
       let critical_preds = [| P_xcrit; P_ncrit |] in
       let critical_sols =
         round_robin btl critical_tf wl blk2id card critical_preds cand
       in
       set_predicates_array cand critical_preds critical_sols);

      if not (is_trapping_cand ckind) then compute_lcm_targets_notrap cand
      else (
        assert (not sr_cand);
        compute_lcm_targets_trap btl entry blk2id card cand);
      if sr_cand then (
        compute_critical_insertion cand;
        let substcrit_preds = [| P_nscrit; P_xscrit |] in
        let substcrit_sols =
          round_robin btl substcrit_tf wl blk2id card substcrit_preds cand
        in
        set_predicates_array cand substcrit_preds substcrit_sols;
        find_substcrit_targets btl blk2id id2blk cand;
        let update_preds = [| P_xupd; P_nupd |] in
        let update_sols =
          round_robin btl update_tf wl blk2id card update_preds cand
        in
        set_predicates_array cand update_preds update_sols
      )
  )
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
  bb_analysis ckind cand tf ib;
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
  let nins = get_predicate_cand cand P_nins
  and xins = get_predicate_cand cand P_xins
  and nrep = get_predicate_cand cand P_nrep
  and xrep = get_predicate_cand cand P_xrep in
  let ok_insert = not (Bitv.all_zeros nins && Bitv.all_zeros xins) in
  if ok_insert then (
    let vaux = r2pi () in
    cand.vaux <- Some vaux;
    llog 2 "code_motion_gen() for nins\n";
    code_motion_gen btl id2blk ckind cand vaux nins nrep true;
    llog 2 "code_motion_gen() for xins\n";
    code_motion_gen btl id2blk ckind cand vaux xins xrep false)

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
          let nins = get_predicate_cand cand P_nins
          and nrep = get_predicate_cand cand P_nrep
          (*and ncomp = get_predicate_cand cand P_ncomp*)
          and nisol = get_predicate_cand cand P_nisol
          and ndelay = get_predicate_cand cand P_ndelay
          (*and nus = get_predicate_cand cand P_nus*)
          and vlive = liveness_pred_for_vaux btl card vaux blk2id in
          let n_not_delayed_nor_isolated =
            Bitv.bw_and (Bitv.bw_not nisol) (Bitv.bw_not ndelay)
          (*and x_not_delayed_nor_isolated =*)
          (*Bitv.bw_and (Bitv.bw_not xisol) (Bitv.bw_not xdelay)*)
          and n_replace_and_not_insert =
            Bitv.bw_and nrep (Bitv.bw_not nins)
            (*and x_replace_and_not_insert =*)
            (*Bitv.bw_and xrep (Bitv.bw_not xins)*)
          in
          let preserv_pts_op =
            (*Bitv.bw_or*)
            Bitv.bw_or n_replace_and_not_insert n_not_delayed_nor_isolated
            (*(Bitv.bw_or x_replace_and_not_insert x_not_delayed_nor_isolated)*)
          in
          let preserv_pts =
            if is_trapping_cand ckind then Bitv.bw_and vlive preserv_pts_op
              (*Bitv.bw_and preservation_points (Bitv.bw_or ncomp nus)*)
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
  Hashtbl.clear constants;
  Hashtbl.clear candidates;
  tstart := Unix.gettimeofday ();
  tcounter := 0;
  ok_trap := !Clflags.option_flct_trap;
  tlimit := !Clflags.option_flct_tlimit;
  nlimit := !Clflags.option_flct_nlimit;
  reset_stats ()

let prepare_data btl entry =
  if !is_SR then (
    llog 1 "detect_constants...\n";
    apply_over_function btl (tf_ibf_ib detect_constants);
    if log_lvl >= 2 then print_constants ());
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
  print_predicates wl blk2id;
  llog 1 "Start rewrite_graph...\n";
  rewrite_graph btl id2blk

(** Launch according to cli args *)
let lazy_code_oracle btl entry =
  let open LazyCodeExamples in
  let open DebugPrint in
  let btl, entry = example_sr in
  debug_flag := true;
  print_btl_code stderr btl;
  debug_flag := false;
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
    if need_dce && false then btl_simple_dead_code_elimination btl_optim
    else btl_optim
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
