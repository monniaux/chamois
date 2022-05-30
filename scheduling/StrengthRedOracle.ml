open RTLcommonaux
open BTLcommonaux
open Maps
open Camlcoq
open Op
open DebugPrint
open PrintBTL
open! BTL
open BTLtypes
open StrengthRedCore
open BTL_Invariants
open BTL_SyntheticNodesaux

(** #Predicates transfer functions (to be used with round-robin algorithm) *)

(** D_Safe transfer function
 * sols.(0) should be x_d_safe and sols.(1) should be n_d_safe *)
let d_safe_tf blk2id succs_list cand pc bitvi sols =
  debug "D_Safe analyzing %d\n" (p2i pc);
  let x_d_safe =
    let x_comp = Bitv.get (get_predicate_cand cand X_Comp) bitvi in
    if x_comp then x_comp
    else if
      List.length succs_list = 0
      (*|| (* XXX Option.equal P.eq (Some pc) fake_end *)
      List.exists (P.( = ) entry) succs_list*)
    then false
    else
      List.for_all
        (fun succ ->
          let n_d_safe = Bitv.get sols.(1) (pget succ blk2id) in
          debug "n_d_safe for succ %d is %b\n" (p2i succ) n_d_safe;
          n_d_safe)
        succs_list
  in
  debug "x_d_safe is %b\n" x_d_safe;
  let n_d_safe =
    let n_comp = Bitv.get (get_predicate_cand cand N_Comp) bitvi in
    if n_comp then n_comp
    else
      let transp = Bitv.get (get_predicate_cand cand Transp) bitvi in
      debug "transp is %b and x_d_safe is %b\n" transp x_d_safe;
      transp && x_d_safe
  in
  debug "n_d_safe is %b\n" n_d_safe;
  [| x_d_safe; n_d_safe |]

(** U_Safe transfer function
 * sols.(0) should be n_u_safe and sols.(1) should be x_u_safe *)
let u_safe_tf blk2id preds_list cand pc bitvi sols =
  debug "U_Safe analyzing %d\n" (p2i pc);
  let n_u_safe =
    if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let x_comp = Bitv.get (get_predicate_cand cand X_Comp) predi in
          let x_u_safe = Bitv.get sols.(1) predi in
          x_comp || x_u_safe)
        preds_list
  in
  debug "n_u_safe is %b\n" n_u_safe;
  let x_u_safe =
    let transp = Bitv.get (get_predicate_cand cand Transp) bitvi in
    let n_comp = Bitv.get (get_predicate_cand cand N_Comp) bitvi in
    transp && (n_comp || n_u_safe)
  in
  debug "x_u_safe is %b\n" x_u_safe;
  [| n_u_safe; x_u_safe |]

(** Delayed transfer function
 * sols.(0) should be n_delayed and sols.(1) should be x_delayed *)
let delayed_tf blk2id preds_list cand pc bitvi sols =
  debug "Delayed analyzing %d\n" (p2i pc);
  let n_delayed =
    let n_earliest = Bitv.get (get_predicate_cand cand N_Earliest) bitvi in
    if n_earliest then n_earliest
    else if List.length preds_list = 0 then false
    else
      List.for_all
        (fun pred ->
          let predi = pget pred blk2id in
          let x_comp = Bitv.get (get_predicate_cand cand X_Comp) predi in
          let x_delayed = Bitv.get sols.(1) predi in
          debug "x_comp is %b and x_delayed is %b\n" x_comp x_delayed;
          (not x_comp) && x_delayed)
        preds_list
  in
  debug "n_delayed is %b\n" n_delayed;
  let x_delayed =
    let x_earliest = Bitv.get (get_predicate_cand cand X_Earliest) bitvi in
    if x_earliest then x_earliest
    else if not n_delayed then n_delayed
    else
      let n_comp = Bitv.get (get_predicate_cand cand N_Comp) bitvi in
      not n_comp
  in
  debug "x_delayed is %b\n" x_delayed;
  [| n_delayed; x_delayed |]

(** Isolated transfer function
 * sols.(0) should be x_isolated and sols.(1) should be n_isolated *)
let isolated_tf blk2id succs_list cand pc bitvi sols =
  debug "Isolated analyzing %d\n" (p2i pc);
  let x_isolated =
    List.for_all
      (fun succ ->
        let succi = pget succ blk2id in
        let n_earliest = Bitv.get (get_predicate_cand cand N_Earliest) succi in
        if n_earliest then n_earliest
        else
          let n_comp = Bitv.get (get_predicate_cand cand N_Comp) succi in
          if n_comp then not n_comp else Bitv.get sols.(1) succi)
      succs_list
  in
  debug "x_isolated is %b\n" x_isolated;
  let n_isolated =
    if x_isolated then x_isolated
    else Bitv.get (get_predicate_cand cand X_Earliest) bitvi
  in
  debug "n_isolated is %b\n" n_isolated;
  [| x_isolated; n_isolated |]

(** #Dataflow analysis part *)

(** Main dataflow function: a unidirectionnal round-robin worklist based
 * dataflow algorithm taking a transfer function as parameter, and working on
 * a single candidate at a time *)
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
   * for forward analysis, we select the max elt first, and for backward, the min *)
  let pick = if is_fwd then OrdIS.max_elt_opt else OrdIS.min_elt_opt in
  (* Try to converge on a fixpoint *)
  let rec fixpoint () =
    match pick !wl with
    | None -> ()
    | Some ipc ->
        debug "fixpoint()\n";
        let pc = i2p ipc in
        let bitvi = pget pc blk2id in
        wl := OrdIS.remove ipc !wl;
        let ibf = pget pc btl in
        let succs_list = ibf.binfo.successors
        and preds_list = ibf.binfo.predecessors in
        let alist = if is_fwd then preds_list else succs_list in
        (* Apply the transfer function here *)
        let old_outs = Array.map (fun sol -> Bitv.get sol bitvi) sols in
        Array.iter (fun b -> debug "%b " b) old_outs;
        debug "\n";
        let outs = tf blk2id alist cand pc bitvi sols in
        Array.iter (fun b -> debug "%b " b) outs;
        if
          Array.exists2 (fun a b -> a != b) outs old_outs
          || not (Bitv.get visited bitvi)
        then (
          debug "update!\n";
          Bitv.set visited bitvi true;
          let nlist = if is_fwd then succs_list else preds_list in
          Array.iteri
            (fun i out ->
              debug "set i=%d out=%b\n" i out;
              Bitv.set sols.(i) bitvi out)
            outs;
          wl := OrdIS.union !wl (plist2IS nlist));
        fixpoint ()
  in
  fixpoint ();
  sols

let build_cand op args = CMop (op, args)

let insert_cand cand pc memdep =
  let ipc = p2i pc in
  match Hashtbl.find_opt candidates cand with
  | None -> Hashtbl.add candidates cand (mk_cand ipc memdep)
  | Some old_cand -> old_cand.lhs_s <- OrdIS.add ipc old_cand.lhs_s

(** Detect candidates (transfer function to be used with apply_over_function) *)
let rec detect_candidates pc = function
  | Bop (op, args, dst, _) ->
      if lcm_op_filter op then
        let cand = build_cand op args in
        insert_cand cand pc (op_depends_on_memory op)
  | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
      detect_candidates pc ib1;
      detect_candidates pc ib2
  | _ -> ()

let traverse_ib_and_match_cand op args cand offset border first_smash tf ib =
  let inc_offset () = offset := !offset + 1
  and is_smashing dst _memdep =
    (cand.memdep && _memdep) || List.exists (P.( = ) dst) args
  and update_smashing () =
    border := !offset;
    if !first_smash = 0 then first_smash := !offset;
    tf None
  in
  let rec find_exit_part_border ib =
    inc_offset ();
    match ib with
    | Bop (op', args', dst, _) ->
        if is_smashing dst false then update_smashing ();
        if op = op' && args = args' then
          if !offset <= !first_smash || !border = 0 then tf (Some true)
          else if !border != 0 && !offset > !border then tf (Some false)
    | BF (Bcall (_, _, _, dst, _), _) ->
        if is_smashing dst true then update_smashing ()
    | BF (Bbuiltin (_, _, bdst, _), _) ->
        if
          List.exists
            (fun dst -> is_smashing dst true)
            (AST.params_of_builtin_res bdst)
        then update_smashing ()
    | Bload (_, _, _, _, dst, _) ->
        if is_smashing dst false then update_smashing ()
    | Bstore (_, _, _, _, _) -> if cand.memdep then update_smashing ()
    | Bseq (ib1, ib2) | Bcond (_, _, ib1, ib2, _) ->
        find_exit_part_border ib1;
        find_exit_part_border ib2
    | _ -> ()
  in
  find_exit_part_border ib

let static_predicates_for_cand op args cand blk2id pc ib =
  let blkid = pget pc blk2id
  and offset = ref 0
  and border = ref 0
  and first_smash = ref 0
  and transp_bv = get_predicate_cand cand Transp
  and x_comp_bv = get_predicate_cand cand X_Comp
  and n_comp_bv = get_predicate_cand cand N_Comp in
  let tf = function
    | Some true -> Bitv.set n_comp_bv blkid true
    | Some false -> Bitv.set x_comp_bv blkid true
    | None ->
        Bitv.set transp_bv blkid false;
        Bitv.set x_comp_bv blkid false
  in
  traverse_ib_and_match_cand op args cand offset border first_smash tf ib

let initialize_static_predicates card cand =
  let transp = Bitv.create card (default_predicate_value Transp)
  and n_comp = Bitv.create card (default_predicate_value N_Comp)
  and x_comp = Bitv.create card (default_predicate_value X_Comp)
  and n_earliest = Bitv.create card (default_predicate_value N_Earliest)
  and x_earliest = Bitv.create card (default_predicate_value X_Earliest)
  and n_latest = Bitv.create card (default_predicate_value N_Latest)
  and x_latest = Bitv.create card (default_predicate_value X_Latest) in
  set_predicate_cand cand transp Transp;
  set_predicate_cand cand n_comp N_Comp;
  set_predicate_cand cand x_comp X_Comp;
  set_predicate_cand cand n_earliest N_Earliest;
  set_predicate_cand cand x_earliest X_Earliest;
  set_predicate_cand cand n_latest N_Latest;
  set_predicate_cand cand x_latest X_Latest

(* TODO move *)
let extract_candidate_data = function
  | CMop (op, args) -> (op, args)
  | _ -> failwith "TODO: not yet supported"

(* TODO rename this to explain insertion points *)
let static_analysis btl blk2id wl card =
  debug "static_analysis over %d candidates\n" (Hashtbl.length candidates);
  let count = ref 0 in
  Hashtbl.iter
    (fun ckind cand ->
      count := !count + 1;
      debug "cand n°%d\n" !count;
      initialize_static_predicates card cand;
      let op, args = extract_candidate_data ckind in
      apply_over_function btl
        (tf_ibf_ib (static_predicates_for_cand op args cand blk2id)))
    candidates

let compute_earliestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let n_earliest =
        let n_d_safe = Bitv.get (get_predicate_cand cand N_D_Safe) bitvi in
        if not n_d_safe then n_d_safe
        else
          let preds = (pget pc btl).binfo.predecessors in
          List.for_all
            (fun pred ->
              let predi = pget pred blk2id in
              let x_d_safe =
                Bitv.get (get_predicate_cand cand X_D_Safe) predi
              in
              let x_u_safe =
                Bitv.get (get_predicate_cand cand X_U_Safe) predi
              in
              not (x_d_safe || x_u_safe))
            preds
      in
      if n_earliest then
        Bitv.set (get_predicate_cand cand N_Earliest) bitvi n_earliest;
      let x_earliest =
        let x_d_safe = Bitv.get (get_predicate_cand cand X_D_Safe) bitvi in
        let transp = Bitv.get (get_predicate_cand cand Transp) bitvi in
        x_d_safe && not transp
      in
      if x_earliest then
        Bitv.set (get_predicate_cand cand X_Earliest) bitvi x_earliest)
    wl

let compute_latestness btl blk2id wl cand =
  OrdIS.iter
    (fun ipc ->
      let pc = i2p ipc in
      let bitvi = pget pc blk2id in
      let n_latest =
        let n_delayed = Bitv.get (get_predicate_cand cand N_Delayed) bitvi in
        if not n_delayed then n_delayed
        else
          let n_comp = Bitv.get (get_predicate_cand cand N_Comp) bitvi in
          n_delayed && n_comp
      in
      if n_latest then
        Bitv.set (get_predicate_cand cand N_Latest) bitvi n_latest;
      let x_latest =
        let x_delayed = Bitv.get (get_predicate_cand cand X_Delayed) bitvi in
        if not x_delayed then x_delayed
        else
          let x_comp = Bitv.get (get_predicate_cand cand X_Comp) bitvi in
          if x_comp then x_comp
          else
            let succs = (pget pc btl).binfo.successors in
            List.exists
              (fun succ ->
                let n_delayed =
                  Bitv.get
                    (get_predicate_cand cand N_Delayed)
                    (pget succ blk2id)
                in
                not n_delayed)
              succs
      in
      if x_latest then
        Bitv.set (get_predicate_cand cand X_Latest) bitvi x_latest)
    wl

let compute_lcm_targets blk2id wl cand =
  let n_latest = get_predicate_cand cand N_Latest
  and x_latest = get_predicate_cand cand X_Latest
  and n_isolated = get_predicate_cand cand N_Isolated
  and x_isolated = get_predicate_cand cand X_Isolated
  and n_comp = get_predicate_cand cand N_Comp
  and x_comp = get_predicate_cand cand X_Comp in
  let n_insert = Bitv.bw_and n_latest (Bitv.bw_not n_isolated)
  and x_insert = Bitv.bw_and x_latest (Bitv.bw_not x_isolated)
  and n_replace =
    Bitv.bw_and n_comp (Bitv.bw_not (Bitv.bw_and n_latest n_isolated))
  and x_replace =
    Bitv.bw_and x_comp (Bitv.bw_not (Bitv.bw_and x_latest x_isolated))
  in
  set_predicate_cand cand n_insert N_Insert;
  set_predicate_cand cand x_insert X_Insert;
  set_predicate_cand cand n_replace N_Replace;
  set_predicate_cand cand x_replace X_Replace

(** Main dataflow analysis *)
let dataflow_analysis btl blk2id wl card =
  Hashtbl.iter
    (fun ckind cand ->
      debug "dataflow_analysis for candidate ";
      print_cand ckind cand;
      debug "\n";
      let dsafe_preds = [| X_D_Safe; N_D_Safe |] in
      let dsafe_sols =
        round_robin btl d_safe_tf wl blk2id card dsafe_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand dsafe_sols.(i) p)
        dsafe_preds;

      let usafe_preds = [| N_U_Safe; X_U_Safe |] in
      let usafe_sols =
        round_robin btl u_safe_tf wl blk2id card usafe_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand usafe_sols.(i) p)
        usafe_preds;

      compute_earliestness btl blk2id wl cand;

      let delayed_preds = [| N_Delayed; X_Delayed |] in
      let delayed_sols =
        round_robin btl delayed_tf wl blk2id card delayed_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand delayed_sols.(i) p)
        delayed_preds;

      compute_latestness btl blk2id wl cand;

      let isolated_preds = [| X_Isolated; N_Isolated |] in
      let isolated_sols =
        round_robin btl isolated_tf wl blk2id card isolated_preds cand
      in
      Array.iteri
        (fun i p -> set_predicate_cand cand isolated_sols.(i) p)
        isolated_preds;

      compute_lcm_targets blk2id wl cand)
    candidates

(** Insert a new node in the CFG *)
let rec insert_node inst offset offset_target ib =
  offset := !offset + 1;
  debug "insert_node_tf: new offset is %d and inst is " !offset;
  print_btl_inst stderr ib;
  debug "\n";
  if !offset = offset_target then Bseq (inst, ib)
  else
    match ib with
    | Bseq (ib1, ib2) ->
        let ib1' = insert_node inst offset offset_target ib1
        and ib2' = insert_node inst offset offset_target ib2 in
        Bseq (ib1', ib2')
    | _ -> ib

(** Replace the original occurence of a computation by a move *)
let rec replace_original_occurence op args vaux ib =
  match ib with
  | Bop (op', args', dst, _) ->
      if op = op' && args = args' && dst != vaux then
        (* TODO something with liveness? *)
        Bop (Omove, [ vaux ], dst, def_iinfo ())
      else ib
  | Bseq (ib1, ib2) ->
      let ib1' = replace_original_occurence op args vaux ib1
      and ib2' = replace_original_occurence op args vaux ib2 in
      Bseq (ib1', ib2')
  | _ -> ib

let compute_insertion_points op args cand ib is_entry =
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
  traverse_ib_and_match_cand op args cand offset border first_smash tf ib;
  if !insertion_point_N = 0 then
    if !first_smash > 0 then insertion_point_N := !first_smash
    else insertion_point_N := !offset;
  if !insertion_point_X = 0 then
    if !border != 0 then insertion_point_X := !border + 1
    else insertion_point_X := !offset;
  if is_entry then !insertion_point_N else !insertion_point_X

let code_motion_gen btl id2blk op args cand vaux predicate is_entry =
  let get_block_elements i =
    let blk_target = IM.find i id2blk in
    let ibf = pget blk_target !btl in
    let ib = ibf.entry in
    (blk_target, ibf, ib)
  in
  let commit_new_block blk_target ib ibf =
    let ibf' = mk_ibinfo ib ibf.binfo in
    (* Commit modification to the code *)
    btl := PTree.set blk_target ibf' !btl
  in
  Bitv.iteri_true
    (fun i ->
      let blk_target, ibf, ib = get_block_elements i and offset = ref 0 in
      let insertion_point = compute_insertion_points op args cand ib is_entry in
      debug
        "code_motion_gen: i is %d, blk_target is %d, insertion_point is %d\n" i
        (p2i blk_target) insertion_point;
      let inst = Bop (op, args, vaux, def_iinfo ()) in
      commit_new_block blk_target
        (insert_node inst offset insertion_point ib)
        ibf)
    predicate;
  let replace_pred = if is_entry then N_Replace else X_Replace in
  let replace_sol = get_predicate_cand cand replace_pred in
  Bitv.iteri_true
    (fun i ->
      let blk_target, ibf, ib = get_block_elements i in
      (* XXX
         let lir = List.map (fun arg -> mk_ir true arg) args in
         let iv = Iop (Rop op, lir) in
         gm := add_aseq_in_gm blk_target !gm vaux iv Gluing;
         (*List.iter (fun succ ->*)
             (*gm := add_outputs_in_gm succ !gm (Regset.singleton vaux) Gluing) succs;*)*)
      commit_new_block blk_target
        (replace_original_occurence op args vaux ib)
        ibf)
    replace_sol

let code_motion btl id2blk count_rep op args cand =
  let n_insert = get_predicate_cand cand N_Insert
  and x_insert = get_predicate_cand cand X_Insert in
  let ok_insert = not (Bitv.all_zeros n_insert && Bitv.all_zeros x_insert) in
  if ok_insert then (
    let vaux = r2pi () in
    cand.vaux <- Some vaux;
    debug "code_motion_gen() for n_insert\n";
    code_motion_gen btl id2blk op args cand vaux n_insert true;
    debug "code_motion_gen() for x_insert\n";
    code_motion_gen btl id2blk op args cand vaux x_insert false)

(** Apply the transformation based on previous analysis *)
let rewrite_graph btl blk2id id2blk =
  let btl_lcm = ref btl
  (*and new_entry = ref f.fn_entrypoint*)
  and count_rep = ref 0 in
  Hashtbl.iter
    (fun ckind cand ->
      debug "applying for candidate ";
      print_cand ckind cand;
      debug "\n";
      match ckind with
      | CMop (op, args) -> code_motion btl_lcm id2blk count_rep op args cand
      | _ -> failwith "TODO: not yet supported")
    candidates;
  !btl_lcm

let build_invariants btl entry gm id2blk =
  let gm = ref gm in
  Hashtbl.iter
    (fun ckind cand ->
      debug "invariants for candidate ";
      print_cand ckind cand;
      debug "\n";
      match ckind with
      | CMop (op, args) -> (
          match cand.vaux with
          | Some vaux ->
              let n_replace = get_predicate_cand cand N_Replace in
              let n_isolated = get_predicate_cand cand N_Isolated in
              let n_delayed = get_predicate_cand cand N_Delayed in
              let not_delayed_nor_isolated =
                Bitv.bw_and (Bitv.bw_not n_isolated) (Bitv.bw_not n_delayed)
              in
              let preservation_points =
                Bitv.bw_or n_replace not_delayed_nor_isolated
              in
              Bitv.iteri_true
                (fun i ->
                  let blk_target = IM.find i id2blk in
                  if not (P.( = ) blk_target entry) then
                    let lir = List.map (fun arg -> mk_ir true arg) args in
                    let iv = Iop (Rop op, lir) in
                    gm := add_aseq_in_gm blk_target !gm vaux iv Gluing)
                preservation_points
          | None -> ())
      | _ -> failwith "TODO: not yet supported")
    candidates;
  !gm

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

(** #Main *)
let lazy_optim btl entry gm =
  (*Hashtbl.clear constants;*)
  Hashtbl.clear candidates;
  (*if List.length (pget entry btl).binfo.predecessors = 0 then *)
  (*if List.exists (fun (_, ibf) -> List.length ibf.binfo.successors = 0) elts then *)
  (*debug_flag := true;*)
  (*debug "####### Start SRproto...\n";*)
  (*debug "Start compute elts and surrounding blocks\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let elts = PTree.elements btl in
  compute_surrounding_blocks btl entry;
  (*let (btl, entry), _ = renumber btl entry in*)
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start detect_candidates...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  apply_over_function btl (tf_ibf_ib detect_candidates);
  (*print_constants ();*)
  (*print_candidates ();*)
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start identify_blocks...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let blk2id, id2blk = identify_blocks btl in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start making elts map...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let keys = List.map (fun t -> fst t) elts in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start making worklist...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let wl = plist2IS keys in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start making cardinal...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let card = OrdIS.cardinal wl in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start static_analysis...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  static_analysis btl blk2id wl card;
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start dataflow_analysis...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  (*let exists_real_end = List.exists (fun (_,ibf) -> List.length ibf.binfo.successors = 0) (PTree.elements btl) in*)
  (*let fake_end = if not exists_real_end && card > 0 then Some (i2p (OrdIS.min_elt wl)) else None in*)
  dataflow_analysis btl blk2id wl card;
  print_predicates wl blk2id;
  find_last_node elts;
  find_last_reg_btl elts;
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start rewrite_graph...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let btl_lcm = rewrite_graph btl blk2id id2blk in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "Start build_invariants...\n";*)
  (*flush(stderr);*)
  (*debug_flag := false;*)
  (*let t = Sys.time() in*)
  let gm = build_invariants btl entry gm id2blk in
  (*debug_flag := true;*)
  (*debug "Execution time was: %fs\n" (Sys.time() -. t);*)
  (*debug "End SRproto...\n";*)
  (*debug_flag := false;*)
  if btl != btl_lcm then (
    debug "entry is %d\n" (p2i entry);
    (*(p2i entry_sr);*)
    debug "btl orig code\n";
    print_btl_code stderr btl;
    debug "trans code\n";
    print_btl_code stderr btl_lcm);
  debug_flag := false;
  (btl_lcm, gm)
  (*
 ) else (Printf.eprintf "LCM SKIPPED\n"; (btl, gm)) *)

let proto_test_manual btl entry gm =
  match !Clflags.option_fsrproto with
  | "none" | "" -> (btl, gm)
  | "SR" -> (btl, gm)
  | "CM" ->
      is_SR := false;
      lazy_optim btl entry gm
  | xxx -> failwith (Printf.sprintf "unknown -srproto: %s" xxx)
