open Maps
open RTLcommonaux
open BTL
open BTLtypes
open Machine
open DebugPrint
open PrintBTL
open Registers
open BTLcommonaux
open BTL_Liveness
open PrepassSchedulingOracle
open ExpansionOracle
open BTL_RegisterRenaming
open BTL_Invariants
open StrengthRedOracle
open BTL_SyntheticNodesaux
open BTL_BlockOptimizeraux
open BTL_IfLiftingOracle

module IM = Map.Make(Int)

let simple_schedule n ibf btl typing =
  let bseq, olast = flatten_blk_basics ibf in
  let seqa = Array.mapi (fun i inst -> (inst, get_liveins inst)) bseq in
  let live_regs_entry = get_live_regs_entry seqa ibf btl in
  let refcount =
    reference_counting seqa ibf.binfo.s_output_regs typing
  in
  (*debug_flag := true;*)
  debug "sched inst list:\n";
  Array.iteri (fun i inst -> debug "%d: " i; print_btl_inst stderr inst) bseq;
  (*debug_flag := false;*)
  match
    schedule_sequence seqa btl live_regs_entry typing refcount Default
  with
  | Some (positions, s) ->
      let new_ib = apply_schedule bseq olast positions in
      let new_ibf = mk_ibinfo new_ib ibf.binfo in
      PTree.set n new_ibf btl
  | None -> btl

let turn_all_loads_nontrap n ibf btl =
  if (not !config.has_non_trapping_loads) || not !Clflags.option_fnontrap_loads
  then btl
  else
    let rec traverse_rec ib =
      match ib with
      | Bseq (ib1, ib2) -> Bseq (traverse_rec ib1, traverse_rec ib2)
      | Bload (t, a, b, c, d, e) ->
          let _opt_info =
            match t with AST.TRAP -> Some true | AST.NOTRAP -> Some false
          in
          e.opt_info <- _opt_info;
          Bload (AST.NOTRAP, a, b, c, d, e)
      | _ -> ib
    in
    let ib' = traverse_rec ibf.entry in
    let ibf' = mk_ibinfo ib' ibf.binfo in
    PTree.set n ibf' btl

let empty_csasv = { aseq = []; outputs = Regset.empty }

let update_gluemap gm n ibf =
  (* TODO
   * move elsewhere?
   * generalize to support more than just liveness *)
  let inv =
    match PTree.get n !gm with
    | Some inv ->
        {
          history = inv.history;
          glue =
            {
              aseq = inv.glue.aseq;
              outputs = Regset.union inv.glue.outputs ibf.binfo.input_regs;
            };
        }
    | None ->
        {
          history = empty_csasv;
          glue = { aseq = []; outputs = ibf.binfo.input_regs };
        }
  in
  PTree.set n inv !gm

let schedule_blk n ibf btl typing =
  if !Clflags.option_if_lift then
    if_lift n ibf btl typing
  else
    if !Clflags.option_fprepass then
      simple_schedule n ibf btl typing
    else
      btl

let do_schedule btl fi gm elts =
  let gm = ref gm in
  let rec do_schedule_rec btl = function
    | [] -> btl
    | (n, ibf) :: blks ->
        compute_liveins n ibf btl;
        gm := update_gluemap gm n ibf;
        let code_exp = expanse n ibf btl in
        let ibf_exp = get_some @@ PTree.get n code_exp in
        let code_nt = turn_all_loads_nontrap n ibf_exp code_exp in
        let ibf_nt = get_some @@ PTree.get n code_nt in
        let code_freg = get_freg n ibf_nt code_nt in
        let ibf_freg = get_some @@ PTree.get n code_freg in
        let btl' = schedule_blk n ibf_freg code_freg fi.typing in
        do_schedule_rec btl' blks
  in
  let btl' = do_schedule_rec btl elts in
  ((btl', fi), !gm)

let btl_simple_dead_code_elimination btl =
  let count_dce = ref 0 in
  let new_code = ref btl in
  let rec block_simple_dce ib =
    match ib with
    | Bseq (ib1, ib2) -> Bseq (block_simple_dce ib1, block_simple_dce ib2)
    | Bcond (cond, args, ib1, ib2, iinfo) ->
        Bcond (cond, args, block_simple_dce ib1, block_simple_dce ib2, iinfo)
    | Bop (_, _, _, iinfo) | Bload (_, _, _, _, _, iinfo) ->
        if iinfo.visited then (
          count_dce := !count_dce + 1;
          Bnop (Some (def_iinfo ())))
        else ib
    | _ -> ib
  in
  List.iter
    (fun (n, ibf) ->
      let ib = block_simple_dce ibf.entry in
      let ibf' = mk_ibinfo ib ibf.binfo in
      new_code := PTree.set n ibf' !new_code)
    (PTree.elements btl);
  (!new_code, !count_dce)

let btl_block_oracles f =
  let btl_orig = f.fn_code in
  (*debug_flag := true;*)
  debug "BTL Orig Code:\n";
  print_btl_code stderr f.fn_code;
  (*debug_flag := false;*)
  let btl_lcm, gm = proto_test_manual btl_orig f.fn_entrypoint in
  let liveness = analyze_liveness_btl btl_lcm in
  f.fn_info.liveness <- liveness;
  apply_over_function btl_lcm (apply_liveness_info liveness);
  let btl_dce, count_dce = btl_simple_dead_code_elimination btl_lcm in
  let elts = PTree.elements btl_dce in
  (* TODO do we really need this? If so, move it. *)
  find_last_reg_btl elts;
  let (btl_optim, fi), gm = do_schedule btl_dce f.fn_info gm elts in
  (*debug_flag := true;*)
  debug "BTL Optim Code:\n";
  print_btl_code stderr btl_optim;
  print_gluemap gm;
  (*debug_flag := false;*)
  let btl_nosynth = eliminate_synthetic_nodes btl_optim in
  ((btl_nosynth, fi), gm)

