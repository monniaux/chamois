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
open PrepassSchedulingOracleDeps

module IM = Map.Make(Int)

let flatten_blk_basics ibf =
  let ib = ibf.entry in
  let last = ref None in
  let rec traverse_blk ib =
    match ib with
    | BF (_, _) ->
        last := Some ib;
        []
    | Bseq ((Bcond (_, _, _, _, iinfo) as ib1), ib2) -> (
        match iinfo.opt_info with
        | Some _ -> [ ib1 ] @ traverse_blk ib2
        | None ->
            last := Some ib;
            [])
    | Bseq (ib1, ib2) -> traverse_blk ib1 @ traverse_blk ib2
    | _ -> [ ib ]
  in
  let ibl = traverse_blk ib in
  (Array.of_list ibl, !last)

let is_a_cb = function Bcond _ -> true | _ -> false
let is_a_load = function Bload _ -> true | _ -> false

module SI = Set.Make (Int)

let find_array arr n =
  let index = ref None in
  (try
     Array.iteri
       (fun i n' ->
         match !index with
         | Some _ -> raise Exit
         | None -> if n = n' then index := Some i)
       arr
   with Exit -> ());
  get_some @@ !index

let count_cbs bseq olast indexes =
  let current_cbs = ref SI.empty in
  let cbs_above = Hashtbl.create 100 in
  let update_cbs n ib =
    print_btl_inst stderr ib;
    if is_a_cb ib then current_cbs := SI.add indexes.(n) !current_cbs
    else if is_a_load ib then Hashtbl.add cbs_above indexes.(n) !current_cbs
  in
  Array.iteri (fun n ib -> update_cbs n ib) bseq;
  (match olast with
  | Some last -> update_cbs (Array.length bseq) last
  | None -> ());
  cbs_above

let apply_schedule bseq olast positions =
  let bseq_new = Array.map (fun i -> bseq.(i)) positions in
  (if !config.has_non_trapping_loads && !Clflags.option_fnontrap_loads then
   let fmap n = find_array positions n in
   let seq = Array.init (Array.length positions) (fun i -> i) in
   let fseq = Array.map fmap seq in
   let cbs_above_old = count_cbs bseq olast fseq in
   let cbs_above_new = count_cbs bseq_new olast seq in
   Array.iteri
     (fun n ib ->
       let n' = fseq.(n) in
       match ib with
       | Bload (t, a, b, c, d, e) ->
           let set_old = Hashtbl.find cbs_above_old n' in
           let set_new = Hashtbl.find cbs_above_new n' in
           if SI.subset set_old set_new then
             if get_some @@ e.opt_info then
               bseq_new.(n') <- Bload (AST.TRAP, a, b, c, d, e)
             else assert !config.has_non_trapping_loads
       | _ -> ())
     bseq);
  let ibl = Array.to_list bseq_new in
  let rec build_iblock = function
    | [] -> failwith "build_iblock: empty list"
    | [ ib ] -> ( match olast with Some last -> Bseq (ib, last) | None -> ib)
    | ib1 :: ib2 :: k -> Bseq (ib1, build_iblock (ib2 :: k))
  in
  build_iblock ibl

(** the useful one. Returns a hashtable with bindings of shape
 ** [(r,(t, n)], where [r] is a pseudo-register (Registers.reg),
 ** [t] is its class (according to [typing]), and [n] the number of
 ** times it's referenced as an argument in instructions of [seqa] ;
 ** and an array containing the list of regs referenced by each
 ** instruction, with a boolean to know whether it's as arg or dest *)
let reference_counting (seqa : (iblock * Regset.t) array) (out_regs : Regset.t)
    (typing : RTLtyping.regenv) :
    (reg, int * int) Hashtbl.t * (reg * bool) list array =
  let retl = Hashtbl.create 42 in
  let retr = Array.make (Array.length seqa) [] in
  (* retr.(i) : (r, b) -> (r', b') -> ...
   * where b = true if seen as arg, false if seen as dest
   *)
  List.iter
    (fun reg ->
      Hashtbl.add retl reg (Machregsaux.class_of_type (typing reg), 1))
    (Regset.elements out_regs);
  let add_reg reg =
    match Hashtbl.find_opt retl reg with
    | Some (t, n) -> Hashtbl.add retl reg (t, n + 1)
    | None -> Hashtbl.add retl reg (Machregsaux.class_of_type (typing reg), 1)
  in
  let map_true = List.map (fun r -> (r, true)) in
  Array.iteri
    (fun i (ins, _) ->
      match ins with
      | Bop (_, args, dest, _) | Bload (_, _, _, args, dest, _) ->
          List.iter add_reg args;
          retr.(i) <- (dest, false) :: map_true args
      | Bcond (_, args, ibso, _, _) ->
          List.iter add_reg args;
          retr.(i) <- map_true args
      | Bstore (_, _, args, src, _) ->
          List.iter add_reg args;
          add_reg src;
          retr.(i) <- (src, true) :: map_true args
      | BF (Bcall (_, fn, args, dest, _), _) ->
          List.iter add_reg args;
          retr.(i) <-
            (match fn with
            | Datatypes.Coq_inl reg ->
                add_reg reg;
                (dest, false) :: (reg, true) :: map_true args
            | _ -> (dest, false) :: map_true args)
      | BF (Btailcall (_, fn, args), _) ->
          List.iter add_reg args;
          retr.(i) <-
            (match fn with
            | Datatypes.Coq_inl reg ->
                add_reg reg;
                (reg, true) :: map_true args
            | _ -> map_true args)
      | BF (Bbuiltin (_, args, dest, _), _) ->
          let rec bar = function
            | AST.BA r ->
                add_reg r;
                retr.(i) <- (r, true) :: retr.(i)
            | AST.BA_splitlong (hi, lo) | AST.BA_addptr (hi, lo) ->
                bar hi;
                bar lo
            | _ -> ()
          in
          List.iter bar args;
          let rec bad = function
            | AST.BR r -> retr.(i) <- (r, false) :: retr.(i)
            | AST.BR_splitlong (hi, lo) ->
                bad hi;
                bad lo
            | _ -> ()
          in
          bad dest
      | BF (Bjumptable (reg, _), _) | BF (Breturn (Some reg), _) ->
          add_reg reg;
          retr.(i) <- [ (reg, true) ]
      | _ -> ())
    seqa;
  (* print_string "mentions\n";
   * Array.iteri (fun i l ->
   *     print_int i;
   *     print_string ": [";
   *     List.iter (fun (r, b) ->
   *         print_int (Camlcoq.P.to_int r);
   *         print_string ":";
   *         print_string (if b then "a:" else "d");
   *         if b then print_int (snd (Hashtbl.find retl r));
   *         print_string ", "
   *       ) l;
   *     print_string "]\n";
   *     flush stdout;
   *   ) retr; *)
  (retl, retr)

let get_live_regs_entry seqa ibf btl =
  if !Clflags.option_debug_compcert > 6 then debug_flag := true;
  let ret =
    Array.fold_right
      (fun (ins, liveins) regset_i ->
        let regset = Regset.union liveins regset_i in
        match ins with
        | Bnop _ -> regset
        | Bop (_, args, dest, _) | Bload (_, _, _, args, dest, _) ->
            List.fold_left
              (fun set reg -> Regset.add reg set)
              (Regset.remove dest regset)
              args
        | Bstore (_, _, args, src, _) ->
            List.fold_left
              (fun set reg -> Regset.add reg set)
              (Regset.add src regset) args
        | BF (Bcall (_, fn, args, dest, _), _) ->
            List.fold_left
              (fun set reg -> Regset.add reg set)
              ((match fn with
               | Datatypes.Coq_inl reg -> Regset.add reg
               | Datatypes.Coq_inr _ -> fun x -> x)
                 (Regset.remove dest regset))
              args
        | BF (Btailcall (_, fn, args), _) ->
            List.fold_left
              (fun set reg -> Regset.add reg set)
              (match fn with
              | Datatypes.Coq_inl reg -> Regset.add reg regset
              | Datatypes.Coq_inr _ -> regset)
              args
        | BF (Bbuiltin (_, args, dest, _), _) ->
            List.fold_left
              (fun set arg ->
                let rec add reg set =
                  match reg with
                  | AST.BA r -> Regset.add r set
                  | AST.BA_splitlong (hi, lo) | AST.BA_addptr (hi, lo) ->
                      add hi (add lo set)
                  | _ -> set
                in
                add arg set)
              (let rec rem dest set =
                 match dest with
                 | AST.BR r -> Regset.remove r set
                 | AST.BR_splitlong (hi, lo) -> rem hi (rem lo set)
                 | _ -> set
               in
               rem dest regset)
              args
        | BF (Bjumptable (reg, _), _) | BF (Breturn (Some reg), _) ->
            Regset.add reg regset
        | Bcond (_, args, _, _, _) ->
            List.fold_left (fun set reg -> Regset.add reg set) regset args
        | _ -> regset)
      seqa ibf.binfo.s_output_regs
  in
  debug "live in regs: ";
  print_regset ret;
  debug "\n";
  debug_flag := false;
  ret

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

let schedule_get_positions seqa btl ibf live_regs_entry typing ifliftopt =
  (* move this outside ? *)
  let refcount = reference_counting seqa ibf.binfo.s_output_regs typing in
  schedule_sequence seqa btl live_regs_entry typing refcount ifliftopt

let compute_compense_makespan bseq =
  let opweights = OpWeights.get_opweights () in
  List.fold_left (fun n inst ->
      n + (match inst with
      | Bop (op, args, _, _) ->
          opweights.latency_of_op op (List.length args)
      | Bload (trap, chunk, addr, args, _, _) ->
          opweights.latency_of_load trap chunk addr (List.length args)
      | Bstore (_, _, _, _, _) -> 1
      | _ -> 0)) 0 bseq

let if_lift n ibf btl typing =
  if not !Clflags.option_if_lift || not !Clflags.option_fprepass then btl else
  (* scheduling for two policies:
   * - one reference schedule (Compare), the schedule is constrained with register
   *   liveness for outer blocks
   * - impossible schedules (Ignore_Liveness), the scheduler is not constrained with register
   *   liveness for outer blocks. Input mem for Bcond instructions are constrained
   *   with a latency of 0 *)
  let move_pol = match !Clflags.option_if_lift_pol with
  | "movstores" -> Move_Stores
  | "passlive" -> Ignore_Liveness
  | s -> failwith ("unknown if-lifting policy: " ^ s) in

  let bseq, olast = flatten_blk_basics ibf in
  let seqa = Array.map (fun inst -> (inst, get_liveins inst)) bseq in
  let live_regs_entry = get_live_regs_entry seqa ibf btl in

  let sched_iflifted = schedule_get_positions seqa btl ibf live_regs_entry typing move_pol in
  let sched_ref = schedule_get_positions seqa btl ibf live_regs_entry typing Default in

  let btl' = match sched_ref, sched_iflifted with
  | Some (pr, sr), Some (pi, si) ->
      let ibf_ref = { entry = apply_schedule bseq olast pr; binfo = ibf.binfo } in
      (* If schedule gives same score, give the non-if-lifted one *)
      if (sr - si = 0) then
        (PTree.set n ibf_ref btl)
      else
      let ibf_iflifted = { entry = apply_schedule bseq olast pi; binfo = ibf.binfo } in
     
      (* construct (i -> (i_ref, i_iflift)) array *)
      let index_of e a =
        let rec index_of e a i =
          if i >= Array.length a then None
          else if e = a.(i) then Some i
          else index_of e a (i + 1) in
        index_of e a 0 in
      let get_i = Array.mapi (fun i _ -> (get_some @@ (index_of i pr), get_some @@ (index_of i pi))) bseq in

      (* searching for illegal moves *)
      let illegal_moves = ref IM.empty in
      Array.iteri (fun i_cond inst ->
        match inst with
        | Bcond (_, _, _, _, _) ->
            let i_se, i_se' = get_i.(i_cond) in
            for i = 0 to (Array.length bseq) - 1 do
              let i_sched = pr.(i) in
              let sched_inst = bseq.(i_sched) in
              let i_dep, i_dep' = get_i.(i_sched) in
              if i_dep < i_se && i_dep' > i_se' then
                illegal_moves := IM.add i_cond 
                  (match (IM.find_opt i_cond !illegal_moves) with
                  | Some l -> sched_inst::l
                  | None -> [sched_inst]) !illegal_moves;
            done;
        | _ -> ()
      ) bseq;

      (* ratio compute *)
      let ratio = !Clflags.option_if_lift_ratio in
      if ratio > 0 && (
        let gain = sr - si in
        let total_compense_code = IM.fold (fun _ l tl -> tl @ l) !illegal_moves [] in
        let duplicated_code_length = compute_compense_makespan total_compense_code in
        if gain * ratio < duplicated_code_length then (
          debug_flag := true;
          debug "duplicated code ratio is greater, not applying if-lifting (gain:%d, length=%d)\n"
            gain duplicated_code_length;
          debug_flag := false;
          true)
        else false) then
          btl
      else

      let get_dest inst =
        match inst with
        | Bop (_, _, dest, _)
        | Bload (_, _, _, _, dest, _) -> Some dest
        | Bnop _ | Bstore (_, _, _, _, _) -> None
        | _ -> failwith "if_lift: cannot get dest reg" in
      let get_args inst =
        match inst with 
        | Bop (_, args, _, _)
        | Bload (_, _, _, args, _, _) ->
            args
        | Bstore (_, _, args, src, _) ->
            (src :: args)
        | _ -> [] in
      let new_inst inst =
        match inst with
        | Bnop None ->
            Bnop None
        | Bnop (Some _) ->
            Bnop (Some (mk_iinfo undef_node None))
        | Bop (op, args, dest, _) ->
            Bop (op, args, dest, mk_iinfo undef_node None)
        | Bload (trap, chunk, addr, args, dest, iinfo) ->
            Bload (trap, chunk, addr, args, dest, mk_iinfo undef_node iinfo.opt_info)
        | Bstore (chunk, addr, args, src, _) ->
            Bstore (chunk, addr, args, src, mk_iinfo undef_node None)
        | _ -> failwith "if_lift: illegal move instruction type" in

      (* build compense blocks *)
      let compense_blocks = IM.fold (fun n l compense_blocks ->
        let next_block block inst =
          match block with
          | Some block ->
              Some (Bseq (new_inst inst, block))
          | None ->
              Some (new_inst inst) in
        let cond_inst, liveins = seqa.(n) in
        let used, block = List.fold_left (fun (used, block) inst ->
          let dest = get_dest inst in
          let args = get_args inst in
          match dest with
          | Some dest ->
              if Regset.mem dest used then
                List.fold_left (fun m r -> Regset.add r m) (Regset.remove dest used) args,
                next_block block inst
              else
                used, block
          | None ->
              List.fold_left (fun m r -> Regset.add r m) used args, next_block block inst)
          (Regset.fold (fun r m -> Regset.add r m) liveins Regset.empty, None) l in
        match block with
        | Some b ->
          (* reschedule block *)
          let b = if !Clflags.option_schedule_compense then
            let ibf = { entry = b; binfo = ibf.binfo } in
            let bseq, olast = flatten_blk_basics ibf in
            let seqa = Array.map (fun inst -> (inst, get_liveins inst)) bseq in
            let live_regs_entry = get_live_regs_entry seqa ibf btl in
            let refcount =
              reference_counting seqa ibf.binfo.s_output_regs typing
            in
            match
              schedule_sequence seqa btl live_regs_entry typing refcount Default
            with
            | Some (positions, _) ->
                apply_schedule bseq olast positions
            | None -> b
          else b in
          IM.add (get_inumb false cond_inst) b compense_blocks
        | None -> compense_blocks 
      ) !illegal_moves IM.empty in

      (*debug_flag := true;*)
      if (IM.cardinal compense_blocks > 0) then
      (debug "default schedule makespan: %d\n" sr;
      debug " iflift schedule makespan: %d\n" si);
      IM.iter (fun i b -> debug "block %d:" i; print_btl_block stderr { entry = b; binfo = ibf.binfo } n) compense_blocks;
      (*debug_flag := false;*)

      let rec insert_last add code =
        match code with
        | Bseq (ib1, ib2) -> Bseq (ib1, insert_last add ib2)
        | _ -> Bseq (code, add) in

      (* rebuild if_lifted block *)
      let rec rebuild_iflifted ib =
        match ib with
        | Bcond (cond, args, ifso, ifnot, iinfo) ->
            (match IM.find_opt iinfo.inumb compense_blocks with
            | Some block -> 
                Bcond (cond, args, (insert_last ifso block), ifnot, iinfo)
            | None -> ib)
        | Bseq (ib1, ib2) ->
            Bseq (rebuild_iflifted ib1, rebuild_iflifted ib2)
        | _ -> ib in
   
      let ibf_iflifted = { entry = rebuild_iflifted ibf_iflifted.entry; binfo = ibf_iflifted.binfo } in

      (*debug_flag := true;*)
      debug "Default schedule\n";
      print_btl_block stderr ibf_ref n;
      debug "Ignore_Liveness schedule\n";
      print_btl_block stderr ibf_iflifted n;
      (*debug_flag := false;*)

      (PTree.set n ibf_iflifted btl)
  | Some (pr, sr), None ->
      debug "if_lift: schedule for if lifting is not possible, keeping default schedule\n";
      let ibf_ref = { entry = apply_schedule bseq olast pr; binfo = ibf.binfo } in
      (PTree.set n ibf_ref btl)
  | _ ->
      debug "if_lift: no schedule applied\n";
      btl in
  
  (* turn all loads nontrap again because apply schedule reverted them *)
  btl'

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

