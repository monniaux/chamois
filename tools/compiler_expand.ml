(*
The Compcert verified compiler

Compiler.vexpand -> Compiler.v

Expand the list of RTL compiler passes into Compiler.v

David Monniaux, CNRS, VERIMAG
 *)

type is_partial = TOTAL | PARTIAL;;
type print_result = Noprint | Print of string;;
type when_triggered = Always | Option of string;;
type needs_require = Require | NoRequire;;

let rtl_tunneling = PARTIAL, Always, Require, (Some "RTL Branch Tunneling"), "RTLTunneling"

(* FIXME - The gestion of NoRequire is a bit ugly right now. *)
let rtl_passes =
[|
PARTIAL, (Option "intra_cfc"), Require, (Some "Control Flow Checking"), "CFC";
TOTAL, (Option "intra_cfc"), Require, (Some "Post-CFC Observe Expansion"), "ExpandObserve";
PARTIAL, (Option "inter_cfc"), Require, (Some "Inter-Procedural Control Flow Checking"), "IPCFC";
TOTAL, (Option "optim_tailcalls"), Require, (Some "Tail calls"), "Tailcall";
PARTIAL, (Option "optim_tailrec"), Require, (Some "Tail recursion"), "Tailrec";
PARTIAL, Always, Require, (Some "Inlining"), "Inlining";
TOTAL, (Option "profile_arcs"), Require, (Some "Profiling insertion"), "Profiling";
TOTAL, (Option "branch_probabilities"), Require, (Some "Profiling use"), "ProfilingExploit";
TOTAL, Always, Require, (Some "Renumbering"), "Renumber";
PARTIAL, (Option "optim_CSE"), Require, (Some "CSE"), "CSE";
PARTIAL, Always, NoRequire, (Some "Static Prediction + inverting conditions"), "Staticpredict";
PARTIAL, Always, NoRequire, (Some "Unrolling one iteration out of innermost loops"), "Unrollsingle";
TOTAL, Always, NoRequire, (Some "Renumbering pre tail duplication"), "Renumber";
PARTIAL, Always, NoRequire, (Some "Performing tail duplication"), "Tailduplicate";
TOTAL, Always, NoRequire, (Some "Renumbering pre unrolling"), "Renumber";
PARTIAL, Always, NoRequire, (Some "Unrolling the body of innermost loops"), "Unrollbody";
TOTAL, Always, NoRequire, (Some "Renumbering pre rotate"), "Renumber";
PARTIAL, Always, NoRequire, (Some "Loop Rotate"), "Looprotate";
TOTAL, Always, NoRequire, (Some "Renumbering pre constprop"), "Renumber";
TOTAL, (Option "optim_constprop"), Require, (Some "Constant propagation"), "Constprop";
TOTAL, (Option "optim_intervalprop"), Require, (Some "Interval propagation"), "Intervalprop";
PARTIAL, (Option "optim_lct_promote"), NoRequire, (Some "Int promotion"), "BTL_IntPromotionpasses";
TOTAL, Always, NoRequire, (Some "Renumbering pre CSE"), "Renumber";
PARTIAL, (Option "optim_CSE"), Require, (Some "CSE"), "CSE";
TOTAL, (Option "optim_CSE2"), Require, (Some "CSE2"), "CSE2";
PARTIAL, (Option "optim_CSE3"), Require, (Some "CSE3"), "CSE3";
TOTAL, (Option "optim_CSE3"), Require, (Some "Kill useless moves after CSE3"), "KillUselessMoves";
TOTAL, (Option "optim_forward_moves"), Require, (Some "Forwarding moves"), "ForwardMoves";
PARTIAL, (Option "optim_redundancy"), Require, (Some "Redundancy elimination"), "Deadcode";
rtl_tunneling;
TOTAL, (Option "all_loads_nontrap"), Require, None, "Allnontrap";
TOTAL, (Option "stack_protector"), Require, (Some "Canary"), "Canary";
TOTAL, (Option "stack_protector"), Require, (Some "Post-canary renumber"), "Renumber";
PARTIAL, Always, Require, (Some "Unused globals"), "Unusedglob";
|];;

let btl_passes =
[|
  TOTAL, (Option "btl_bb"), NoRequire, (Some "Renumbering pre BTL (BB)"), "Renumber";
  PARTIAL, (Option "btl_bb"), NoRequire, (Some "BTL BBpasses"), "BTL_BBpasses";
  PARTIAL, (Option "lct_tun"), NoRequire, (Some "RTL Tunneling post LCT"), "RTLTunneling";
  TOTAL, (Option "btl_sb"), NoRequire, (Some "Renumbering pre Duplicate Loads"), "Renumber";
  PARTIAL, (Option "dup_loads"), NoRequire, (Some "Duplicate Loads"), "BTL_SBsecupasses";
  TOTAL, (Option "optim_constprop2"), NoRequire, (Some "Post-BTL constant propagation"), "Constprop";
  TOTAL, (Option "btl_sb"), NoRequire, (Some "Renumbering pre BTL (SB)"), "Renumber";
  PARTIAL, (Option "btl_sb"), NoRequire, (Some "BTL SBpasses"), "BTL_SBpasses";
  TOTAL, Always, NoRequire, (Some "Renumbering pre BTL (memcpy fusion)"), "Renumber";
  PARTIAL, (Option "optim_memcpy_fusion"), NoRequire, (Some "BTL Memcpy Fusion"), "BTL_MemcpyFusionPass";
  TOTAL, (Option "optim_constprop2"), NoRequire, (Some "Post-MemcpyFusion constant propagation"), "Constprop";
  TOTAL, Always, NoRequire, (Some "Renumbering pre BTL (memcpy expansion)"), "Renumber";
  PARTIAL, (Option "optim_memcpy_expanse"), NoRequire, (Some "BTL Memcpy Expansion"), "BTL_MemcpyExpansionPass";
  TOTAL, (Option "optim_forward_moves"), Require, (Some "Forwarding moves post scheduling"), "ForwardMoves";
|];;

let post_btl_passes =
[|
  TOTAL, (Option "final_renumber"), NoRequire, (Some "Final renumber"), "Renumber", Noprint;
  PARTIAL, Always, Require, (Some "Register allocation"), "Allocation", (Print "LTL 1");
  PARTIAL, Always, Require, (Some "LTL Branch tunneling"), "LTLTunneling", (Print "LTL 2");
  PARTIAL, Always, Require, (Some "CFG linearization"), "Linearize", Noprint;
  TOTAL, Always, Require, (Some "Label cleanup"), "CleanupLabels", Noprint;
  PARTIAL, (Option "debug"), Require, (Some "Debugging info for local variables"), "Debugvar", Noprint;
  PARTIAL, Always, Require, (Some "Mach generation"), "Stacking", (Print "Mach")
|];;

let add_printer_to_passes printer_string parray offset =
  Array.mapi
   (fun i (a,b,r,c,d) -> (a,b,r,c,d, Print (Printf.sprintf printer_string (offset+i+1))))
   parray

let all_passes =
  Array.concat
    [add_printer_to_passes "RTL %d" rtl_passes 0;
     add_printer_to_passes "RTL %d" btl_passes (Array.length rtl_passes);
     post_btl_passes];;

let totality = function TOTAL -> "total" | PARTIAL -> "partial";;

let print_rtl_require oc =
  Array.iter (fun (partial, trigger, require, time_label, pass_name, printing) ->
      match require with Require -> 
        Printf.fprintf oc "Require %s.\n" pass_name
      | _ -> ()
    ) all_passes;;

let print_rtl_require_proof oc =
  Array.iter (fun (partial, trigger, require, time_label, pass_name, printing) ->
      match require with Require -> 
      Printf.fprintf oc "Require %sproof.\n" pass_name
      | _ -> ()
    ) all_passes;;

let print_rtl_transf oc =
  Array.iteri
    (fun i (partial, trigger, require, time_label, pass_name, printing) ->
      output_string oc (match partial with
                        | TOTAL -> "   @@ "
                        | PARTIAL -> "  @@@ ");
      (match trigger with
       | Always -> ()
       | Option s ->
          Printf.fprintf oc "%s_if Compopts.%s " (totality partial) s);
      output_char oc '(';
      (match time_label with
       | None -> ()
       | Some s ->
          Printf.fprintf oc "time \"%s\" " s);
      Printf.fprintf oc "%s.transf_program)\n" pass_name;
      (match printing with
       | Noprint -> ()
       | Print s ->
           Printf.fprintf oc "   @@ print (print_%s)\n" s)
    ) all_passes;;

let print_rtl_mkpass oc =
  Array.iter (fun (partial, trigger, require, time_label, pass_name, printing) ->
      output_string oc "  ::: mkpass (";
      (match trigger with
       | Always -> ()
       | Option s ->
          Printf.fprintf oc "match_if Compopts.%s " s);
      Printf.fprintf oc "%sproof.match_prog)\n" pass_name)
    all_passes;;

let print_if kind oc = function
  | Always -> ()
  | Option s -> Printf.fprintf oc "%s_if %s " kind s;;

let numbering_base = 7
                   
let print_rtl_proof oc =
  Array.iteri (fun i (partial, trigger, require, time_label, pass_name, printing) ->
      let j = i+numbering_base in
      match partial with
      | TOTAL ->
         Printf.fprintf oc "set (p%d := %a%s.transf_program p%d) in *.\n"
           j (print_if "total") trigger pass_name (pred j)
      | PARTIAL ->
         Printf.fprintf oc "destruct (%a%s.transf_program p%d) as [p%d|e] eqn:P%d; cbn in T; try discriminate.\n"
           (print_if "partial") trigger pass_name (pred j) j j)
    all_passes;;

let print_rtl_proof2 oc =
  Array.iteri (fun i (partial, trigger, require, time_label, pass_name, printing) ->
      let j = i+numbering_base in
      Printf.fprintf oc "  exists p%d; split. " j;
      (match trigger with
       | Always -> ()
       | Option _ ->
          (match partial with
           | TOTAL -> output_string oc "apply total_if_match. "
           | PARTIAL -> output_string oc "eapply partial_if_match; eauto. "));
      Printf.fprintf oc "apply %sproof.transf_program_match; auto.\n" pass_name)
    all_passes;;

let print_forward_simulations oc parray =
  Array.iter (fun (partial, trigger, require, time_label, pass_name) ->
      output_string oc "  eapply compose_forward_simulations.\n    ";
      (match trigger with
       | Always -> ()
       | Option s -> output_string oc "eapply match_if_simulation. eassumption. ");
      Printf.fprintf oc "eapply %sproof.transf_program_correct; eassumption." pass_name
    )
    parray;;

if (Array.length Sys.argv)<>3
then exit 1;;

let filename_in = Sys.argv.(1) and filename_out = Sys.argv.(2) in
    let ic = open_in filename_in and oc = open_out filename_out in
    try
      while true
      do
        match input_line ic with
        | "EXPAND_RTL_TRANSF_PROGRAM" ->
           print_rtl_transf oc
        | "EXPAND_RTL_REQUIRE" ->
           print_rtl_require oc
        | "EXPAND_RTL_REQUIRE_PROOF" ->
           print_rtl_require_proof oc
        | "EXPAND_RTL_MKPASS" ->
           print_rtl_mkpass oc
        | "EXPAND_RTL_PROOF" ->
           print_rtl_proof oc
        | "EXPAND_RTL_PROOF2" ->
           print_rtl_proof2 oc
        | "EXPAND_ASM_SEMANTICS" ->
           Printf.fprintf oc "    (Asm.semantics p%d)\n"
             ((Array.length all_passes) + 7)
        | "EXPAND_RTL_FORWARD_SIMULATIONS" ->
           print_forward_simulations oc (Array.append rtl_passes btl_passes)
        | line -> (output_string oc line;
                   output_char oc '\n')
      done
    with End_of_file ->
      (close_in ic; close_out oc);;
