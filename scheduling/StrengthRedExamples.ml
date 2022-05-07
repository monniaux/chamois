open Op
open BTL
open RTLcommonaux
open BTLcommonaux
open Maps
open Camlcoq
open AST
open! Integers
(*open DebugPrint*)
(*open StrengthRedCore*)

(* Example from Knoop et al.
 * c=1
 * a=2
 * b=3
 * x=4
 * y=5
 * z=6
 *)
let example_motion_1 =
  let ex = ref PTree.empty in
  let ib1 = mk_ibinfo (Bseq (Bcond (Ccompimm (Cgt, Z.of_sint 0), [ i2p 1 ], BF (Bgoto (i2p 2), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 3), def_iinfo()))) (def_binfo()) in
  let ib2 = mk_ibinfo (Bseq (Bop (Omove, [ i2p 1 ], i2p 2, def_iinfo()),
                       Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 4, def_iinfo()),
                             BF (Bgoto (i2p 3), def_iinfo())))) (def_binfo()) in
  let ib3 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 4), def_iinfo()))) (def_binfo()) in
  let ib4 = mk_ibinfo (Bseq (Bcond (Ccompimm (Clt, Z.of_sint 100), [ i2p 4 ], BF (Bgoto (i2p 5), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 6), def_iinfo()))) (def_binfo()) in
  let ib5 = mk_ibinfo (Bseq (Bcond (Ccompimm (Clt, Z.of_sint 20), [ i2p 4 ], BF (Bgoto (i2p 7), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 8), def_iinfo()))) (def_binfo()) in
  let ib6 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 16), def_iinfo()))) (def_binfo()) in
  let ib7 = mk_ibinfo (Bseq (Bcond (Ccomp Ceq, [ i2p 4; i2p 5 ], BF (Bgoto (i2p 9), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 10), def_iinfo()))) (def_binfo()) in
  let ib8 = mk_ibinfo (Bseq (Bcond (Ccomp Clt, [ i2p 5; i2p 1 ], BF (Bgoto (i2p 11), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 12), def_iinfo()))) (def_binfo()) in
  let ib9 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 13), def_iinfo()))) (def_binfo()) in
  let ib10 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 5, def_iinfo()),
                              BF (Bgoto (i2p 7), def_iinfo()))) (def_binfo()) in
  let ib11 = mk_ibinfo (Bseq (Bcond (Ccomp Clt, [ i2p 2; i2p 3 ], BF (Bgoto (i2p 14), def_iinfo()), Bnop None, def_iinfo()),
                              BF (Bgoto (i2p 15), def_iinfo()))) (def_binfo()) in
  let ib12 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                              BF (Bgoto (i2p 8), def_iinfo()))) (def_binfo()) in
  let ib13 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 6, def_iinfo()),
                              BF (Bgoto (i2p 16), def_iinfo()))) (def_binfo()) in
  let ib14 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 5, def_iinfo()),
                              BF (Bgoto (i2p 9), def_iinfo()))) (def_binfo()) in
  let ib15 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 4, def_iinfo()),
                              BF (Bgoto (i2p 16), def_iinfo()))) (def_binfo()) in
  let ib16 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                              BF (Breturn None, def_iinfo()))) (def_binfo()) in
  ex := PTree.set (i2p 1) ib1 !ex |> PTree.set (i2p 2) ib2 |> PTree.set (i2p 3) ib3 |>
        PTree.set (i2p 4) ib4 |> PTree.set (i2p 5) ib5 |> PTree.set (i2p 6) ib6 |>
        PTree.set (i2p 7) ib7 |> PTree.set (i2p 8) ib8 |> PTree.set (i2p 9) ib9 |>
        PTree.set (i2p 10) ib10 |> PTree.set (i2p 11) ib11 |> PTree.set (i2p 12) ib12 |>
        PTree.set (i2p 13) ib13 |> PTree.set (i2p 14) ib14 |> PTree.set (i2p 15) ib15 |>
        PTree.set (i2p 16) ib16;
  mk_function (mk_finfo (fun r -> Tany64) PTree.empty) BTL_Invariants.gm_empty
    { sig_args = []; sig_res = Tvoid; sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false } }
    [ i2p 1; i2p 2; i2p 3; i2p 4; i2p 5 ] (Z.of_sint 0) !ex (i2p 1)

let example_motion_2 =
  let ex = ref PTree.empty in
  let ib1 = mk_ibinfo (Bseq (Bcond (Ccompimm (Cgt, Z.of_sint 0), [ i2p 1 ], BF (Bgoto (i2p 2), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 3), def_iinfo()))) (def_binfo()) in
  let ib2 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 5, def_iinfo()),
                       Bseq (Bop (Omove, [ i2p 1 ], i2p 2, def_iinfo()),
                       Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 4, def_iinfo()),
                             BF (Bgoto (i2p 4), def_iinfo()))))) (def_binfo()) in
  let ib3 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 4), def_iinfo()))) (def_binfo()) in
  let ib4 = mk_ibinfo (Bseq (Bcond (Ccompimm (Clt, Z.of_sint 100), [ i2p 4 ], BF (Bgoto (i2p 5), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 6), def_iinfo()))) (def_binfo()) in
  let ib5 = mk_ibinfo (Bseq (Bcond (Ccompimm (Clt, Z.of_sint 20), [ i2p 4 ],
                                    BF (Bgoto (i2p 7), def_iinfo()), Bnop None, def_iinfo()), BF (Bgoto (i2p 8), def_iinfo()))) (def_binfo()) in
  let ib6 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 19), def_iinfo()))) (def_binfo()) in
  let ib7 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 9), def_iinfo()))) (def_binfo()) in
  let ib8 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 12), def_iinfo()))) (def_binfo()) in
  let ib9 = mk_ibinfo (Bseq (Bcond (Ccomp Ceq, [ i2p 4; i2p 5 ], BF (Bgoto (i2p 10), def_iinfo()), Bnop None, def_iinfo()),
                             BF (Bgoto (i2p 11), def_iinfo()))) (def_binfo()) in
  let ib10 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                             BF (Bgoto (i2p 13), def_iinfo()))) (def_binfo()) in
  let ib11 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 5, def_iinfo()),
                              BF (Bgoto (i2p 9), def_iinfo()))) (def_binfo()) in
  let ib12 = mk_ibinfo (Bseq (Bcond (Ccomp Clt, [ i2p 5; i2p 1 ], BF (Bgoto (i2p 14), def_iinfo()), Bnop None, def_iinfo()),
                              BF (Bgoto (i2p 15), def_iinfo()))) (def_binfo()) in
  let ib13 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 6, def_iinfo()),
                        Bseq (Bop (Omove, [ i2p 1 ], i2p 2, def_iinfo()),
                              BF (Bgoto (i2p 16), def_iinfo())))) (def_binfo()) in
  let ib14 = mk_ibinfo (Bseq (Bcond (Ccomp Clt, [ i2p 2; i2p 3 ], BF (Bgoto (i2p 17), def_iinfo()), Bnop None, def_iinfo()),
                              BF (Bgoto (i2p 18), def_iinfo()))) (def_binfo()) in
  let ib15 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                              BF (Bgoto (i2p 12), def_iinfo()))) (def_binfo()) in
  let ib16 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 4, def_iinfo()),
                              BF (Bgoto (i2p 19), def_iinfo()))) (def_binfo()) in
  let ib17 = mk_ibinfo (Bseq (Bop (Oadd, [ i2p 2; i2p 3 ], i2p 5, def_iinfo()),
                              BF (Bgoto (i2p 13), def_iinfo()))) (def_binfo()) in
  let ib18 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                              BF (Bgoto (i2p 16), def_iinfo()))) (def_binfo()) in
  let ib19 = mk_ibinfo (Bseq (Bnop (Some (def_iinfo())),
                              BF (Breturn None, def_iinfo()))) (def_binfo()) in
  ex := PTree.set (i2p 1) ib1 !ex |> PTree.set (i2p 2) ib2 |> PTree.set (i2p 3) ib3 |>
        PTree.set (i2p 4) ib4 |> PTree.set (i2p 5) ib5 |> PTree.set (i2p 6) ib6 |>
        PTree.set (i2p 7) ib7 |> PTree.set (i2p 8) ib8 |> PTree.set (i2p 9) ib9 |>
        PTree.set (i2p 10) ib10 |> PTree.set (i2p 11) ib11 |> PTree.set (i2p 12) ib12 |>
        PTree.set (i2p 13) ib13 |> PTree.set (i2p 14) ib14 |> PTree.set (i2p 15) ib15 |>
        PTree.set (i2p 16) ib16 |> PTree.set (i2p 17) ib17 |> PTree.set (i2p 18) ib18 |>
        PTree.set (i2p 19) ib19;
  mk_function (mk_finfo (fun r -> Tany64) PTree.empty) BTL_Invariants.gm_empty
    { sig_args = []; sig_res = Tvoid; sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false } }
    [] (Z.of_sint 0) !ex (i2p 1)

(*
let example_load_avoidable =
  let ex = ref PTree.empty in
  ex := PTree.set (i2p 1) (Icond (Ccompimm (Cgt, Z.of_sint 0), [ i2p 1 ], i2p 2, i2p 4, None)) !ex;
  ex := PTree.set (i2p 2) (Iop (Omove, [ i2p 1 ], i2p 2, i2p 3)) !ex;
  ex := PTree.set (i2p 3) (Iload (TRAP, Mint64, Aindexed (Z.of_sint 0), [ i2p 1 ], i2p 4, i2p 5)) !ex;
  ex := PTree.set (i2p 4) (Inop (i2p 5)) !ex;
  ex := PTree.set (i2p 5) (Icond (Ccompimm (Clt, Z.of_sint 100), [ i2p 4 ], i2p 6, i2p 7, None)) !ex;
  ex := PTree.set (i2p 6) (Icond (Ccompimm (Clt, Z.of_sint 20), [ i2p 4 ], i2p 8, i2p 9, None)) !ex;
  ex := PTree.set (i2p 7) (Inop (i2p 19)) !ex;
  ex := PTree.set (i2p 8) (Inop (i2p 11)) !ex;
  ex := PTree.set (i2p 9) (Inop (i2p 12)) !ex;
  ex := PTree.set (i2p 10) (Iload (TRAP, Mint64, Aindexed (Z.of_sint 0), [ i2p 1 ], i2p 5, i2p 11)) !ex;
  ex := PTree.set (i2p 11) (Icond (Ccomp Ceq, [ i2p 4; i2p 5 ], i2p 14, i2p 10, None)) !ex;
  ex := PTree.set (i2p 12) (Icond (Ccomp Clt, [ i2p 5; i2p 1 ], i2p 15, i2p 13, None)) !ex;
  ex := PTree.set (i2p 13) (Inop (i2p 12)) !ex;
  ex := PTree.set (i2p 14) (Inop (i2p 18)) !ex;
  ex := PTree.set (i2p 15) (Icond (Ccomp Clt, [ i2p 2; i2p 3 ], i2p 16, i2p 17, None)) !ex;
  ex := PTree.set (i2p 16) (Iload (TRAP, Mint64, Aindexed (Z.of_sint 0), [ i2p 1 ], i2p 5, i2p 18)) !ex;
  ex := PTree.set (i2p 17) (Iload (TRAP, Mint64, Aindexed (Z.of_sint 0), [ i2p 1 ], i2p 4, i2p 19)) !ex;
  ex := PTree.set (i2p 18) (Iload (TRAP, Mint64, Aindexed (Z.of_sint 0), [ i2p 1 ], i2p 6, i2p 19)) !ex;
  ex := PTree.set (i2p 19) (Ireturn None) !ex;
  {
    fn_sig =
      {
        sig_args = [];
        sig_res = Tvoid;
        sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false };
      };
    fn_params = [ i2p 1; i2p 2; i2p 3; i2p 4; i2p 5 ];
    fn_stacksize = Z.of_sint 0;
    fn_code = !ex;
    fn_entrypoint = i2p 1;
  }

(* Example from Knoop et al.
 * i=1
 * v=2
 * m=3
 * c=4
 * x=5
 * y=6
 * z=7
 *)
let example_earliest =
  let ex = ref PTree.empty in
  ex := PTree.set (i2p 1) (Iop (Ointconst (Z.of_sint 0), [], i2p 1, i2p 2)) !ex;
  ex :=
    PTree.set (i2p 2)
      (Icond (Ccompimm (Clt, Z.of_sint 10), [ i2p 2 ], i2p 3, i2p 4, None))
      !ex;
  ex := PTree.set (i2p 3) (Inop (i2p 6)) !ex;
  ex :=
    PTree.set (i2p 4)
      (Icond (Ccompimm (Cgt, Z.of_sint 5), [ i2p 2 ], i2p 7, i2p 5, None))
      !ex;
  ex := PTree.set (i2p 5) (Inop (i2p 8)) !ex;
  ex := PTree.set (i2p 6) (Iop (Odiv, [ i2p 2; i2p 3 ], i2p 2, i2p 9)) !ex;
  ex := PTree.set (i2p 7) (Inop (i2p 10)) !ex;
  ex := PTree.set (i2p 8) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 5, i2p 10)) !ex;
  ex := PTree.set (i2p 9) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 6, i2p 12)) !ex;
  ex :=
    PTree.set (i2p 10)
      (Icond (Ccomp Cgt, [ i2p 5; i2p 2 ], i2p 11, i2p 14, None))
      !ex;
  ex := PTree.set (i2p 11) (Inop (i2p 12)) !ex;
  ex := PTree.set (i2p 12) (Inop (i2p 13)) !ex;
  ex := PTree.set (i2p 13) (Iop (Omul, [ i2p 2; i2p 4 ], i2p 7, i2p 14)) !ex;
  ex := PTree.set (i2p 14) (Ireturn None) !ex;
  {
    fn_sig =
      {
        sig_args = [];
        sig_res = Tvoid;
        sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false };
      };
    fn_params = [ i2p 2; i2p 3; i2p 4 ];
    fn_stacksize = Z.of_sint 0;
    fn_code = !ex;
    fn_entrypoint = i2p 1;
  }

let map_example_knoop_nbr = function
  | 1 -> 3
  | 2 -> 9
  | 3 -> 6
  | 4 -> 12
  | 5 -> 15
  | 6 -> 7
  | 7 -> 4
  | 8 -> 18
  | 9 -> 22
  | 10 -> 22
  | 11 -> 21
  | 12 -> 20
  | 13 -> 19
  | 14 -> 19
  | 15 -> 17
  | 16 -> 17
  | 17 -> 10
  | 18 -> 16
  | 19 -> 16
  | 20 -> 13
  | 21 -> 14
  | 22 -> 11
  | 23 -> 8
  | 24 -> 5
  | 25 -> 5
  | 26 -> 2
  | 27 -> 1
  | 28 -> 1
  | _ -> failwith "map_example_knoop_nbr: id doesn't exist"

let check_example_knoop_result cand =
  let bf = (fun b l -> if b then 1::l else 0::l) in
  let dsafeCM_cor = [1;1;0;0;0;1;0;0;0;0;1;1;0;0;0;0;0;0;0;1;1;1;1;1;1;1;1;0]
  and dsafeCM_res = Bitv.fold_right bf (get_predicate_cand cand DsafeCM) [] in
  debug "dsafeCM CHECK is %b\n" (dsafeCM_res = dsafeCM_cor);
  let earliestCM_cor = [0;1;1;1;0;1;1;0;0;0;0;1;0;0;0;0;1;0;0;0;0;0;0;0;0;0;1;1]
  and earliestCM_res = Bitv.fold_right bf (get_predicate_cand cand EarliestCM) [] in
  debug "earliestCM CHECK is %b\n" (earliestCM_res = earliestCM_cor);
  let insertCM_cor = [0;1;0;0;0;1;0;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0]
  and insertCM_res = Bitv.fold_right bf (get_predicate_cand cand InsertCM) [] in
  debug "insertCM CHECK is %b\n" (insertCM_res = insertCM_cor);

  let dsafeSR_cor = [1;1;1;1;1;1;1;1;0;0;1;1;0;0;0;0;1;0;0;1;1;1;1;1;1;1;1;0]
  and dsafeSR_res = Bitv.fold_right bf (get_predicate_cand cand DsafeSR) [] in
  debug "dsafeSR CHECK is %b\n" (dsafeSR_res = dsafeSR_cor);
  let earliestSR_cor = [0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0;1;0;0;0;0;0;0;0;0;0;1;1]
  and earliestSR_res = Bitv.fold_right bf (get_predicate_cand cand EarliestSR) [] in
  debug "earliestSR CHECK is %b\n" (earliestSR_res = earliestSR_cor);
  let insertSR_cor = [0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0;1;0;0;0;0;0;0;0;0;0;1;0]
  and insertSR_res = Bitv.fold_right bf (get_predicate_cand cand InsertSR) [] in
  debug "insertSR CHECK is %b\n" (insertSR_res = insertSR_cor);

  let injured_cor = [0;0;1;1;1;0;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0]
  and injured_res = Bitv.fold_right bf (get_predicate_cand cand Injured) [] in
  debug "injured CHECK is %b\n" (injured_res = injured_cor);
  let update_cor = [1;1;1;1;1;1;0;0;0;0;1;1;0;0;1;1;0;0;1;1;1;1;1;1;1;1;1;0]
  and update_res = Bitv.fold_right bf (get_predicate_cand cand Update) [] in
  debug "update CHECK is %b\n" (update_res = update_cor);
  let insupd_cor = [0;0;1;1;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0]
  and insupd_res = Bitv.fold_right bf (get_predicate_cand cand InsUpd) [] in
  debug "insupd CHECK is %b\n" (insupd_res = insupd_cor);

  let critical_cor = [0;0;1;1;1;0;1;1;0;0;0;0;1;1;1;1;1;1;1;0;0;0;0;0;0;0;0;1]
  and critical_res = Bitv.fold_right bf (get_predicate_cand cand Critical) [] in
  debug "critical CHECK is %b\n" (critical_res = critical_cor);
  let critins_cor = [0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0]
  and critins_res = Bitv.fold_right bf (get_predicate_cand cand CritIns) [] in
  debug "critins CHECK is %b\n" (critins_res = critins_cor);
  let substcrit_cor = [0;0;0;0;0;1;1;0;0;0;0;0;0;0;0;0;1;0;0;1;1;1;0;0;0;0;0;0]
  and substcrit_res = Bitv.fold_right bf (get_predicate_cand cand SubstCrit) [] in
  debug "substcrit CHECK is %b\n" (substcrit_res = substcrit_cor);
  
  let insertR1_cor = [0;0;0;0;0;1;0;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0]
  and insertR1_res = Bitv.fold_right bf (get_predicate_cand cand InsertR1) [] in
  debug "insertR1 CHECK is %b\n" (insertR1_res = insertR1_cor);
  let delay_cor = [1;0;0;0;0;1;0;0;0;0;1;1;0;0;0;0;0;0;0;0;0;0;1;1;1;1;1;0]
  and delay_res = Bitv.fold_right bf (get_predicate_cand cand Delay) [] in
  debug "delay CHECK is %b\n" (delay_res = delay_cor);
  let latest_cor = [0;0;0;0;0;1;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0;0]
  and latest_res = Bitv.fold_right bf (get_predicate_cand cand Latest) [] in
  debug "latest CHECK is %b\n" (latest_res = latest_cor);
  
  let isolated_cor = [1;0;0;0;0;0;1;1;1;1;1;1;1;1;0;0;1;1;0;0;0;0;0;1;1;1;1;1]
  and isolated_res = Bitv.fold_right bf (get_predicate_cand cand Isolated) [] in
  debug "isolated CHECK is %b\n" (isolated_res = isolated_cor);
  let insertR2_cor = [0;0;0;0;0;1;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;1;0;0;0;0;0]
  and insertR2_res = Bitv.fold_right bf (get_predicate_cand cand InsertR2) [] in
  debug "insertR2 CHECK is %b\n" (insertR2_res = insertR2_cor);
  let delete_cor = [1;1;1;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]
  and delete_res = Bitv.fold_right bf (get_predicate_cand cand Delete) [] in
  debug "delete CHECK is %b\n" (delete_res = delete_cor);

  let accumulating_cor = [1;1;0;0;0;1;0;0;0;0;1;0;0;0;1;0;0;0;1;1;1;1;1;0;0;1;1;0]
  and accumulating_res = Bitv.fold_right bf (get_predicate_cand cand Accumulating) [] in
  debug "accumulating CHECK is %b\n" (accumulating_res = accumulating_cor)

(* Example from Knoop et al.
 * p=1
 * i=2
 * q=3
 * m=4
 * l=5
 * a=6
 * b=7
 * c=8
 * z=9
 *)
let example_knoop =
  let ex = ref PTree.empty in
  ex := PTree.set (i2p 1) (Iop (Ointconst (Z.of_sint 10), [], i2p 9, i2p 2)) !ex;
  ex := PTree.set (i2p 2) (Iop (Ointconst (Z.of_sint 5), [], i2p 1, i2p 3)) !ex;
  ex :=
    PTree.set (i2p 3)
      (Icond (Ccompimm (Cgt, Z.of_sint 3), [ i2p 1 ], i2p 5, i2p 4, None))
      !ex;
  ex :=
    PTree.set (i2p 4)
      (Iop (Oaddimm (Z.of_sint (-1)), [ i2p 1 ], i2p 1, i2p 3))
      !ex;
  ex := PTree.set (i2p 5) (Inop (i2p 6)) !ex;
  ex := PTree.set (i2p 6) (Iop (Ointconst (Z.of_sint 12), [], i2p 3, i2p 7)) !ex;
  ex := PTree.set (i2p 7) (Inop (i2p 12)) !ex;
  ex := PTree.set (i2p 8) (Iop (Osub, [ i2p 1; i2p 3 ], i2p 1, i2p 12)) !ex;
  ex := PTree.set (i2p 9) (Inop (i2p 12)) !ex;
  ex :=
    PTree.set (i2p 10)
      (Iop (Oaddimm (Z.of_sint 5), [ i2p 2 ], i2p 2, i2p 9))
      !ex;
  ex :=
    PTree.set (i2p 11)
      (Iop (Oaddimm (Z.of_sint 1), [ i2p 2 ], i2p 2, i2p 8))
      !ex;
  ex :=
    PTree.set (i2p 12)
      (Icond (Ccompimm (Cgt, Z.of_sint 20), [ i2p 1 ], i2p 15, i2p 16, None))
      !ex;
  ex :=
    PTree.set (i2p 13)
      (Iop (Oaddimm (Z.of_sint 2), [ i2p 2 ], i2p 2, i2p 10))
      !ex;
  ex :=
    PTree.set (i2p 14)
      (Iop (Oaddimm (Z.of_sint 5), [ i2p 3 ], i2p 3, i2p 11))
      !ex;
  ex := PTree.set (i2p 15) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 6, i2p 18)) !ex;
  ex := PTree.set (i2p 16) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 7, i2p 19)) !ex;
  ex :=
    PTree.set (i2p 17)
      (Iop (Oaddimm (Z.of_sint 1), [ i2p 2 ], i2p 2, i2p 13))
      !ex;
  ex :=
    PTree.set (i2p 18)
      (Icond (Ccompimm (Cgt, Z.of_sint 100), [ i2p 6 ], i2p 20, i2p 19, None))
      !ex;
  ex := PTree.set (i2p 19) (Iop (Omul, [ i2p 4; i2p 5 ], i2p 4, i2p 21)) !ex;
  ex := PTree.set (i2p 20) (Iop (Odiv, [ i2p 4; i2p 5 ], i2p 2, i2p 14)) !ex;
  ex :=
    PTree.set (i2p 21)
      (Icond (Ccomp Ceq, [ i2p 4; i2p 3 ], i2p 23, i2p 17, None))
      !ex;
  ex :=
    PTree.set (i2p 22)
      (Iop (Oaddimm (Z.of_sint 3), [ i2p 2 ], i2p 2, i2p 11))
      !ex;
  ex :=
    PTree.set (i2p 23)
      (Icond (Ccomp Cgt, [ i2p 5; i2p 3 ], i2p 22, i2p 24, None))
      !ex;
  ex := PTree.set (i2p 24) (Iop (Omul, [ i2p 4; i2p 5 ], i2p 2, i2p 25)) !ex;
  ex := PTree.set (i2p 25) (Iop (Omove, [ i2p 1 ], i2p 3, i2p 26)) !ex;
  ex := PTree.set (i2p 26) (Iop (Omul, [ i2p 2; i2p 9 ], i2p 8, i2p 27)) !ex;
  ex :=
    PTree.set (i2p 27)
      (Iop (Oaddimm (Z.of_sint 3), [ i2p 1 ], i2p 1, i2p 28))
      !ex;
  ex := PTree.set (i2p 28) (Ireturn None) !ex;
  {
    fn_sig =
      {
        sig_args = [];
        sig_res = Tvoid;
        sig_cc = { cc_vararg = None; cc_unproto = false; cc_structret = false };
      };
    fn_params = [ i2p 2; i2p 4; i2p 5 ];
    fn_stacksize = Z.of_sint 0;
    fn_code = !ex;
    fn_entrypoint = i2p 1;
  }*)
