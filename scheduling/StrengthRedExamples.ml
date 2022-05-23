open Op
open BTL
open RTLcommonaux
open BTLcommonaux
open Maps
open Camlcoq
open! Integers
(*open DebugPrint*)
(*open StrengthRedCore*)

let example_motion =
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
  (!ex, (i2p 1))

