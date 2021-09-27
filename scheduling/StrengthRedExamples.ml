open Op
open RTL
open RTLcommonaux
open Maps
open Camlcoq
open AST
open !Integers
open StrengthRedCore

(* Example from Knoop et al. n°1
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

let check_example_knoop_result cand p =
  match p with
  | DsafeCM ->
      let corr = [0;1;1;1;0;1;1;0;1;1;1;0;1;0;1;1;0;0;0;0;0;0;0;0;1;1;0;0] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | DsafeSR ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | EarliestCM ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | EarliestSR ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | InsertCM ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | InsertSR ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Injured ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Update ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | InsUpd ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Critical ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | CritIns ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | SubstCrit ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | InsertR1 ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | InsertR2 ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Delay ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Latest ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | Isolated ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr
  | DeleteR2 ->
      let corr = [] in
      let res = Bitv.to_list (get_predicate_cand cand p) in
      res = corr

(* Example from Knoop et al. n°2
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
  }


