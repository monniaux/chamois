(* *************************************************************)
(*                                                             *)
(*              The Compcert verified compiler                 *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           Justus Fasse       UGA, VERIMAG                   *)
(*           Xavier Leroy       INRIA Paris-Rocquencourt       *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*           Alexandre Bérard   Framatome, VERIMAG             *)
(*                                                             *)
(*  Copyright VERIMAG. All rights reserved.                    *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)

Require Import Coqlib.
Require Import Errors.
Require Import AST.
Require Import Integers.
Require Import Floats.
Require Import Op.
Require Import Locations.
Require Import Mach.
Require Import Asm.
Require Import Compopts.
Require Import Asm Asmblock Asmblockgen Machblockgen PostpassScheduling.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope error_monad_scope.

(** Functions called by the Asmexpand ocaml file, inspired and adapted from Asmblockgen.v *)

Module Asmgen_expand.

Definition iterate_op (op1 op2: shift_op -> instruction) (l: list int) (k: code) :=
  match l with
  | nil =>
      op1 (SOimm Int.zero) :: k                 (**r should never happen *)
  | i :: l' =>
      op1 (SOimm i) :: map (fun i => op2 (SOimm i)) l' ++ k
  end.

Definition loadimm_word (r: ireg) (n: int) (k: code) :=
  let hi := Int.shru n (Int.repr 16) in
  if Int.eq hi Int.zero
  then Asm.Pmovw r n :: k
  else Asm.Pmovw r (Int.zero_ext 16 n) :: Asm.Pmovt r hi :: k.

Definition loadimm (r: ireg) (n: int) (k: code) :=
  let d1 := decompose_int n in
  let d2 := decompose_int (Int.not n) in
  let l1 := List.length d1 in
  let l2 := List.length d2 in
  if Nat.leb l1 1%nat then
    Asm.Pmov r (SOimm n) :: k
  else if Nat.leb l2 1%nat then
    Asm.Pmvn r (SOimm (Int.not n)) :: k
  else if Archi.thumb2_support then
    loadimm_word r n k
  else if Nat.leb l1 l2 then
    iterate_op (Asm.Pmov r) (Asm.Porr r r) d1 k
  else
    iterate_op (Asm.Pmvn r) (Asm.Pbic r r) d2 k.

Definition addimm (r1 r2: ireg) (n: int) (k: code) :=
  if Int.ltu (Int.repr (-256)) n then
    Asm.Psub r1 r2 (SOimm (Int.neg n)) :: k
  else
   (let d1 := decompose_int n in
    let d2 := decompose_int (Int.neg n) in
    if Nat.leb (List.length d1) (List.length d2)
    then iterate_op (Asm.Padd r1 r2) (Asm.Padd r1 r1) d1 k
    else iterate_op (Asm.Psub r1 r2) (Asm.Psub r1 r1) d2 k).

(** Recognition of integer immediate arguments for arithmetic operations.
- ARM: immediates are 8-bit quantities zero-extended and rotated right
  by 0, 2, 4, ... 30 bits.  In other words, [n] is an immediate iff
  [rotate-left(n, p)] is between 0 and 255 for some [p = 0, 2, 4, ..., 30].
- Thumb: immediates are 8-bit quantities zero-extended and shifted left
  by 0, 1, ..., 31 bits.  In other words, [n] is an immediate if
  all bits are 0 except a run of 8 adjacent bits.  In addition,
  [00XY00XY] and [XY00XY00] and [XYXYXYXY] are immediates for
  a given [XY] 8-bit constant.
*)

Fixpoint is_immed_arith_arm (n: nat) (x: int) {struct n}: bool :=
  match n with
  | Datatypes.O => false
  | Datatypes.S n =>
      Int.eq x (Int.and x (Int.repr 255)) ||
      is_immed_arith_arm n (Int.rol x (Int.repr 2))
  end.

Fixpoint is_immed_arith_thumb (n: nat) (x: int) {struct n}: bool :=
  match n with
  | Datatypes.O => true
  | Datatypes.S n =>
      Int.eq x (Int.and x (Int.repr 255)) ||
      (Int.eq (Int.and x Int.one) Int.zero
       && is_immed_arith_thumb n (Int.shru x Int.one))
  end.

Definition is_immed_arith_thumb_special (x: int): bool :=
  let l1 := Int.and x (Int.repr 255) in
  let l2 := Int.shl l1 (Int.repr 8) in
  let l3 := Int.shl l2 (Int.repr 8) in
  let l4 := Int.shl l3 (Int.repr 8) in
  let l13 := Int.or l1 l3 in
  let l24 := Int.or l2 l4 in
  Int.eq x l13 || Int.eq x l24 || Int.eq x (Int.or l13 l24).

Definition is_immed_arith (x: int): bool :=
  if thumb tt
  then is_immed_arith_thumb 24%nat x || is_immed_arith_thumb_special x
  else is_immed_arith_arm 16%nat x.

(** Recognition of integer immediate arguments for indexed memory accesses.
- For 32-bit integers, immediate offsets are [(-2^12,2^12)] for ARM classic
  and [(-2^8,2^12)] for Thumb2.
- For 8- and 16-bit integers, immediate offsets are [(-2^8,2^8)].
- For 32- and 64-bit integers, immediate offsets are multiples of 4
  in [(-2^10,2^10)].

For all 3 kinds of accesses, we provide not a recognizer but a synthesizer:
a function taking an arbitrary offset [n] and returning a valid offset [n']
that contains as many useful bits of [n] as possible, so that the
computation of the remainder [n - n'] is as simple as possible.
In particular, if [n] is a representable immediate argument, we should have
[n' = n].
*)

Definition mk_immed_mem_word (x: int): int :=
  if Int.lt x Int.zero then
    Int.neg (Int.zero_ext (if thumb tt then 8 else 12) (Int.neg x))
  else
    Int.zero_ext 12 x.

Definition mk_immed_mem_small (x: int): int :=
  if Int.lt x Int.zero then
    Int.neg (Int.zero_ext 8 (Int.neg x))
  else
    Int.zero_ext 8 x.

Definition mk_immed_mem_float (x: int): int :=
  let x := Int.and x (Int.repr (-4)) in   (**r mask low 2 bits off *)
  if Int.lt x Int.zero then
    Int.neg (Int.zero_ext 10 (Int.neg x))
  else
    Int.zero_ext 10 x.

End Asmgen_expand.

(** * Translation from Asmblock to assembly language
      Inspired from the Aarch64's backend (see aarch64/Asm.v and aarch64/Asmgen.v) *)

Module Asmblock_TRANSF.

(** Translation of a shift immediate operation (type [Op.shift]) *)

Definition transl_shift (s: shift) (r: ireg): shift_op :=
  match s with
  | Slsl n => SOlsl r (s_amount n)
  | Slsr n => SOlsr r (s_amount n)
  | Sasr n => SOasr r (s_amount n)
  | Sror n => SOror r (s_amount n)
  end.

Definition ireg_of_preg (p : Asm.preg) : res ireg :=
  match p with
  | DR (IR r) => OK r
  | _ => Error (msg "Asmgen.ireg_of_preg")
  end.

Definition freg_of_preg (p : Asm.preg) : res freg :=
  match p with
  | DR (FR r) => OK r
  | _ => Error (msg "Asmgen.freg_of_preg")
  end.

Definition ls_double_valid_chunk (chk: memory_chunk) :=
  match chk with
  | Mint32 | Many32 => true
  | _ => false
  end.

Definition gen_load_double (rd1 rd2 ra: Asm.ireg) (chk1 chk2: memory_chunk) (i1 i2: int) :=
  if ls_double_valid_chunk chk1 && ls_double_valid_chunk chk2
  then
    if thumb tt
    then if negb (Asm.preg_eq rd1 rd2) && Int.eq (Int.add i1 (Int.repr 4)) i2
         then OK (Asm.Pldrd rd1 rd2 ra chk1 chk2 i1)
         else Error (msg "Asmgen.gen_load_double: Pldrd_thumb construction is wrong")
    else
      match ls_double_constraints rd1 rd2 chk1 chk2 i1 i2 with
      | Some (rd1, rd2, chk1, chk2, i) => OK (Asm.Pldrd rd1 rd2 ra chk1 chk2 i)
      | _ => Error (msg "Asmgen.gen_load_double: Pldrd construction is wrong")
      end
  else Error (msg "Asmgen.gen_load_double: Pldrd chunks are wrong").

Definition gen_store_double (rf1 rf2 ra: Asm.ireg) (chk1 chk2: memory_chunk) (i1 i2: int) :=
  if ls_double_valid_chunk chk1 && ls_double_valid_chunk chk2
  then
    if thumb tt
    then if negb (Asm.preg_eq rf1 rf2) && Int.eq (Int.add i1 (Int.repr 4)) i2
         then OK (Asm.Pstrd rf1 rf2 ra chk1 chk2 i1)
         else if negb (Asm.preg_eq rf1 rf2) && Int.eq (Int.add i2 (Int.repr 4)) i1
         then OK (Asm.Pstrd rf2 rf1 ra chk2 chk1 i2)
         else Error (msg "Asmgen.gen_store_double: Pstrd construction is wrong (Thumb)")
    else match ls_double_constraints rf1 rf2 chk1 chk2 i1 i2 with
         | Some (rf1, rf2, chk1, chk2, i) => OK (Asm.Pstrd rf1 rf2 ra chk1 chk2 i)
         | _ => Error (msg "Asmgen.gen_store_double: Pstrd construction is wrong")
         end
  else Error (msg "Asmgen.gen_store_double: Pstrd chunks are wrong").

Definition basic_to_instruction (b: basic): res Asm.instruction :=
  match b with
  (* Arithmetic instrucitons *)
  | PArith (PArithP (Pgetcanary) rd) =>
      do rd' <- ireg_of_preg rd;
      OK (Asm.Pgetcanary rd')
  | PArith (PArithP (Pflis f) rd) =>
      do rd' <- freg_of_preg rd;
      OK (Asm.Pflis rd' f)
  | PArith (PArithP (Pmovw i) rd) =>
      do rd' <- ireg_of_preg rd;
      OK (Asm.Pmovw rd' i)
  | PArith (PArithPP (Pubfx i1 i2) rd rs) =>
      do rd' <- ireg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Pubfx rd' rs' i1 i2)
  | PArith (PArithPP (Psbfx i1 i2) rd rs) =>
      do rd' <- ireg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Psbfx rd' rs' i1 i2)
  | PArith (PArithPP Pfcpyd rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfcpyd rd' rs')
  | PArith (PArithPP Pfabsd rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfabsd rd' rs')
  | PArith (PArithPP Pfnegd rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfnegd rd' rs')
  | PArith (PArithPP Pfabss rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfabss rd' rs')
  | PArith (PArithPP Pfnegs rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfnegs rd' rs')
  | PArith (PArithPP Pfcvtsd rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfcvtsd rd' rs')
  | PArith (PArithPP Pfcvtds rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pfcvtds rd' rs')
  | PArith (PArithPP Pfsitod rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Pfsitod rd' rs')
  | PArith (PArithPP Pfuitod rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Pfuitod rd' rs')
  | PArith (PArithPP Pfsitos rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Pfsitos rd' rs')
  | PArith (PArithPP Pfuitos rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Pfuitos rd' rs')
  | PArith (PArithPP Psingle_of_bits rd rs) =>
      do rd' <- freg_of_preg rd;
      do rs' <- ireg_of_preg rs;
      OK (Asm.Psingle_of_bits rd' rs')
  | PArith (PArithPP Phibits_of_float rd rs) =>
      do rd' <- ireg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Phibits_of_float rd' rs')
  | PArith (PArithPP Pbits_of_single rd rs) =>
      do rd' <- ireg_of_preg rd;
      do rs' <- freg_of_preg rs;
      OK (Asm.Pbits_of_single rd' rs')
  | PArith (PArithRO Pmov rd o) =>
      OK (Asm.Pmov rd o)
  | PArith (PArithRO Pmvn rd o) =>
      OK (Asm.Pmvn rd o)
  | PArith (PArithPPP Pasr rd rs1 rs2) =>
      do rd' <- ireg_of_preg rd;
      do rs1' <- ireg_of_preg rs1;
      do rs2' <- ireg_of_preg rs2;
      OK (Asm.Pasr rd' rs1' rs2')
  | PArith (PArithAPP (Pbfc i1 i2) rd rs) =>
      if (Asm.preg_eq rd rs) then
        do rd' <- ireg_of_preg rd;
        OK (Asm.Pbfc rd' i1 i2)
      else Error (msg "Asmgen.basic_to_instruction: Pbfc uses registers at both source and target")
  | PArith (PArithAPP (Pmovt i) rd rs) =>
      if (Asm.preg_eq rd rs) then
        do rd' <- ireg_of_preg rd;
        OK (Asm.Pmovt rd' i)
      else Error (msg "Asmgen.basic_to_instruction: Pmovt uses registers at both source and target")
  | PArith (PArithPPP Plsl rd rs1 rs2) =>
      do rd' <- ireg_of_preg rd;
      do rs1' <- ireg_of_preg rs1;
      do rs2' <- ireg_of_preg rs2;
      OK (Asm.Plsl rd' rs1' rs2')
  | PArith (PArithPPP Plsr rd rs1 rs2) =>
      do rd' <- ireg_of_preg rd;
      do rs1' <- ireg_of_preg rs1;
      do rs2' <- ireg_of_preg rs2;
      OK (Asm.Plsr rd' rs1' rs2')
  | PArith (PArithPPP Pmul rd rs1 rs2) =>
      do rd' <- ireg_of_preg rd;
      do rs1' <- ireg_of_preg rs1;
      do rs2' <- ireg_of_preg rs2;
      OK (Asm.Pmul rd' rs1' rs2')
  | PArith (PArithPPP Pfaddd rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfaddd rd' rs1' rs2')
  | PArith (PArithPPP Pfdivd rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfdivd rd' rs1' rs2')
  | PArith (PArithPPP Pfmuld rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfmuld rd' rs1' rs2')
  | PArith (PArithPPP Pfsubd rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfsubd rd' rs1' rs2')
  | PArith (PArithPPP Pfadds rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfadds rd' rs1' rs2')
  | PArith (PArithPPP Pfdivs rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfdivs rd' rs1' rs2')
  | PArith (PArithPPP Pfmuls rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfmuls rd' rs1' rs2')
  | PArith (PArithPPP Pfsubs rd rs1 rs2) =>
      do rd' <- freg_of_preg rd;
      do rs1' <- freg_of_preg rs1;
      do rs2' <- freg_of_preg rs2;
      OK (Asm.Pfsubs rd' rs1' rs2')
  | PArith (PArithPPP (Pbfi i1 i2) rd rs1 rs2) =>
      if (Asm.preg_eq rd rs1) then
        do rd' <- ireg_of_preg rd;
        do rs' <- ireg_of_preg rs2;
        OK (Asm.Pbfi rd' rs' i1 i2)
      else Error (msg "Asmgen.basic_to_instruction: Pbfi uses registers at both source and target")
  | PArith (PArithRRO Padd rd rs o) =>
      OK (Asm.Padd rd rs o)
  | PArith (PArithRRO Pand rd rs o) =>
      OK (Asm.Pand rd rs o)
  | PArith (PArithRRO Pbic rd rs o) =>
      OK (Asm.Pbic rd rs o)
  | PArith (PArithRRO Peor rd rs o) =>
      OK (Asm.Peor rd rs o)
  | PArith (PArithRRO Porr rd rs o) =>
      OK (Asm.Porr rd rs o)
  | PArith (PArithRRO Prsb rd rs o) =>
      OK (Asm.Prsb rd rs o)
  | PArith (PArithRRO Psub rd rs o) =>
      OK (Asm.Psub rd rs o)
  | PArith (PArithAFFF Pfmlad rd rs1 rs2) =>
      OK (Asm.Pfmlad rd rs1 rs2)
  | PArith (PArithAFFF Pfmlsd rd rs1 rs2) =>
      OK (Asm.Pfmlsd rd rs1 rs2)
  | PArith (PArithAFFF Pfmlas rd rs1 rs2) =>
      OK (Asm.Pfmlas rd rs1 rs2)
  | PArith (PArithAFFF Pfmlss rd rs1 rs2) =>
      OK (Asm.Pfmlss rd rs1 rs2)
  | PArith (PArithRRRR Pmla rd rs1 rs2 rs3) => 
      OK (Asm.Pmla rd rs1 rs2 rs3)
  | PArith (PArithRRRR Pmls rd rs1 rs2 rs3) =>
      OK (Asm.Pmls rd rs1 rs2 rs3)
  | PArith (PArithDRRRR Psmull rd rs1 rs2 rs3) =>
      OK (Asm.Psmull rd rs1 rs2 rs3)
  | PArith (PArithDRRRR Pumull rd rs1 rs2 rs3) =>
      OK (Asm.Pumull rd rs1 rs2 rs3)
  | PArith (PArithComparisonF Pfcmpzd r) =>
      OK (Asm.Pfcmpzd r)
  | PArith (PArithComparisonF Pfcmpzs r) =>
      OK (Asm.Pfcmpzs r)
  | PArith (PArithComparisonFF Pfcmpd r1 r2) =>
      OK (Asm.Pfcmpd r1 r2)
  | PArith (PArithComparisonFF Pfcmps r1 r2) =>
      OK (Asm.Pfcmps r1 r2)
  | PArith (PArithComparisonRO Pcmp r o) =>
      OK (Asm.Pcmp r o)
  | PArith (PArithComparisonRO Pcmn r o) =>
      OK (Asm.Pcmn r o)
  | PArith (Pflid rd f) =>
      OK (Asm.Pflid rd f)
  | PArith (Pftosizd rd rs) =>
      OK (Asm.Pftosizd rd rs)
  | PArith (Pftouizd rd rs) =>
      OK (Asm.Pftouizd rd rs)
  | PArith (Pftosizs rd rs) =>
      OK (Asm.Pftosizs rd rs)
  | PArith (Pftouizs rd rs) =>
      OK (Asm.Pftouizs rd rs)
  | PArith (Pmovite c rd o1 o2) =>
      OK (Asm.Pmovite c rd o1 o2)
  | PArith (Pfmovite c rd rs1 rs2) =>
      OK (Asm.Pfmovite c rd rs1 rs2)
  (* Load instructions *)
  | PLoad (Pcldi Pldr rd ra o) =>
      OK (Asm.Pldr rd ra o)
  | PLoad (Pcldi Pldr_a rd ra o) =>
      OK (Asm.Pldr_a rd ra o)
  | PLoad (Pcldi Pldrb rd ra o) =>
      OK (Asm.Pldrb rd ra o)
  | PLoad (Pcldi Pldrh rd ra o) =>
      OK (Asm.Pldrh rd ra o)
  | PLoad (Pcldi Pldrsb rd ra o) =>
      OK (Asm.Pldrsb rd ra o)
  | PLoad (Pcldi Pldrsh rd ra o) =>
      OK (Asm.Pldrsh rd ra o)
  | PLoad (Pcldipi Pldr_pi rd ra o) =>
      OK (Asm.Pldr_pi rd ra o)
  | PLoad (Pcldipi Pldr_api rd ra o) =>
      OK (Asm.Pldr_api rd ra o)
  | PLoad (Pcldipi Pldrb_pi rd ra o) =>
      OK (Asm.Pldrb_pi rd ra o)
  | PLoad (Pcldipi Pldrh_pi rd ra o) =>
      OK (Asm.Pldrh_pi rd ra o)
  | PLoad (Pcldipi Pldrsb_pi rd ra o) =>
      OK (Asm.Pldrsb_pi rd ra o)
  | PLoad (Pcldipi Pldrsh_pi rd ra o) =>
      OK (Asm.Pldrsh_pi rd ra o)
  | PLoad (Pcldf Pfldd rd ra i) =>
      OK (Asm.Pfldd rd ra i)
  | PLoad (Pcldf Pfldd_a rd ra i) =>
      OK (Asm.Pfldd_a rd ra i)
  | PLoad (Pcldf Pflds rd ra i) =>
      OK (Asm.Pflds rd ra i)
  | PLoad (Pclddi rd1 rd2 ra chk1 chk2 i1 i2) =>
      gen_load_double rd1 rd2 ra chk1 chk2 i1 i2
  (* Store instructions *)
  | PStore (Pcsti Pstr rd ra o) =>
      OK (Asm.Pstr rd ra o)
  | PStore (Pcsti Pstr_a rd ra o) =>
      OK (Asm.Pstr_a rd ra o)
  | PStore (Pcsti Pstrb rd ra o) =>
      OK (Asm.Pstrb rd ra o)
  | PStore (Pcsti Pstrh rd ra o) =>
      OK (Asm.Pstrh rd ra o)
  | PStore (Pcstf Pfstd rd ra i) =>
      OK (Asm.Pfstd rd ra i)
  | PStore (Pcstf Pfstd_a rd ra i) =>
      OK (Asm.Pfstd_a rd ra i)
  | PStore (Pcstf Pfsts rd ra i) =>
      OK (Asm.Pfsts rd ra i)
  | PStore (Pcstdi rd1 rd2 ra chk1 chk2 i1 i2) =>
      gen_store_double rd1 rd2 ra chk1 chk2 i1 i2
  | PStore (Pcstipi Pstr_pi rd ra o) =>
      OK (Asm.Pstr_pi rd ra o)
  | PStore (Pcstipi Pstr_api rd ra o) =>
      OK (Asm.Pstr_api rd ra o)
  | PStore (Pcstipi Pstrb_pi rd ra o) =>
      OK (Asm.Pstrb_pi rd ra o)
  | PStore (Pcstipi Pstrh_pi rd ra o) =>
      OK (Asm.Pstrh_pi rd ra o)
  (* Memcpy *)
  | PMemcpy (Pmemcpy8 tr) ras rad ns nd =>
      OK (Asm.Pmemcpy8 ras ns rad nd tr)
  | PMemcpy (Pmemcpy16 tr) ras rad ns nd =>
      OK (Asm.Pmemcpy16 ras ns rad nd tr)
  | PMemcpy (Pmemcpy32 tr) ras rad ns nd =>
      OK (Asm.Pmemcpy32 ras ns rad nd tr)
  | PMemcpy (Pmemcpy64 tr1 tr2) ras rad ns nd =>
      OK (Asm.Pmemcpy64 ras ns rad nd tr1 tr2)
  | PMemcpy (Pmemcpyf64 tr) ras rad ns nd =>
      match ns, nd with
      | None, None => OK (Asm.Pmemcpyf64 ras rad tr)
      | _, _ => Error (msg "Asmgen.basic_to_instruction: memcpy using FPU can't be post-incremented")
      end
  (* Others *)
  | Pallocframe sz linkofs =>
      OK (Asm.Pallocframe sz linkofs)
  | Pfreeframe sz linkofs =>
      OK (Asm.Pfreeframe sz linkofs)
  | Ploadsymbol rd id p =>
      OK (Asm.Ploadsymbol rd id p)
  | Pnop r =>
      OK (Asm.Pnop r)
  | Pcfi_rel_offset ofs =>
      OK (Asm.Pcfi_rel_offset ofs)
  | Psdiv rd r1 r2 =>
      OK (Asm.Psdiv rd r1 r2)
  | Pudiv rd r1 r2 =>
      OK (Asm.Pudiv rd r1 r2)
  end.

Definition cf_instruction_to_instruction (cfi: cf_instruction): Asm.instruction :=
  match cfi with
  | Pb lbl => Asm.Pb lbl
  | Pbc c lbl => Asm.Pbc c lbl
  | Pbsymb id sg => Asm.Pbsymb id sg
  | Pblsymb id sg => Asm.Pblsymb id sg
  | Pbreg r sg => Asm.Pbreg r sg
  | Pblreg r sg => Asm.Pblreg r sg
  | Pbtbl r tbl => Asm.Pbtbl r tbl
  end.

Definition control_to_instruction (c: control) :=
  match c with
  | PCtlFlow i => cf_instruction_to_instruction i
  | Pbuiltin ef args res => Asm.Pbuiltin ef (List.map (map_builtin_arg DR) args) (map_builtin_res DR res)
  end.

Fixpoint unfold_label (ll: list label) :=
  match ll with
  | nil => nil
  | l :: ll => Plabel l :: unfold_label ll
  end.

Fixpoint unfold_body (lb: list basic): res Asm.code :=
  match lb with
  | nil => OK nil
  | b :: lb =>
    (* x_is: x's instructions *)
    do b_is  <- basic_to_instruction b;
    do lb_is <- unfold_body lb;
    OK (b_is :: lb_is)
  end.

Definition unfold_exit (oc: option control) :=
  match oc with
  | None => nil
  | Some c => control_to_instruction c :: nil
  end.

Definition unfold_bblock (bb: bblock) :=
  let lbl := unfold_label (header bb) in
    (*
     * With this dynamically checked assumption on a previous optimization we
     * can show that [Asmblock.label_pos] and [Asm.label_pos] retrieve the same
     * exact address. Maintaining this property allows us to use the simple
     * formulation of match_states defined as equality.
     * Otherwise we would have to deal with the case of a basic block header
     * that has multiple labels. Asmblock.label_pos will, for all labels, point
     * to the same location at the beginning of the basic block. Asm.label_pos
     * on the other hand could return a position pointing into the original
     * basic block.
     *)
  if zle (list_length_z (header bb)) 1 then
    do bo_is <- unfold_body (body bb);
    OK (lbl ++ bo_is ++ unfold_exit (exit bb))
  else
    Error (msg "Asmgen.unfold_bblock: Multiple labels were generated.").

Fixpoint unfold (bbs: Asmblock.bblocks) : res Asm.code :=
  match bbs with
  | nil => OK (nil)
  | bb :: bbs' =>
    do bb_is <- unfold_bblock bb;
    do bbs'_is <- unfold bbs';
    OK (bb_is ++ bbs'_is)
  end.

Definition transf_function (f: Asmblock.function) : res Asm.function :=
  do c <- unfold (Asmblock.fn_blocks f);
  if zlt Ptrofs.max_unsigned (list_length_z c)
  then Error (msg "Asmgen.trans_function: code size exceeded")
  else OK {| Asm.fn_sig := Asmblock.fn_sig f; Asm.fn_code := c |}.

Definition transf_fundef (f: Asmblock.fundef) : res Asm.fundef :=
  transf_partial_fundef transf_function f.

Definition transf_program (p: Asmblock.program) : res Asm.program :=
  transform_partial_program transf_fundef p.

End Asmblock_TRANSF.

Definition transf_program (p: Mach.program) : res Asm.program :=
  let mbp := Machblockgen.transf_program p in
  do abp <- Asmblockgen.transf_program mbp;
  do abp' <- (time "PostpassScheduling total oracle+verification" PostpassScheduling.transf_program) abp;
  Asmblock_TRANSF.transf_program abp'.
