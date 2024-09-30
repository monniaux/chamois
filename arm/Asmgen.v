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

(** * Translation from Asmblock to assembly language
      Inspired from the Aarch64's backend (see aarch64/Asm.v and aarch64/Asmgen.v) *)

Module Asmblock_TRANSF.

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

(** Decomposition of a 32-bit integer into a list of immediate arguments,
    whose sum or "or" or "xor" equals the integer. *)

Fixpoint decompose_int_arm (N: nat) (n p: int): list int :=
  match N with
  | Datatypes.O =>
      if Int.eq n Int.zero then nil else n :: nil
  | Datatypes.S M =>
      if Int.eq (Int.and n (Int.shl (Int.repr 3) p)) Int.zero then
        decompose_int_arm M n (Int.add p (Int.repr 2))
      else
        let m := Int.shl (Int.repr 255) p in
        Int.and n m ::
        decompose_int_arm M (Int.and n (Int.not m)) (Int.add p (Int.repr 2))
  end.

Fixpoint decompose_int_thumb (N: nat) (n p: int): list int :=
  match N with
  | Datatypes.O =>
      if Int.eq n Int.zero then nil else n :: nil
  | Datatypes.S M =>
      if Int.eq (Int.and n (Int.shl Int.one p)) Int.zero then
        decompose_int_thumb M n (Int.add p Int.one)
      else
        let m := Int.shl (Int.repr 255) p in
        Int.and n m ::
        decompose_int_thumb M (Int.and n (Int.not m)) (Int.add p Int.one)
  end.

Definition decompose_int_base (n: int): list int :=
  if thumb tt
  then if is_immed_arith_thumb_special n
       then n :: nil
       else decompose_int_thumb 24%nat n Int.zero
  else decompose_int_arm 12%nat n Int.zero.

Definition decompose_int (n: int) : list int :=
  match decompose_int_base n with
  | nil => Int.zero :: nil
  | l   => l
  end.

Definition iterate_op (op1 op2: shift_op -> instruction) (l: list int) (k: code) :=
  match l with
  | nil =>
      op1 (SOimm Int.zero) :: k                 (**r should never happen *)
  | i :: l' =>
      op1 (SOimm i) :: map (fun i => op2 (SOimm i)) l' ++ k
  end.

(** Smart constructors for integer immediate arguments. *)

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

Definition rsubimm (r1 r2: ireg) (n: int) (k: code) :=
  iterate_op (Asm.Prsb r1 r2) (Asm.Padd r1 r1) (decompose_int n) k.

Definition andimm (r1 r2: ireg) (n: int) (k: code) :=
  if is_immed_arith n
  then Asm.Pand r1 r2 (SOimm n) :: k
  else iterate_op (Asm.Pbic r1 r2) (Asm.Pbic r1 r1) (decompose_int (Int.not n)) k.

Definition orimm  (r1 r2: ireg) (n: int) (k: code) :=
  iterate_op (Asm.Porr r1 r2) (Asm.Porr r1 r1) (decompose_int n) k.

Definition xorimm  (r1 r2: ireg) (n: int) (k: code) :=
  iterate_op (Asm.Peor r1 r2) (Asm.Peor r1 r1) (decompose_int n) k.

(** Translation of a shift immediate operation (type [Op.shift]) *)

Definition transl_shift (s: shift) (r: ireg): shift_op :=
  match s with
  | Slsl n => SOlsl r (s_amount n)
  | Slsr n => SOlsr r (s_amount n)
  | Sasr n => SOasr r (s_amount n)
  | Sror n => SOror r (s_amount n)
  end.

Definition basic_to_instruction (b: basic): Asm.instruction :=
  match b with
  (* Arithmetic instrucitons *)
  | PArith (PArithRR (Pubfx i1 i2) rd rs) => Asm.Pubfx rd rs i1 i2
  | PArith (PArithRR (Psbfx i1 i2) rd rs) => Asm.Psbfx rd rs i1 i2
  | PArith (PArithFF Pfcpyd rd rs) => Asm.Pfcpyd rd rs
  | PArith (PArithFF Pfabsd rd rs) => Asm.Pfabsd rd rs
  | PArith (PArithFF Pfnegd rd rs) => Asm.Pfnegd rd rs
  | PArith (PArithFF Pfabss rd rs) => Asm.Pfabss rd rs
  | PArith (PArithFF Pfnegs rd rs) => Asm.Pfnegs rd rs
  | PArith (PArithFF Pfcvtsd rd rs) => Asm.Pfcvtsd rd rs
  | PArith (PArithFF Pfcvtds rd rs) => Asm.Pfcvtds rd rs
  | PArith (PArithFR Pfsitod rd rs) => Asm.Pfsitod rd rs
  | PArith (PArithFR Pfuitod rd rs) => Asm.Pfuitod rd rs
  | PArith (PArithFR Pfsitos rd rs) => Asm.Pfsitos rd rs
  | PArith (PArithFR Pfuitos rd rs) => Asm.Pfuitos rd rs
  | PArith (PArithFR Psingle_of_bits rd rs) => Asm.Psingle_of_bits rd rs
  | PArith (PArithRO Pmov rd o) => Asm.Pmov rd o
  | PArith (PArithRO Pmvn rd o) => Asm.Pmvn rd o
  | PArith (PArithRRR Pasr rd rs1 rs2) => Asm.Pasr rd rs1 rs2
  | PArith (PArithRRR Plsl rd rs1 rs2) => Asm.Plsl rd rs1 rs2
  | PArith (PArithRRR Plsr rd rs1 rs2) => Asm.Plsr rd rs1 rs2
  | PArith (PArithRRR Pmul rd rs1 rs2) => Asm.Pmul rd rs1 rs2
  | PArith (PArithFFF Pfaddd rd rs1 rs2) => Asm.Pfaddd rd rs1 rs2
  | PArith (PArithFFF Pfdivd rd rs1 rs2) => Asm.Pfdivd rd rs1 rs2
  | PArith (PArithFFF Pfmuld rd rs1 rs2) => Asm.Pfmuld rd rs1 rs2
  | PArith (PArithFFF Pfsubd rd rs1 rs2) => Asm.Pfsubd rd rs1 rs2
  | PArith (PArithFFF Pfadds rd rs1 rs2) => Asm.Pfadds rd rs1 rs2
  | PArith (PArithFFF Pfdivs rd rs1 rs2) => Asm.Pfdivs rd rs1 rs2
  | PArith (PArithFFF Pfmuls rd rs1 rs2) => Asm.Pfmuls rd rs1 rs2
  | PArith (PArithFFF Pfsubs rd rs1 rs2) => Asm.Pfsubs rd rs1 rs2
  | PArith (PArithRRO Padd rd rs o) => Asm.Padd rd rs o
  | PArith (PArithRRO Pand rd rs o) => Asm.Pand rd rs o
  | PArith (PArithRRO Pbic rd rs o) => Asm.Pbic rd rs o
  | PArith (PArithRRO Peor rd rs o) => Asm.Peor rd rs o
  | PArith (PArithRRO Porr rd rs o) => Asm.Porr rd rs o
  | PArith (PArithRRO Prsb rd rs o) => Asm.Prsb rd rs o
  | PArith (PArithRRO Psub rd rs o) => Asm.Psub rd rs o
  | PArith (PArithAFFF Pfmlad rd rs1 rs2) => Asm.Pfmlad rd rs1 rs2
  | PArith (PArithAFFF Pfmlsd rd rs1 rs2) => Asm.Pfmlsd rd rs1 rs2
  | PArith (PArithAFFF Pfmlas rd rs1 rs2) => Asm.Pfmlas rd rs1 rs2
  | PArith (PArithAFFF Pfmlss rd rs1 rs2) => Asm.Pfmlss rd rs1 rs2
  | PArith (PArithARRRR Pmla rd rs1 rs2 rs3) => Asm.Pmla rd rs1 rs2 rs3
  | PArith (PArithARRRR Pmls rd rs1 rs2 rs3) => Asm.Pmls rd rs1 rs2 rs3
  | PArith (PArithDRRRR Psmull rd rs1 rs2 rs3) => Asm.Psmull rd rs1 rs2 rs3
  | PArith (PArithDRRRR Pumull rd rs1 rs2 rs3) => Asm.Pumull rd rs1 rs2 rs3
  | PArith (PArithComparisonF Pfcmpzd r) => Asm.Pfcmpzd r
  | PArith (PArithComparisonF Pfcmpzs r) => Asm.Pfcmpzs r
  | PArith (PArithComparisonFF Pfcmpd r1 r2) => Asm.Pfcmpd r1 r2
  | PArith (PArithComparisonFF Pfcmps r1 r2) => Asm.Pfcmps r1 r2
  | PArith (PArithComparisonRO Pcmp r o) => Asm.Pcmp r o
  | PArith (PArithComparisonRO Pcmn r o) => Asm.Pcmn r o
  | PArith (Pgetcanary rd) => Asm.Pgetcanary rd
  | PArith (Pflis rd f) => Asm.Pflis rd f
  | PArith (Pbits_of_single rd rf) => Asm.Pbits_of_single rd rf
  | PArith (Pmovw rd i) => Asm.Pmovw rd i
  | PArith (Pmovt rd i) => Asm.Pmovt rd i
  | PArith (Pbfc rd i1 i2) => Asm.Pbfc rd i1 i2
  | PArith (Pbfi rd rs i1 i2) => Asm.Pbfi rd rs i1 i2
  | PArith (Pflid rd f) => Asm.Pflid rd f
  | PArith (Pftosizd rd rs) => Asm.Pftosizd rd rs
  | PArith (Pftouizd rd rs) => Asm.Pftouizd rd rs
  | PArith (Pftosizs rd rs) => Asm.Pftosizs rd rs
  | PArith (Pftouizs rd rs) => Asm.Pftouizs rd rs
  | PArith (Pmovite c rd o1 o2) => Asm.Pmovite c rd o1 o2
  | PArith (Pfmovite c rd rs1 rs2) => Asm.Pfmovite c rd rs1 rs2
  (* Load instructions *)
  | PLoad (Pcldi Pldr rd ra o) => Asm.Pldr rd ra o
  | PLoad (Pcldi Pldr_a rd ra o) => Asm.Pldr_a rd ra o
  | PLoad (Pcldi Pldrb rd ra o) => Asm.Pldrb rd ra o
  | PLoad (Pcldi Pldrh rd ra o) => Asm.Pldrh rd ra o
  | PLoad (Pcldi Pldrsb rd ra o) => Asm.Pldrsb rd ra o
  | PLoad (Pcldi Pldrsh rd ra o) => Asm.Pldrsh rd ra o
  | PLoad (Pcldf Pfldd rd ra i) => Asm.Pfldd rd ra i
  | PLoad (Pcldf Pfldd_a rd ra i) => Asm.Pfldd_a rd ra i
  | PLoad (Pcldf Pflds rd ra i) => Asm.Pflds rd ra i
  (* Store instructions *)
  | PStore (Pcsti Pstr rd ra o) => Asm.Pstr rd ra o
  | PStore (Pcsti Pstr_a rd ra o) => Asm.Pstr_a rd ra o
  | PStore (Pcsti Pstrb rd ra o) => Asm.Pstrb rd ra o
  | PStore (Pcsti Pstrh rd ra o) => Asm.Pstrh rd ra o
  | PStore (Pcstf Pfstd rd ra i) => Asm.Pfstd rd ra i
  | PStore (Pcstf Pfstd_a rd ra i) => Asm.Pfstd_a rd ra i
  | PStore (Pcstf Pfsts rd ra i) => Asm.Pfsts rd ra i
  (* Others *)
  | Pallocframe sz linkofs => Asm.Pallocframe sz linkofs
  | Pfreeframe sz linkofs => Asm.Pfreeframe sz linkofs
  | Ploadsymbol rd id p => Asm.Ploadsymbol rd id p
  | Pnop r => Asm.Pnop r
  | Pcfi_rel_offset ofs => Asm.Pcfi_rel_offset ofs
  | Psdiv rd r1 r2 => Asm.Psdiv rd r1 r2
  | Pudiv rd r1 r2 => Asm.Pudiv rd r1 r2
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

Definition unfold_body (lb: list basic) : Asm.code :=
  List.map basic_to_instruction lb.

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
    do bo_is <- OK (unfold_body (body bb));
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
