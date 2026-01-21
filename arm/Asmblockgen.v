(* *************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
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

(* This code is heavily inspired from aarch64/Asmgen.v and arm/Asmgen.v *)

Require Import Coqlib.
Require Import Errors AST Integers Floats Op.
Require Import Locations Compopts.
Require Import Machblock Asm Asmblock.
Require Import MemcpyTypes.

Local Open Scope list_scope.
Local Open Scope error_monad_scope.


(* Global block notations and definitions *)
Definition bcode := list basic.

Program Definition single_basic (bi: basic): bblock :=
  {| header := nil; body:= bi :: nil; exit := None |}.

(* insert [bi] at the head of [k] *)
Program Definition insert_basic (bi: basic) (k: bblocks): bblocks :=
  match k with
  | bb :: k' =>
    match bb.(header) with
    | nil => {| header := nil; body := bi :: (body bb); exit := exit bb |} :: k'
    | _ => (single_basic bi) :: k
    end
  | _ => (single_basic bi) :: k
  end.

Notation "bi ::b k" := (insert_basic bi k) (at level 49, right associativity).

(* NB: this notation helps the Coq typechecker to infer coercion [PArith] in [bcode] expressions *)
(** Alignment check for symbols *)
Notation "i ::bi k" := (cons (A := basic) i k) (at level 49, right associativity).
Notation "a @@ b" := (app a b) (at level 49, right associativity).

(* The pop_bc and push_bc functions are used to adapt the output of some definitions
   in bblocks format and avoid some redefinitions. *)

(* pop_bc takes the body of the first bblock in the list if it does not have a header. *)
Definition pop_bc (k: bblocks): bcode :=
  match k with
  | bb :: k' =>
      match bb.(header) with
      | nil => (body bb)
      | _ => nil
      end
  | _ => nil
  end.

(* push_bc tries to overwrite code in the first bblock if it does not have a header,
   otherwise, a new bblock is created and appended to the list. *)
Program Definition push_bc (bc: bcode) (k:bblocks): bblocks :=
  match bc with
  | bi :: bc' =>
      match k with
      | bb :: k' =>
          match bb.(header) with
          | nil => {| header := nil; body := bc; exit := exit bb |} :: k'
          | _ => {| header := nil; body := bc; exit := None |} :: k
          end
      | _ => {| header := nil; body := bc; exit := None |} :: nil
      end
  | nil => k
  end.
Next Obligation.
  simpl; auto.
Qed.
Next Obligation.
  simpl; auto.
Qed.
Next Obligation.
  simpl; auto.
Qed.

Parameter symbol_is_aligned : ident -> Z -> bool.
(** [symbol_is_aligned id sz] checks whether the symbol [id] is [sz] aligned *)


(** Extracting integer or float registers. *)

Definition ireg_of (r: mreg) : res ireg :=
  match preg_of r with IR mr => OK mr | _ => Error(msg "Asmgen.ireg_of") end.

Definition freg_of (r: mreg) : res freg :=
  match preg_of r with FR mr => OK mr | _ => Error(msg "Asmgen.freg_of") end.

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

Fixpoint decompose_int_arm (N: nat) (n p: int) : list int :=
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

Fixpoint decompose_int_thumb (N: nat) (n p: int) : list int :=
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

Definition iterate_op (op1 op2: shift_op -> basic) (l: list int) (k: bcode) :=
  match l with
  | nil =>
      op1 (SOimm Int.zero) ::bi k                 (**r should never happen *)
  | i :: l' =>
      op1 (SOimm i) :: map (fun i => op2 (SOimm i)) l' ++ k
  end.


(** Smart constructors for integer immediate arguments. *)

Definition loadimm_word (r: ireg) (n: int) (k: bcode) :=
  let hi := Int.shru n (Int.repr 16) in
  if Int.eq hi Int.zero
  then Pmovw n r ::bi k
  else Pmovw (Int.zero_ext 16 n) r ::bi Pmovt hi r r ::bi k.

Definition loadimm (r: ireg) (n: int) (k: bcode) :=
  let d1 := decompose_int n in
  let d2 := decompose_int (Int.not n) in
  let l1 := List.length d1 in
  let l2 := List.length d2 in
  if Nat.leb l1 1%nat then
    Pmov r (SOimm n) ::bi k
  else if Nat.leb l2 1%nat then
    Pmvn r (SOimm (Int.not n)) ::bi k
  else if Archi.thumb2_support then
    loadimm_word r n k
  else if Nat.leb l1 l2 then
    iterate_op (Pmov r) (Porr r r) d1 k
  else
    iterate_op (Pmvn r) (Pbic r r) d2 k.

Definition addimm (r1 r2: ireg) (n: int) (k: bcode) :=
  if Int.ltu (Int.repr (-256)) n then
    Psub r1 r2 (SOimm (Int.neg n)) ::bi k
  else
   (let d1 := decompose_int n in
    let d2 := decompose_int (Int.neg n) in
    if Nat.leb (List.length d1) (List.length d2)
    then iterate_op (Padd r1 r2) (Padd r1 r1) d1 k
    else iterate_op (Psub r1 r2) (Psub r1 r1) d2 k).

Definition rsubimm (r1 r2: ireg) (n: int) (k: bcode) :=
  iterate_op (Prsb r1 r2) (Padd r1 r1) (decompose_int n) k.

Definition andimm (r1 r2: ireg) (n: int) (k: bcode) :=
  if is_immed_arith n
  then Pand r1 r2 (SOimm n) ::bi k
  else iterate_op (Pbic r1 r2) (Pbic r1 r1) (decompose_int (Int.not n)) k.

Definition orimm  (r1 r2: ireg) (n: int) (k: bcode) :=
  iterate_op (Porr r1 r2) (Porr r1 r1) (decompose_int n) k.

Definition xorimm  (r1 r2: ireg) (n: int) (k: bcode) :=
  iterate_op (Peor r1 r2) (Peor r1 r1) (decompose_int n) k.

(** Translation of a shift immediate operation (type [Op.shift]) *)

Definition transl_shift (s: shift) (r: ireg) : shift_op :=
  match s with
 | Slsl n => SOlsl r (s_amount n)
  | Slsr n => SOlsr r (s_amount n)
  | Sasr n => SOasr r (s_amount n)
  | Sror n => SOror r (s_amount n)
  end.

(** Translation of a condition.  Prepends to [k] the instructions
  for the conditional evaluation. *)

Definition transl_cond (cond: condition) (args: list mreg) (k: bcode) :=
  match cond, args with
  | Ccomp c, a1 :: a2 :: nil =>
      do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pcmp r1 (SOreg r2) ::bi k)
  | Ccompu c, a1 :: a2 :: nil =>
      do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pcmp r1 (SOreg r2) ::bi k)
  | Ccompshift c s, a1 :: a2 :: nil =>
      do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pcmp r1 (transl_shift s r2) ::bi k)
  | Ccompushift c s, a1 :: a2 :: nil =>
      do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pcmp r1 (transl_shift s r2) ::bi k)
  | Ccompimm c n, a1 :: nil =>
      do r1 <- ireg_of a1;
      OK (if is_immed_arith n then
            Pcmp r1 (SOimm n) ::bi k
          else if is_immed_arith (Int.neg n) then
            Pcmn r1 (SOimm (Int.neg n)) ::bi k
          else
            loadimm IR14 n (Pcmp r1 (SOreg IR14) ::bi k))
  | Ccompuimm c n, a1 :: nil =>
      do r1 <- ireg_of a1;
      OK (if is_immed_arith n then
            Pcmp r1 (SOimm n) ::bi k
          else if is_immed_arith (Int.neg n) then
            Pcmn r1 (SOimm (Int.neg n)) ::bi k
          else
            loadimm IR14 n (Pcmp r1 (SOreg IR14) ::bi k))
  | Ccompf cmp, a1 :: a2 :: nil =>
      do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfcmpd r1 r2 ::bi k)
  | Cnotcompf cmp, a1 :: a2 :: nil =>
      do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfcmpd r1 r2 ::bi k)
  | Ccompfzero cmp, a1 :: nil =>
      do r1 <- freg_of a1;
      OK (Pfcmpzd r1 ::bi k)
  | Cnotcompfzero cmp, a1 :: nil =>
      do r1 <- freg_of a1;
      OK (Pfcmpzd r1 ::bi k)
  | Ccompfs cmp, a1 :: a2 :: nil =>
      do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfcmps r1 r2 ::bi k)
  | Cnotcompfs cmp, a1 :: a2 :: nil =>
      do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfcmps r1 r2 ::bi k)
  | Ccompfszero cmp, a1 :: nil =>
      do r1 <- freg_of a1;
      OK (Pfcmpzs r1 ::bi k)
  | Cnotcompfszero cmp, a1 :: nil =>
      do r1 <- freg_of a1;
      OK (Pfcmpzs r1 ::bi k)
  | _, _ =>
      Error(msg "Asmgen.transl_cond")
  end.

Definition cond_for_signed_cmp (cmp: comparison) :=
  match cmp with
  | Ceq => TCeq
  | Cne => TCne
  | Clt => TClt
  | Cle => TCle
  | Cgt => TCgt
  | Cge => TCge
  end.

Definition cond_for_unsigned_cmp (cmp: comparison) :=
  match cmp with
  | Ceq => TCeq
  | Cne => TCne
  | Clt => TClo
  | Cle => TCls
  | Cgt => TChi
  | Cge => TChs
  end.

Definition cond_for_float_cmp (cmp: comparison) :=
  match cmp with
  | Ceq => TCeq
  | Cne => TCne
  | Clt => TCmi
  | Cle => TCls
  | Cgt => TCgt
  | Cge => TCge
  end.

Definition cond_for_float_not_cmp (cmp: comparison) :=
  match cmp with
  | Ceq => TCne
  | Cne => TCeq
  | Clt => TCpl
  | Cle => TChi
  | Cgt => TCle
  | Cge => TClt
  end.

Definition cond_for_cond (cond: condition) :=
  match cond with
  | Ccomp cmp => cond_for_signed_cmp cmp
  | Ccompu cmp => cond_for_unsigned_cmp cmp
  | Ccompshift cmp s => cond_for_signed_cmp cmp
  | Ccompushift cmp s => cond_for_unsigned_cmp cmp
  | Ccompimm cmp n => cond_for_signed_cmp cmp
  | Ccompuimm cmp n => cond_for_unsigned_cmp cmp
  | Ccompf cmp => cond_for_float_cmp cmp
  | Cnotcompf cmp => cond_for_float_not_cmp cmp
  | Ccompfzero cmp => cond_for_float_cmp cmp
  | Cnotcompfzero cmp => cond_for_float_not_cmp cmp
  | Ccompfs cmp => cond_for_float_cmp cmp
  | Cnotcompfs cmp => cond_for_float_not_cmp cmp
  | Ccompfszero cmp => cond_for_float_cmp cmp
  | Cnotcompfszero cmp => cond_for_float_not_cmp cmp
  end.

Definition transl_op (op: operation) (args: list mreg) (res: mreg) (k: bcode) :=
  match op, args with
  | Omove, a1 :: nil =>
      match preg_of res, preg_of a1 with
      | IR r, IR a => OK (Pmov r (SOreg a) ::bi k)
      | FR r, FR a => OK (Pfcpyd r a ::bi k)
      |  _  ,  _   => Error(msg "Asmblockgen.Omove")
      end
  | Ocopy, a1 :: a2 :: nil =>
      assertion (mreg_eq res a1);
      OK (Pnop false ::bi k)
  | Ocopyimm _, a1 :: nil =>
      assertion (mreg_eq res a1);
      OK (Pnop false ::bi k)
  | Ointconst n, nil =>
      do r <- ireg_of res;
      OK (loadimm r n k)
  | Ofloatconst f, nil =>
      do r <- freg_of res;
      OK (Pflid r f ::bi k)
  | Osingleconst f, nil =>
      do r <- freg_of res;
      OK (Pflis f r ::bi k)
  | Oaddrsymbol s ofs, nil =>
      do r <- ireg_of res;
      OK (Ploadsymbol r s ofs ::bi k)
  | Oaddrstack n, nil =>
      do r <- ireg_of res;
      OK (addimm r IR13 (Ptrofs.to_int n) k)
  | Ocast8signed, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (if Archi.thumb2_support then
            Psbfx Int.zero (Int.repr 8) r r1 ::bi k
          else
            Pmov r (SOlsl r1 (Int.repr 24)) ::bi
            Pmov r (SOasr r (Int.repr 24)) ::bi k)
  | Ocast16signed, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (if Archi.thumb2_support then
            Psbfx Int.zero (Int.repr 16) r r1 ::bi k
          else
            Pmov r (SOlsl r1 (Int.repr 16)) ::bi
            Pmov r (SOasr r (Int.repr 16)) ::bi k)
  | Oadd, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Padd r r1 (SOreg r2) ::bi k)
  | Oaddshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Padd r r1 (transl_shift s r2) ::bi k)
  | Oaddimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (addimm r r1 n k)
  | Osub, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Psub r r1 (SOreg r2) ::bi k)
  | Osubshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Psub r r1 (transl_shift s r2) ::bi k)
  | Orsubshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Prsb r r1 (transl_shift s r2) ::bi k)
  | Orsubimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (rsubimm r r1 n k)
  | Omul, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pmul r r1 r2 ::bi k)
  | Omla, a1 :: a2 :: a3 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      do r2 <- ireg_of a2; do r3 <- ireg_of a3;
      OK (Pmla r r1 r2 r3 ::bi k)
  | Omls, a1 :: a2 :: a3 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      do r2 <- ireg_of a2; do r3 <- ireg_of a3;
      OK (Pmls r r1 r2 r3 ::bi k)
  | Omulhs, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Psmull IR14 r r1 r2 ::bi k)
  | Omulhu, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pumull IR14 r r1 r2 ::bi k)
  | Odiv, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      if Archi.hardware_idiv tt then
        OK (Psdiv r r1 r2 ::bi k)
      else
        assertion (mreg_eq res R0);
        assertion (mreg_eq a1 R0);
        assertion (mreg_eq a2 R1);
        OK (Psdiv r r1 r2 ::bi k)
  | Odivu, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      if Archi.hardware_idiv tt then
        OK (Pudiv r r1 r2 ::bi k)
      else
        assertion (mreg_eq res R0);
        assertion (mreg_eq a1 R0);
        assertion (mreg_eq a2 R1);
        OK (Pudiv r r1 r2 ::bi k)
  | Oand, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pand r r1 (SOreg r2) ::bi k)
  | Oandshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pand r r1 (transl_shift s r2) ::bi k)
  | Oandimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (andimm r r1 n k)
  | Oor, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Porr r r1 (SOreg r2) ::bi k)
  | Oorshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Porr r r1 (transl_shift s r2) ::bi k)
  | Oorimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (orimm r r1 n k)
  | Oxor, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Peor r r1 (SOreg r2) ::bi k)
  | Oxorshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Peor r r1 (transl_shift s r2) ::bi k)
  | Oxorimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (xorimm r r1 n k)
  | Obic, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pbic r r1 (SOreg r2) ::bi k)
  | Obicshift s, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pbic r r1 (transl_shift s r2) ::bi k)
  | Onot, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Pmvn r (SOreg r1) ::bi k)
  | Onotshift s, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Pmvn r (transl_shift s r1) ::bi k)
  | Oshl, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Plsl r r1 r2 ::bi k)
  | Oshr, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Pasr r r1 r2 ::bi k)
  | Oshru, a1 :: a2 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1; do r2 <- ireg_of a2;
      OK (Plsr r r1 r2 ::bi k)
  | Oshift s, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Pmov r (transl_shift s r1) ::bi k)
  | Oshrximm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      if Int.eq n Int.zero then
        OK (Pmov r (SOreg r1) ::bi k)
      else if Int.eq n Int.one then
        OK (Padd IR14 r1 (SOlsr r1 (Int.repr 31)) ::bi
            Pmov r (SOasr IR14 n) ::bi k)
      else
        OK (Pmov IR14 (SOasr r1 (Int.repr 31)) ::bi
            Padd IR14 r1 (SOlsr IR14 (Int.sub Int.iwordsize n)) ::bi
            Pmov r (SOasr IR14 n) ::bi k)
  | Onegf, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfnegd r r1 ::bi k)
  | Oabsf, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfabsd r r1 ::bi k)
  | Oaddf, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfaddd r r1 r2 ::bi k)
  | Osubf, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfsubd r r1 r2 ::bi k)
  | Omulf, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfmuld r r1 r2 ::bi k)
  | Omlaf, a1 :: a2 :: a3 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- freg_of a1; do r2 <- freg_of a2; do r3 <- freg_of a3;
      OK (Pfmlad r1 r2 r3 ::bi k)
  | Omlsf, a1 :: a2 :: a3 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- freg_of a1; do r2 <- freg_of a2; do r3 <- freg_of a3;
      OK (Pfmlsd r1 r2 r3 ::bi k)
  | Odivf, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfdivd r r1 r2 ::bi k)
  | Onegfs, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfnegs r r1 ::bi k)
  | Oabsfs, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfabss r r1 ::bi k)
  | Oaddfs, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfadds r r1 r2 ::bi k)
  | Osubfs, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfsubs r r1 r2 ::bi k)
  | Omulfs, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfmuls r r1 r2 ::bi k)
  | Omlafs, a1 :: a2 :: a3 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- freg_of a1; do r2 <- freg_of a2; do r3 <- freg_of a3;
      OK (Pfmlas r1 r2 r3 ::bi k)
  | Omlsfs, a1 :: a2 :: a3 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- freg_of a1; do r2 <- freg_of a2; do r3 <- freg_of a3;
      OK (Pfmlss r1 r2 r3 ::bi k)
  | Odivfs, a1 :: a2 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1; do r2 <- freg_of a2;
      OK (Pfdivs r r1 r2 ::bi k)
  | Osingleoffloat, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfcvtsd r r1 ::bi k)
  | Ofloatofsingle, a1 :: nil =>
      do r <- freg_of res; do r1 <- freg_of a1;
      OK (Pfcvtds r r1 ::bi k)
  | Ointoffloat, a1 :: nil =>
      do r <- ireg_of res; do r1 <- freg_of a1;
      OK (Pftosizd r r1 ::bi k)
  | Ointuoffloat, a1 :: nil =>
      do r <- ireg_of res; do r1 <- freg_of a1;
      OK (Pftouizd r r1 ::bi k)
  | Ofloatofint, a1 :: nil =>
      do r <- freg_of res; do r1 <- ireg_of a1;
      OK (Pfsitod r r1 ::bi k)
  | Ofloatofintu, a1 :: nil =>
      do r <- freg_of res; do r1 <- ireg_of a1;
      OK (Pfuitod r r1 ::bi k)
  | Ointofsingle, a1 :: nil =>
      do r <- ireg_of res; do r1 <- freg_of a1;
      OK (Pftosizs r r1 ::bi k)
  | Ointuofsingle, a1 :: nil =>
      do r <- ireg_of res; do r1 <- freg_of a1;
      OK (Pftouizs r r1 ::bi k)
  | Osingleofint, a1 :: nil =>
      do r <- freg_of res; do r1 <- ireg_of a1;
      OK (Pfsitos r r1 ::bi k)
  | Osingleofintu, a1 :: nil =>
      do r <- freg_of res; do r1 <- ireg_of a1;
      OK (Pfuitos r r1 ::bi k)
  | Ocmp cmp, _ =>
      do r <- ireg_of res;
      transl_cond cmp args
        (Pmovite (cond_for_cond cmp) r (SOimm Int.one) (SOimm Int.zero) ::bi k)
  | Osel cmp, a1 :: a2 :: args =>
      match preg_of res with
      | IR r =>
          do r1 <- ireg_of a1; do r2 <- ireg_of a2;
          if ireg_eq r1 r2 then
            OK (Pmov r (SOreg r1) ::bi k)
          else
            transl_cond cmp args
              (Pmovite (cond_for_cond cmp) r (SOreg r1) (SOreg r2) ::bi k)
      | FR r =>
          do r1 <- freg_of a1; do r2 <- freg_of a2;
          if freg_eq r1 r2 then
            OK (Pfcpyd r r1 ::bi k)
          else
            transl_cond cmp args
              (Pfmovite (cond_for_cond cmp) r r1 r2 ::bi k)
      | _ =>
          Error(msg "Asmgen.Osel")
      end
  | Obits_of_single, a1 :: nil =>
      do r <- ireg_of res;
      do r1 <- freg_of a1;
      OK (Pbits_of_single r r1 ::bi k)
  | Ohibits_of_float, a1 :: nil =>
      do r <- ireg_of res;
      do r1 <- freg_of a1;
      OK (Phibits_of_float r r1 ::bi k)
  | Osingle_of_bits, a1 :: nil =>
      do r <- freg_of res;
      do r1 <- ireg_of a1;
      OK (Psingle_of_bits r r1 ::bi k)
  | (Osbfx lsb sz), a1 :: nil =>
      do r  <- ireg_of res;
      do r1 <- ireg_of a1;
      OK (Psbfx lsb sz r r1 ::bi k)
  | (Oubfx lsb sz), a1 :: nil =>
      do r  <- ireg_of res;
      do r1 <- ireg_of a1;
      OK (Pubfx lsb sz r r1 ::bi k)
  | (Obfc lsb sz), a1 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- ireg_of a1;
      OK (Pbfc lsb sz r1 r1 ::bi k)
  | (Obfi lsb sz), a1 :: a2 :: nil =>
      assertion (mreg_eq a1 res);
      do r1 <- ireg_of a1;
      do r2 <- ireg_of a2;
      OK (Pbfi lsb sz r1 r1 r2 ::bi k)
  | Ogetcanary, nil =>
      do r <- ireg_of res;
      OK (Pgetcanary r ::bi k)
  | Oaddimm_reg n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (addimm r r1 n k)
  | OEaddimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Padd r r1 (SOimm n) ::bi k)
  | OEsubimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Psub r r1 (SOimm n) ::bi k)
  | OErsbimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Prsb r r1 (SOimm n) ::bi k)
  | OEandimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Pand r r1 (SOimm n) ::bi k)
  | OEbicimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Pbic r r1 (SOimm n) ::bi k)
  | OEorrimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Porr r r1 (SOimm n) ::bi k)
  | OEeorimm n, a1 :: nil =>
      do r <- ireg_of res; do r1 <- ireg_of a1;
      OK (Peor r r1 (SOimm n) ::bi k)
  | OEmovimm n, nil =>
      do r <- ireg_of res;
      OK (Pmov r (SOimm n) ::bi k)
  | OEmvnimm n, nil =>
      do r <- ireg_of res;
      OK (Pmvn r (SOimm n) ::bi k)
  | _, _ => Error (msg "Asmblockgen.transl_op")
  end.

(** Accessing data in the stack frame. *)

Definition indexed_memory_access
    (mk_instr: ireg -> int -> basic)
    (mk_immed: int -> int)
    (base: ireg) (n: int) (k: bcode) :=
  let n1 := mk_immed n in
  if Int.eq n n1
  then mk_instr base n ::bi k
  else addimm IR14 base (Int.sub n n1) (mk_instr IR14 n1 ::bi k).

Definition loadind_int (base: ireg) (ofs: ptrofs) (dst: ireg) (k: bcode) :=
  indexed_memory_access (fun base n => Pldr dst base (SOimm n)) mk_immed_mem_word base (Ptrofs.to_int ofs) k.

Definition storeind_int (base: ireg) (ofs: ptrofs) (dst: ireg) (k: bcode) :=
  indexed_memory_access (fun base n => Pstr dst base (SOimm n)) mk_immed_mem_word base (Ptrofs.to_int ofs) k.

Definition loadind (base: ireg) (ofs: ptrofs) (ty: typ) (dst: mreg) (k: bcode) :=
  let ofs := Ptrofs.to_int ofs in
  match ty, preg_of dst with
  | Tint, IR r =>
      OK (indexed_memory_access (fun base n => Pldr r base (SOimm n)) mk_immed_mem_word base ofs k)
  | Tany32, IR r =>
      OK (indexed_memory_access (fun base n => Pldr_a r base (SOimm n)) mk_immed_mem_word base ofs k)
  | Tsingle, FR r =>
      OK (indexed_memory_access (Pflds r) mk_immed_mem_float base ofs k)
  | Tfloat, FR r =>
      OK (indexed_memory_access (Pfldd r) mk_immed_mem_float base ofs k)
  | Tany64, FR r =>
      OK (indexed_memory_access (Pfldd_a r) mk_immed_mem_float base ofs k)
  | _, _ =>
      Error (msg "Asmgen.loadind")
  end.

Definition storeind (src: mreg) (base: ireg) (ofs: ptrofs) (ty: typ) (k: bcode) :=
  let ofs := Ptrofs.to_int ofs in
  match ty, preg_of src with
  | Tint, IR r =>
      OK (indexed_memory_access (fun base n => Pstr r base (SOimm n)) mk_immed_mem_word base ofs k)
  | Tany32, IR r =>
      OK (indexed_memory_access (fun base n => Pstr_a r base (SOimm n)) mk_immed_mem_word base ofs k)
  | Tsingle, FR r =>
      OK (indexed_memory_access (Pfsts r) mk_immed_mem_float base ofs k)
  | Tfloat, FR r =>
      OK (indexed_memory_access (Pfstd r) mk_immed_mem_float base ofs k)
  | Tany64, FR r =>
      OK (indexed_memory_access (Pfstd_a r) mk_immed_mem_float base ofs k)
  | _, _ =>
      Error (msg "Asmgen.storeind")
  end.

(** This is a variant of [storeind] that is used to save the return address
  at the beginning of a function.  It uses [R12] instead of [R14] as
  temporary register. *)

Definition save_lr (ofs: ptrofs) (k: bcode) :=
  let n := Ptrofs.to_int ofs in
  let n1 := mk_immed_mem_word n in
  if Int.eq n n1
  then Pstr IR14 IR13 (SOimm n) ::bi k
  else addimm IR12 IR13 (Int.sub n n1) (Pstr IR14 IR12 (SOimm n1) ::bi k).

Definition save_lr_preserves_R12 (ofs: ptrofs) : bool :=
  let n := Ptrofs.to_int ofs in
  let n1 := mk_immed_mem_word n in
  Int.eq n n1.

(** Translation of memory accesses *)

Definition transl_memory_access
     (mk_instr_imm: ireg -> int -> basic)
     (mk_instr_gen: option (ireg -> shift_op -> basic))
     (mk_immed: int -> int)
     (addr: addressing) (args: list mreg) (k: bcode) :=
  match addr, args with
  | Aindexed n, a1 :: nil =>
      do r1 <- ireg_of a1;
      OK (indexed_memory_access mk_instr_imm mk_immed r1 n k)
  | Aindexed2, a1 :: a2 :: nil =>
      match mk_instr_gen with
      | Some f =>
          do r1 <- ireg_of a1; do r2 <- ireg_of a2;
          OK (f r1 (SOreg r2) :: k)
      | None =>
          Error (msg "Asmgen.Aindexed2")
      end
  | Aindexed2shift s, a1 :: a2 :: nil =>
      match mk_instr_gen with
      | Some f =>
          do r1 <- ireg_of a1; do r2 <- ireg_of a2;
          OK (f r1 (transl_shift s r2) :: k)
      | None =>
          Error (msg "Asmgen.Aindexed2shift")
      end
  | Ainstack n, nil =>
      OK (indexed_memory_access mk_instr_imm mk_immed IR13 (Ptrofs.to_int n) k)
  | _, _ =>
      Error(msg "Asmgen.transl_memory_access")
  end.

Definition transl_memory_access_int
     (mk_instr: ireg -> ireg -> shift_op -> basic)
     (mk_immed: int -> int)
     (dst: mreg) (addr: addressing) (args: list mreg) (k: bcode) :=
  do rd <- ireg_of dst;
  transl_memory_access
    (fun r n => mk_instr rd r (SOimm n))
    (Some (mk_instr rd))
    mk_immed addr args k.

Definition transl_memory_access_float
     (mk_instr: freg -> ireg -> int -> basic)
     (mk_immed: int -> int)
     (dst: mreg) (addr: addressing) (args: list mreg) (k: bcode) :=
  do rd <- freg_of dst;
  transl_memory_access
    (mk_instr rd)
    None
    mk_immed addr args k.

Definition transl_load (trap : trapping_mode)
           (chunk: memory_chunk) (addr: addressing)
           (args: list mreg) (dst: mreg) (k: bcode) :=
  match trap with
  | NOTRAP => Error (msg "Asmgen.transl_load non-trapping loads unsupported on Arm")
  | TRAP =>
  match chunk with
  | Mint8signed =>
      transl_memory_access_int (fun r => Pldrsb r) mk_immed_mem_small dst addr args k
  | Mint8unsigned =>
      transl_memory_access_int (fun r => Pldrb r) mk_immed_mem_word dst addr args k
  | Mint16signed =>
      transl_memory_access_int (fun r => Pldrsh r) mk_immed_mem_small dst addr args k
  | Mint16unsigned =>
      transl_memory_access_int (fun r => Pldrh r) mk_immed_mem_small dst addr args k
  | Mint32 =>
      transl_memory_access_int (fun r => Pldr r) mk_immed_mem_word dst addr args k
  | Mfloat32 =>
      transl_memory_access_float (fun r => Pflds r) mk_immed_mem_float dst addr args k
  | Mfloat64 =>
      transl_memory_access_float (fun r => Pfldd r) mk_immed_mem_float dst addr args k
  | _ =>
      Error (msg "Asmgen.transl_load")
  end
  end.

Definition transl_store (chunk: memory_chunk) (addr: addressing)
                       (args: list mreg) (src: mreg) (k: bcode) :=
  match chunk with
  | Mint8unsigned =>
      transl_memory_access_int (fun r => Pstrb r) mk_immed_mem_word src addr args k
  | Mint16unsigned =>
      transl_memory_access_int (fun r => Pstrh r) mk_immed_mem_small src addr args k
  | Mint32 =>
      transl_memory_access_int (fun r => Pstr r) mk_immed_mem_word src addr args k
  | Mfloat32 =>
      transl_memory_access_float (fun r => Pfsts r) mk_immed_mem_float src addr args k
  | Mfloat64 =>
      transl_memory_access_float (fun r => Pfstd r) mk_immed_mem_float src addr args k
  | _ =>
      Error (msg "Asmgen.transl_store")
  end.

(** Translation of memory copies *)
Definition extract_memcpy_builtin_arg (barg: builtin_arg mreg) :=
  match barg with
  | BA r => do r' <- ireg_of r; OK (r', Int.zero)
  | BA_addptr (BA r) (BA_int n) => do r' <- ireg_of r; OK (r', n)
  | BA_addrstack ofs => OK (IR13, Ptrofs.to_int ofs)
  | _ => Error (msg "extract_memcpy_builtin_arg: invalid argument")
  end.

Definition indexed_memcpy_access
    (mk_instr: ireg -> ireg -> int -> int -> basic)
    (mk_immed: int -> int)
    (ras rad: ireg) (n1 n2: int) (k: bcode) :=
  let n1' := mk_immed n1 in
  let n2' := mk_immed n2 in
  let (ras', rad') :=
    if negb (PregEq.eq ras IR3) && negb (PregEq.eq rad IR2)
    then (IR2, IR3) else (IR3, IR2) in
  let eqr2 := PregEq.eq ras IR2 && PregEq.eq rad IR2 in
  let eqr3 := PregEq.eq ras IR3 && PregEq.eq rad IR3 in
  match Int.eq n1 n1', Int.eq n2 n2' with
  | true, true => mk_instr ras rad n1' n2' ::bi k
  | false, true =>
      let ras'' := if eqr3 then IR2 else ras' in
      addimm ras'' ras (Int.sub n1 n1') (mk_instr ras'' rad n1' n2' ::bi k)
  | true, false =>
      let rad'' := if eqr2 then IR3 else rad' in
      addimm rad'' rad (Int.sub n2 n2') (mk_instr ras rad'' n1' n2' ::bi k)
  | false, false =>
      if eqr3 then
        addimm rad' rad (Int.sub n2 n2')
        (addimm ras' ras (Int.sub n1 n1')
        (mk_instr ras' rad' n1' n2' ::bi k))
      else
        addimm ras' ras (Int.sub n1 n1')
        (addimm rad' rad (Int.sub n2 n2')
        (mk_instr ras' rad' n1' n2' ::bi k))
  end.

Definition select_memcpy_inst (sz: memcpy_typ) (ras rad: ireg) (ofss ofsd: int) (k: bcode) :=
  let mcpy_inst := fun cpy r1 r2 i1 i2 => PMemcpy cpy r1 r2 (Ofs i1) (Ofs i2) in
  let (mk_instr, mk_immed) :=
    match sz with
    | SZ1 => (mcpy_inst (Pmemcpy8 IR14), mk_immed_mem_word)
    | SZ2 => (mcpy_inst (Pmemcpy16 IR14), mk_immed_mem_small)
    | SZ4 => (mcpy_inst (Pmemcpy32 IR14), mk_immed_mem_word)
    | SZ8 =>
        match Archi.expanse_memcpy_fpu, thumb tt with
        | true, _ =>
            (fun r1 r2 i1 i2 => Pmemcpyf64 r1 r2 FR7 i1 i2, mk_immed_mem_float)
        | false, true =>
            if preg_eq rad IR11
            then (mcpy_inst (Pmemcpy64 IR10 IR14), mk_immed_mem_float)
            else (mcpy_inst (Pmemcpy64 IR11 IR14), mk_immed_mem_float)
        | _, _ =>
            if preg_eq rad IR8 || preg_eq rad IR9
            then (mcpy_inst (Pmemcpy64 IR10 IR11), mk_immed_mem_small)
            else (mcpy_inst (Pmemcpy64 IR8 IR9), mk_immed_mem_small)
        end
    end in
  indexed_memcpy_access mk_instr mk_immed ras rad ofss ofsd k.

Definition transl_memcpy (sz: memcpy_typ) (bargs: list (builtin_arg mreg)) (k: bcode) :=
  match bargs with
  | ba1 :: ba2 :: nil =>
      do (ras, ofss) <- extract_memcpy_builtin_arg ba2;
      do (rad, ofsd) <- extract_memcpy_builtin_arg ba1;
      OK (select_memcpy_inst sz ras rad ofss ofsd k)
  | _ => Error (msg "extract_memcpy_builtin_arg: invalid number of builtin arguments")
  end.

(** Translation of a Machblock instruction. *)

Definition transl_instr_basic (f: Machblock.function) (i: Machblock.basic_inst)
                              (r12_is_parent: bool) (k: bcode) :=
  match i with
  | MBgetstack ofs ty dst =>
      loadind IR13 ofs ty dst k
  | MBsetstack src ofs ty =>
      storeind src IR13 ofs ty k
  | MBgetparam ofs ty dst =>
      do c <- loadind IR12 ofs ty dst k;
      OK (if r12_is_parent
          then c
          else loadind_int IR13 f.(fn_link_ofs) IR12 c)
  | MBop op args res =>
      transl_op op args res k
  | MBload trap chunk addr args dst =>
      transl_load trap chunk addr args dst k
  | MBstore chunk addr args src =>
      transl_store chunk addr args src k
  | MBmemcpy sz bargs =>
      transl_memcpy sz bargs k
  end.

(** Translation of a code sequence *)

Definition it1_is_parent (before: bool) (i: Machblock.basic_inst) : bool :=
  match i with
  | MBsetstack src ofs ty => before
  | MBgetparam ofs ty dst => negb (mreg_eq dst R12)
  | MBop Omove args res => before && negb (mreg_eq res R12)
  | _ => false
  end.

Fixpoint transl_basic_code (f: Machblock.function) (il: list Machblock.basic_inst) (it1p: bool) :=
  match il with
  | nil => OK nil
  | i1 :: il' =>
      do k1 <- transl_basic_code f il' (it1_is_parent it1p i1);
      transl_instr_basic f i1 it1p k1
  end.

Program Definition cons_bblocks (ll: list label) (bdy: list basic) (ex: option control): bblocks :=
  match ex with
  | None =>
    match bdy with
    | nil => {| header := ll; body:= Pnop false ::nil; exit := None |} :: nil
    | _ => {| header := ll; body:= bdy; exit := None |} :: nil
    end
  | _ =>
    match bdy with
    | nil => {| header := ll; body:= nil; exit := ex |} :: nil
    | _ => {| header := ll; body:= bdy; exit := ex |} :: nil
    end
  end.
Next Obligation.
  induction bdy. congruence.
  simpl. auto.
Qed.
Next Obligation.
  destruct ex. simpl. auto.
  congruence.
Qed.
Next Obligation.
  induction bdy. congruence.
  simpl. auto.
Qed.

Definition make_epilogue (f: Machblock.function) : bcode :=
  loadind_int SP f.(fn_retaddr_ofs) RA (Pfreeframe f.(fn_stacksize) f.(fn_link_ofs) ::bi nil).

Definition transl_control (f: Machblock.function) (ctl: control_flow_inst) : res (bcode * control) :=
  match ctl with
  | MBcall sig (inl arg) =>
      do r <- ireg_of arg;
      OK (nil, PCtlFlow (Pblreg r sig))
  | MBcall sig (inr symb) =>
      OK (nil, PCtlFlow (Pblsymb symb sig))
  | MBtailcall sig (inl arg) =>
      do r <- ireg_of arg;
      OK (make_epilogue f, PCtlFlow (Pbreg r sig))
  | MBtailcall sig (inr symb) =>
      OK (make_epilogue f, PCtlFlow (Pbsymb symb sig))
  | MBbuiltin ef args res =>
      OK (nil, Pbuiltin ef (List.map (map_builtin_arg dreg_of) args) (map_builtin_res dreg_of res))
  | MBgoto lbl =>
      OK (nil, PCtlFlow (Pb lbl))
  | MBcond cond args lbl =>
      do ccode <- transl_cond cond args nil;
      OK (ccode, PCtlFlow (Pbc (cond_for_cond cond) lbl))
  | MBreturn =>
      OK (make_epilogue f, PCtlFlow (Pbreg RA f.(Machblock.fn_sig)))
  | MBjumptable arg tbl =>
      do r <- ireg_of arg;
      OK (nil, PCtlFlow (Pbtbl r tbl))
  end.

Definition transl_exit (f: Machblock.function) (ext: option control_flow_inst) : res (bcode*option control) :=
  match ext with
    Some ctl => do (b,c) <- transl_control f ctl; OK (b, Some c)
  | None => OK (nil, None)
  end.

Definition transl_block (f: Machblock.function) (fb: Machblock.bblock) (ep: bool) : res (list bblock) :=
  do (bdy2, ex) <- transl_exit f fb.(Machblock.exit);
  do bdy1 <- transl_basic_code f fb.(Machblock.body) ep;
  OK (cons_bblocks fb.(Machblock.header) (bdy1 @@ bdy2) ex).

Fixpoint transl_blocks (f: Machblock.function) (lmb: list Machblock.bblock) (ep: bool) :=
  match lmb with
  | nil => OK nil
  | mb :: lmb =>
      do lb <- transl_block f mb (if Machblock.header mb then ep else false);
      do lb' <- transl_blocks f lmb false;
      OK (lb @@ lb')
  end.

Program Definition make_prologue (f: Machblock.function) (lb: bblocks) :=
  {| header := nil; body :=
      Pallocframe f.(fn_stacksize) f.(fn_link_ofs) ::bi
      save_lr f.(fn_retaddr_ofs)
        (Pcfi_rel_offset (Ptrofs.to_int f.(fn_retaddr_ofs)) ::bi nil);
        exit := None |} :: lb.

Definition transl_function (f: Machblock.function): res Asmblock.function :=
  do lb <- transl_blocks f f.(Machblock.fn_code) (save_lr_preserves_R12 f.(fn_retaddr_ofs));
  OK (mkfunction f.(Machblock.fn_sig)
    (make_prologue f lb)).

Definition transf_function (f: Machblock.function) : res Asmblock.function :=
  do tf <- transl_function f;
  if zlt Ptrofs.max_unsigned (size_blocks tf.(fn_blocks))
  then Error (msg "code size exceeded")
  else OK tf.

Definition transf_fundef (f: Machblock.fundef) : res Asmblock.fundef :=
  transf_partial_fundef transf_function f.

Definition transf_program (p: Machblock.program) : res Asmblock.program :=
  transform_partial_program transf_fundef p.
