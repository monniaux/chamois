(***************************************************************)
(*                                                             *)
(*             The Compcert verified compiler                  *)
(*                                                             *)
(*           Sylvain Boulmé     Grenoble-INP, VERIMAG          *)
(*           Justus Fasse       UGA, VERIMAG                   *)
(*           Xavier Leroy       INRIA Paris-Rocquencourt       *)
(*           David Monniaux     CNRS, VERIMAG                  *)
(*           Cyril Six          Kalray                         *)
(*           Léo Gourdin        UGA, VERIMAG                   *)
(*           Alexandre Bérard   Framatome, VERIMAG             *)
(*                                                             *)
(*  Copyright Kalray. Copyright VERIMAG. All rights reserved.  *)
(*  This file is distributed under the terms of the INRIA      *)
(*  Non-Commercial License Agreement.                          *)
(*                                                             *)
(* *************************************************************)


(* Asmblock language for arm

NOTE: this file is inspired from
   - aarch64/Asmblock.v
   - kvx/Asmvliw.v
   - kvx/Asmblock.v
*)

(** Abstract syntax and semantics for arm assembly language *)

Require Import Coqlib Zbits Maps.
Require Import AST Integers Floats.
Require Import Op Values Memory Events Globalenvs Smallstep.
Require Import Locations Conventions.
Require Stacklayout.
Require Import OptionMonad Asm.
Require Import Lia.
Require Export Asm.
Require Import Decidableplus.
Require Import Compopts.

Local Open Scope option_monad_scope.

Notation regset := Asm.regset.

(** Control Flow instructions

*)
Inductive cf_instruction: Type :=
  | Pb (lbl: label)                             (**r branch to label *)
  | Pbc (c: testcond) (lbl: label)              (**r conditional branch to label *)
  | Pbsymb (id: qualident) (sg: signature)          (**r branch to symbol *)
  | Pblsymb (id: qualident) (sg: signature)         (**r branch and link to symbol *)
  | Pbreg (r: ireg) (sg: signature)             (**r computed branch *)
  | Pblreg (r: ireg) (sg: signature)            (**r computed branch and link *)
  (** Pseudo-instructions *)
  | Pbtbl (r: ireg) (tbl: list label)           (**r N-way branch through a jump table *)
(* Pbne is not used in the semantics of arm/asm
  | Pbne (lbl: label)                           (**r branch if negative macro *)
*)
  .

(* A builtin is considered as a control-flow instruction, because it could 
 * emit a trace (cf. Machblock semantics).
 * Here, we do not need to have builtins alone in basic-blocks (on the contrary
 * to KVX bundles).
*)

Inductive control: Type :=
  | PCtlFlow  (i: cf_instruction)
  (** Pseudo-instructions *)
  | Pbuiltin (ef: external_function)
             (args: list (builtin_arg dreg)) (res: builtin_res dreg)  (**r built-in function (pseudo) *)
  .

(** Basic instructions *)

(* Loads *)
Inductive ldi: Type :=
  | Pldr          (**r int32 load *)
  | Pldr_a        (**r any32 load to int register *)
  | Pldrb         (**r unsigned int8 load *)
  | Pldrh         (**r unsigned int16 load *)
  | Pldrsb        (**r signed int8 load *)
  | Pldrsh        (**r unsigned int16 load *)
(* post increment load instructions are not used in the semantics of arm/asm
  | Pldr_p        (**r int32 load with post increment *)
  | Pldrb_p       (**r unsigned int8 load with post increment *)
  | Pldrh_p       (**r unsigned int16 load with post increment *)
*)
  .

Inductive ldipi: Type :=
  | Pldr_pi       (**r int32 post-incremented load *)
  | Pldr_api      (**r any32 post-incremented load *)
  | Pldrb_pi      (**r unsigned int8 post-incremented load *)
  | Pldrh_pi      (**r unsigned int16 post-incremented load *)
  | Pldrsb_pi     (**r signed int8 post-incremented load *)
  | Pldrsh_pi     (**r signed int16 post-incremented load *)
  .

Inductive ldf: Type :=
  | Pfldd         (**r float64 load *)
  | Pfldd_a       (**r any64 load to FP reg *)
  | Pflds         (**r float32 load *)
  .

Inductive ld_instruction: Type :=
  | Pcldi (ld: ldi) (rd ra: ireg) (o: shift_op)
  | Pcldf (ld: ldf) (rd: freg) (ra: ireg) (i: int)
  | Pcldipi (ld: ldipi) (rd ra: ireg) (o: shift_op) (**r post-incremented load *)
  | Pclddi (rd1 rd2 ra: ireg) (chk1 chk2: memory_chunk) (i1 i2: int) (**r load double *)
  .

(* Stores *)
Inductive sti: Type :=
  | Pstr          (**r int32 store *)
  | Pstr_a        (**r any32 store from int register *)
  | Pstrb         (**r int8 store *)
  | Pstrh         (**r int16 store *)
(* post increment store instructions are not used in the semantics of arm/asm
  | Pstr_p        (**r int32 store with post increment *)
  | Pstrb_p       (**r unsigned int8 store with post increment *)
  | Pstrh_p       (**r unsigned int16 store with post increment *)
*)
  .

Inductive stipi: Type :=
  | Pstr_pi       (**r int32 post-incremented store *)
  | Pstr_api      (**r any32 post-incremented store *)
  | Pstrb_pi      (**r unsigned int8 post-incremented store *)
  | Pstrh_pi      (**r unsigned int16 post-incremented store *)
  .

Inductive stf: Type :=
  | Pfstd         (**r float64 store *)
  | Pfstd_a       (**r any64 store from FP reg *)
  | Pfsts         (**r float32 store *)
  .

Inductive st_instruction: Type :=
  | Pcsti (st: sti) (rs ra: ireg) (o: shift_op)
  | Pcstf (st: stf) (rs: freg) (ra: ireg) (i: int)
  | Pcstipi (st: stipi) (rs ra: ireg) (o: shift_op) (**r post-incremented store *)
  | Pcstdi (rs1 rs2 ra: ireg) (chk1 chk2: memory_chunk) (i1 i2: int)
  .

(* Memcpys *)
Inductive memcpy_instruction: Type :=
  | Pmemcpy8 (tr: ireg)
  | Pmemcpy16 (tr: ireg)
  | Pmemcpy32 (tr: ireg)
  | Pmemcpy64 (tr1 tr2: ireg)
  | Pmemcpyf64 (tr: freg)
  .

(* Arithmetics *)
Inductive arith_p: Type :=
  | Pgetcanary
  | Pflis (f: float32)                        (**r load float constant *)
  | Pmovw (i: int)                            (**r move 16-bit immediate *)
  .

Inductive arith_pp: Type :=
  | Pubfx (i1 i2: int)                        (**r unsigned bitfield extract *)
  | Psbfx (i1 i2: int)                        (**r signed bitfield extract *)
(* Pclz instruction is not used in the semantics of arm/asm
  | Pclz                                      (**r count leading zeros *)
*)
(* reverse bytes instructions are not used in the semantics of arm/asm
  | Prev                                      (**r reverse bytes and reverse bits *)
  | Prev16                                    (**r reverse bytes and reverse bits *)
*)
  | Pfcpyd                                    (**r float move *)
  | Pfabsd                                    (**r float absolute value *)
  | Pfnegd                                    (**r float opposite *)
  | Pfabss                                    (**r float absolute value *)
  | Pfnegs                                    (**r float opposite *)
  | Pfcvtsd                                   (**r round to single precision *)
  | Pfcvtds                                   (**r expand to double precision *)
(* Pfsqrt instruction is not used in the semantics of arm/asm
  | Pfsqrt                                    (**r floating-point square root. *)
*)
  (* Conversions *)
  | Pfsitod                                   (**r signed int to float *)
  | Pfuitod                                   (**r unsigned int to float *)
  | Pfsitos                                   (**r signed int to float *)
  | Pfuitos                                   (**r unsigned int to float *)
  (* Copies *)
(* integer/float copies are not used in the semantics of arm/asm
  | Pfcpy_fi: freg -> ireg -> instruction     (**r copy integer register to single fp-register *)
*)
  | Psingle_of_bits
  | Pbits_of_single
  | Phibits_of_float
 .

Inductive arith_ro: Type :=
  | Pmov            (**r integer move *)
  | Pmvn            (**r integer complement *)
  .

Inductive arith_app: Type :=
  (* those have to have the same register supplied both times *)
  | Pmovt (i: int)                            (**r set high 16 bits *)
  | Pbfc (i1 i2: int)                         (**r bitfield clear *)
  .

Inductive arith_ppp: Type :=
  | Pasr                                          (**r arithmetic shift right *)
  | Plsl                                          (**r shift left *)
  | Plsr                                          (**r logical shift right *)
  | Pmul                                          (**r integer multiplication *)
  | Pfaddd                                        (**r float addition *)
  | Pfdivd                                        (**r float division *)
  | Pfmuld                                        (**r float multiplication *)
  | Pfsubd                                        (**r float subtraction *)
  | Pfadds                                        (**r float addition *)
  | Pfdivs                                        (**r float division *)
  | Pfmuls                                        (**r float multiplication *)
  | Pfsubs                                        (**r float subtraction *)
  (* has to have the same register supplied both times *)
  | Pbfi (i1 i2: int)                             (**r bitfield clear *)
  .

Inductive arith_rro: Type :=
  | Padd                                          (**r integer addition *)
  | Pand                                          (**r bitwise and *)
  | Pbic                                          (**r bitwise bit-clear *)
  | Peor                                          (**r bitwise exclusive or *)
  | Porr                                          (**r bitwise or *)
  | Prsb                                          (**r integer reverse subtraction *)
  | Psub                                          (**r integer subtraction *)
(* those flag-affecting instructions are not used in the semantics of arm/asm
  | Padc                                          (**r add with carry *)
  | Prsc                                          (**r reverse subtract without carry. *)
  | Psbc                                          (**r add with carry *)
  | Padds                                         (**r integer addition with update of condition flags *)
  | Psubs                                         (**r integer subtraction with update of condition flags *)
  | Prsbs                                         (**r integer reverse subtraction with update of condition flags *)
*)
  .

Inductive arith_afff: Type :=
  | Pfmlad          (**r float multiplication-add *)
  | Pfmlsd          (**r float multiplication-subtract *)
  | Pfmlas          (**r float multiplication-add *)
  | Pfmlss          (**r float multiplication-subtract *)
  .

Inductive arith_rrrr: Type :=
  | Pmla            (**r integer multiply-add *)
  | Pmls            (**r integer multiply-subtract *)
  .

Inductive arith_drrrr: Type :=
  | Psmull          (**r signed multiply long *)
  | Pumull          (**r unsigned multiply long *)
  .

Inductive arith_comparison_f: Type :=
  | Pfcmpzd         (**r float comparison with 0.0 *)
  | Pfcmpzs         (**r float comparison with 0.0 *)
  .

Inductive arith_comparison_ff: Type :=
  | Pfcmpd          (**r float comparison *)
  | Pfcmps          (**r float comparison *)
  .

Inductive arith_comparison_ro: Type :=
  | Pcmp            (**r integer comparison *)
  | Pcmn            (**r integer comparison with opposite *)
  .

(** ARM Asmblock arithmetic categories terminology
 * PArithX: arithmetic instruction with 1 destination register
 * PArithXX: arithmetic instruction with 1 destination and 1 source register
 * PArithAXX: arithmetic instruction with 1 destination and 1 source register using destination register as a source too
 * PArithXXX: arithmetic instruction with 1 destination and 2 source registers
 * PArithXXXX: arithmetic instruction with 1 destination and 3 source registers
 * PArithAXXX: arithmetic instruction with 1 destination and 2 source registers using destination register as source too
 * PArithDXXXX: arithmetic instruction with 2 destination and 2 source registers
 * when
 * - X=P: register is ireg or freg
 * - X=R: register is ireg
 * - X=F: register is freg
 * - X=O: operand is shift_op
 * - PArith=PArithComparison: flags are written *)
Inductive ar_instruction: Type :=
  | PArithP (i: arith_p) (rd: dreg)
  | PArithPP (i: arith_pp) (rd rs: dreg)
  | PArithRO (i: arith_ro) (rd : ireg) (o: shift_op)
  | PArithAPP (i: arith_app) (rd: dreg) (rs: dreg)
  | PArithPPP (i: arith_ppp) (rd r1 r2: dreg)
  | PArithRRO (i: arith_rro) (rd rs: ireg) (o: shift_op)
  | PArithAFFF (i: arith_afff) (rd r1 r2: freg)
  | PArithRRRR (i: arith_rrrr) (rd r1 r2 r3: ireg)
  | PArithDRRRR (i: arith_drrrr) (rd1 rd2 r1 r2: ireg)
  | PArithComparisonF (i: arith_comparison_f) (r1: freg)
  | PArithComparisonFF (i: arith_comparison_ff) (r1 r2: freg)
  | PArithComparisonRO (i: arith_comparison_ro) (r1: ireg) (o: shift_op)
  (* PArithDRRF *)
(* not used in semantics
  | Pfcpy_iif (rd1 rd2: ireg) (rs: freg)                  (**r copy double fp-register to integer register pair *)
*)
  (* Special instructions (affecting destination registers differently) *)
  | Pflid (rd: freg) (f: float)                           (**r load float constant *)
  | Pftosizd (rd: ireg) (rs: freg)                        (**r float to signed int *)
  | Pftouizd (rd: ireg) (rs: freg)                        (**r float to unsigned int *)
  | Pftosizs (rd: ireg) (rs: freg)                        (**r float to signed int *)
  | Pftouizs (rd: ireg) (rs: freg)                        (**r float to unsigned int *)
  | Pmovite (c: testcond) (rd: ireg) (o1 o2: shift_op)    (**r integer conditional move *)
  | Pfmovite (c: testcond) (rd r1 r2: freg)               (**r FP conditional move *)
  .

Inductive basic: Type :=
  | PArith (i: ar_instruction)
  | PLoad (ld: ld_instruction)
  | PStore (st: st_instruction)
  | PMemcpy (cp: memcpy_instruction) (ras rad: ireg) (ns nd: int) (si di: bool) (** atomic copy instruction *)
  | Pallocframe (sz: Z) (linkofs: ptrofs)                 (**r allocate new stack frame *)
  | Pfreeframe (sz: Z) (linkofs: ptrofs)                  (**r deallocate stack frame and restore previous frame *)
  | Ploadsymbol (rd: ireg) (id: qualident) (p: ptrofs)        (**r load the address of a symbol *)
  | Pnop (real: bool)                                     (**r nop instruction *)
(* not used in semantics
  | Pcfi_adjust (ofs: int)                                (**r .cfi_adjust debug directive *)
*)
  | Pcfi_rel_offset (ofs: int)                            (**r .cfi_rel_offset debug directive *)
  (* those arithmetic instructions may stuck *)
  | Psdiv (rd r1 r2: ireg)                                (**r signed division *)
  | Pudiv (rd r1 r2: ireg)                                (**r unsigned division *)
  .

Coercion PCtlFlow: cf_instruction >-> control.
Coercion Pcldi: ldi >-> Funclass.
Coercion Pcldf: ldf >-> Funclass.
Coercion Pcsti: sti >-> Funclass.
Coercion Pcstf: stf >-> Funclass.
Coercion PLoad: ld_instruction >-> basic.
Coercion PStore: st_instruction >-> basic.
Coercion PArithP: arith_p >-> Funclass.
Coercion PArithPP: arith_pp >-> Funclass.
Coercion PArithRO: arith_ro >-> Funclass.
Coercion PArithAPP: arith_app >-> Funclass.
Coercion PArithPPP: arith_ppp >-> Funclass.
Coercion PArithRRO: arith_rro >-> Funclass.
Coercion PArithAFFF: arith_afff >-> Funclass.
Coercion PArithRRRR: arith_rrrr >-> Funclass.
Coercion PArithDRRRR: arith_drrrr >-> Funclass.
Coercion PArithComparisonF: arith_comparison_f >-> Funclass.
Coercion PArithComparisonFF: arith_comparison_ff >-> Funclass.
Coercion PArithComparisonRO: arith_comparison_ro >-> Funclass.
Coercion PArith: ar_instruction >-> basic.

(** * Definition of a bblock

A bblock must contain at least one instruction.

This choice simplifies the definition of [find_bblock] below:
indeed, each address of a code block identifies at most one bblock.
*)

Definition non_empty_body (body: list basic): bool :=
  match body with
  | nil => false
  | _ => true
  end.

Definition non_empty_exit (exit: option control): bool :=
  match exit with
  | None => false
  | _ => true
  end.

Definition non_empty_bblockb (body: list basic) (exit: option control): bool := non_empty_body body || non_empty_exit exit.

(** A bblock is well-formed if he contains at least one instruction. *)

Record bblock := mk_bblock {
  header: list label;
  body: list basic;
  exit: option control;
  correct: Is_true (non_empty_bblockb body exit)
}.

(* FIXME? redundant with definition in Machblock *)
Definition length_opt {A} (o: option A) : nat :=
  match o with
  | Some o => 1
  | None => 0
  end.

Program Definition no_header (bb : bblock) := {| header := nil; body := body bb; exit := exit bb |}.
Next Obligation.
  destruct bb. cbn. assumption.
Defined.

Program Definition stick_header (h : list label) (bb : bblock) := {| header := h; body := body bb; exit := exit bb |}.
Next Obligation.
  destruct bb; cbn. assumption.
Defined.

(* This notion of size induces the notion of "valid" code address given by [find_bblock]

   The result is in Z to be compatible with operations on PC.
*)
Definition size (b:bblock): Z := Z.of_nat (length (header b) + length (body b) + length_opt (exit b)).

Definition bblocks := list bblock.

Fixpoint size_blocks (l: bblocks): Z :=
  match l with
  | nil => 0
  | b :: l =>
     (size b) + (size_blocks l)
  end
  .

Lemma to_nat_pos : forall z:Z, (Z.to_nat z > 0)%nat -> z > 0.
Proof.
  lia.
Qed.

Lemma size_positive (b:bblock): size b > 0.
Proof.
  unfold size. destruct b as [hd bdy ex cor]. cbn.
  destruct ex; destruct bdy; try (apply to_nat_pos; rewrite Nat2Z.id; cbn; lia);
  unfold non_empty_bblockb in cor; simpl in cor.
  inversion cor.
Qed.

Record function : Type := mkfunction { fn_sig: signature; fn_blocks: bblocks }.
Definition fundef := AST.fundef function.
Definition program := AST.program fundef unit.

Definition genv := Genv.t fundef unit.

(** * Operational semantics *)
Section RELSEM.

Variable ge: genv.

(** TODO: redundant w.r.t Machblock ?? *)
Lemma in_dec (lbl: label) (l: list label):  { List.In lbl l } + { ~(List.In lbl l) }.
Proof.
  apply List.in_dec.
  apply Pos.eq_dec.
Qed.

Definition is_label (lbl: label) (bb: bblock) : bool :=
  if in_dec lbl (header bb) then true else false.

Lemma is_label_correct_true lbl bb:
  List.In lbl (header bb) <-> is_label lbl bb = true.
Proof.
  unfold is_label; destruct (in_dec lbl (header bb)); simpl; intuition.
Qed.

Lemma is_label_correct_false lbl bb:
  ~(List.In lbl (header bb)) <-> is_label lbl bb = false.
Proof.
  unfold is_label; destruct (in_dec lbl (header bb)); simpl; intuition.
Qed.

Fixpoint label_pos (lbl: label) (pos: Z) (lb: bblocks) {struct lb} : option Z :=
  match lb with
  | nil => None
  | b :: lb' =>
      if is_label lbl b then Some pos else label_pos lbl (pos + (size b)) lb'
  end.

Definition goto_label (f: function) (lbl: label) (rs: regset) (m: mem) :=
  match label_pos lbl 0 (fn_blocks f) with
  | None => Stuck
  | Some pos =>
      match rs#PC with
      | Vptr b ofs => Next (rs#PC <- (Vptr b (Ptrofs.repr pos))) m
      | _ => Stuck
    end
  end.

(** evaluation of a branch

Warning: PC is assumed to be already pointing on the next instruction !
*)

Definition eval_branch (f: function) (lbl: label) (rs: regset) (m: mem) (ores: option bool) :=
  match ores with
  | None => Stuck
  | Some res => if res then goto_label f lbl rs m else Next rs m
  end.

Definition  eval_neg_branch (f: function) (lbl: label) (rs: regset) (m: mem) (ores: option bool) :=
  match ores with
  | None => Stuck
  | Some res => if res then Next rs m else goto_label f lbl rs m
  end.

Definition exec_cfi (f: function) (cfi: cf_instruction) (rs: regset) (m: mem) :=
  match cfi with
  | Pb lbl =>
      goto_label f lbl rs m
  | Pbc c lbl =>
      eval_branch f lbl rs m (eval_testcond c rs)
  | Pbsymb id sg =>
      Next (rs#PC <- (Genv.symbol_address ge id Ptrofs.zero)) m
  | Pblsymb id sg =>
      Next (rs#RA <- (rs#PC) #PC <- (Genv.symbol_address ge id Ptrofs.zero)) m
  | Pbreg r sg =>
      Next (rs#PC <- (rs#r)) m
  | Pblreg r sg =>
      Next (rs#RA <- (rs#PC) #PC <- (rs#r)) m
  | Pbtbl r tbl =>
      match rs#r with
      | Vint n =>
          match list_nth_z tbl (Int.unsigned n) with
          | None => Stuck
          | Some lbl => goto_label f lbl (rs#RA <- Vundef) m
          end
      | _ => Stuck
      end
  end.

(** execution of loads/stores *)
Definition exec_load_aux (chunk: memory_chunk) (addr: val) (rd: preg)
                         (rs: regset) (m: mem) :=
  match Mem.loadv chunk m addr with
  | Some v => Next (rs#rd <- v) m
  | None => Stuck
  end.

Definition exec_load_pi_aux (chunk: memory_chunk) (addr: val) (rd ra: preg)
                            (rs: regset) (m: mem) :=
  match Mem.loadv chunk m rs#ra with
  | Some v => Next (undef_flags (rs#ra <- addr #rd <- v)) m
  | None => Stuck
  end.

Definition exec_load_double_aux (chk1 chk2: memory_chunk) (addr1 addr2: val) (rd1 rd2: preg) (rs: regset) (m: mem) :=
  match Mem.loadv chk1 m addr1, Mem.loadv chk2 m addr2 with
  | Some v1, Some v2 => Next (rs#rd1 <- v1 #rd2 <- v2) m
  | _, _ => Stuck
  end.

Definition exec_store_aux (chunk: memory_chunk) (addr: val) (rf: preg)
                          (rs: regset) (m: mem) :=
  match Mem.storev chunk m addr rs#rf with
  | Some m' => Next rs m'
  | None => Stuck
  end.

Definition exec_store_pi_aux (chunk: memory_chunk) (addr: val) (rf ra: preg)
                             (rs: regset) (m: mem) :=
  match Mem.storev chunk m rs#ra rs#rf with
  | Some m' => Next (undef_flags (rs#ra <- addr)) m'
  | None => Stuck
  end.

Definition exec_store_double_aux (chk1 chk2: memory_chunk) (addr1 addr2: val) (rf1 rf2: preg) (rs: regset) (m: mem) :=
  match Mem.storev chk1 m addr1 rs#rf1 with
  | Some m' =>
      match Mem.storev chk2 m' addr2 rs#rf2 with
      | Some m'' => Next rs m''
      | None => Stuck
      end
  | None => Stuck
  end.

Definition chunk_ldi (ld: ldi) :=
  match ld with
  | Pldr => Mint32
  | Pldr_a => Many32
  | Pldrb => Mint8unsigned
  | Pldrh => Mint16unsigned
  | Pldrsb => Mint8signed
  | Pldrsh => Mint16signed
  end.

Definition chunk_ldipi (ld: ldipi) :=
  match ld with
  | Pldr_pi => Mint32
  | Pldr_api => Many32
  | Pldrb_pi => Mint8unsigned
  | Pldrh_pi => Mint16unsigned
  | Pldrsb_pi => Mint8signed
  | Pldrsh_pi => Mint16signed
  end.

Definition chunk_ldf (ld: ldf) :=
  match ld with
  | Pfldd => Mfloat64
  | Pfldd_a => Many64
  | Pflds => Mfloat32
  end.

Definition chunk_sti (st: sti) :=
  match st with
  | Pstr => Mint32
  | Pstr_a => Many32
  | Pstrb => Mint8unsigned
  | Pstrh => Mint16unsigned
  end.

Definition chunk_stipi (st: stipi) :=
  match st with
  | Pstr_pi => Mint32
  | Pstr_api => Many32
  | Pstrb_pi => Mint8unsigned
  | Pstrh_pi => Mint16unsigned
  end.

Definition chunk_stf (st: stf) :=
  match st with
  | Pfstd => Mfloat64
  | Pfstd_a => Many64
  | Pfsts => Mfloat32
  end.

Definition exec_load (ld: ld_instruction) (rs: regset) (m: mem) :=
  match ld with
  | Pcldi ldi rd ra o =>
      exec_load_aux (chunk_ldi ldi) (Val.add rs#ra (eval_shift_op o rs)) rd rs m
  | Pcldipi ldi rd ra o =>
      exec_load_pi_aux (chunk_ldipi ldi) (Val.add rs#ra (eval_shift_op o rs)) rd ra rs m
  | Pclddi rd1 rd2 ra chk1 chk2 i1 i2 =>
      exec_load_double_aux chk1 chk2 (Val.add rs#ra (Vint i1)) (Val.add rs#ra (Vint i2)) rd1 rd2 rs m
  | Pcldf ldf rd ra i =>
      exec_load_aux (chunk_ldf ldf) (Val.add rs#ra (Vint i)) rd rs m
  end.

Definition exec_store (st: st_instruction) (rs: regset) (m: mem) :=
  match st with
  | Pcsti sti rf ra o =>
      exec_store_aux (chunk_sti sti) (Val.add rs#ra (eval_shift_op o rs)) rf rs m
  | Pcstipi sti rd ra o =>
      exec_store_pi_aux (chunk_stipi sti) (Val.add rs#ra (eval_shift_op o rs)) rd ra rs m
  | Pcstdi rf1 rf2 ra chk1 chk2 i1 i2 =>
      exec_store_double_aux chk1 chk2 (Val.add rs#ra (Vint i1)) (Val.add rs#ra (Vint i2)) rf1 rf2 rs m
  | Pcstf stf rf ra i =>
      exec_store_aux (chunk_stf stf) (Val.add rs#ra (Vint i)) rf rs m
  end.

(** execution of memcpys *)
Definition exec_memcpy_aux (tr: list dreg) (ras rad: ireg)
                           (ns nd: int) (sz: Z) (si di: bool) (rs: regset) (m: mem) :=
  let addr1 := if si then rs#ras else Val.add rs#ras (Vint ns) in
  let addr2 := if di then rs#rad else Val.add (undef_regs (map DR tr) rs)#rad (Vint nd) in
  let addr1' := Val.add rs#ras (Vint ns) in
  let addr2' := Val.add rs#rad (Vint nd) in
  match addr1, addr2 with
  | Vptr bsrc osrc, Vptr bdst odst =>
      match Mem.loadbytes m bsrc (Ptrofs.unsigned osrc) sz with
      | Some bytes =>
          match Mem.storebytes m bdst (Ptrofs.unsigned odst) bytes with
          | Some m' =>
              match si, di with
              | true, true =>
                  Next (undef_flags ((undef_regs (map DR tr) (rs#ras <- addr1')) #rad <- addr2')) m'
              | true, false =>
                  Next (undef_flags (undef_regs (map DR tr) (rs#ras <- addr1'))) m'
              | false, true =>
                  Next (undef_flags ((undef_regs (map DR tr) rs) #rad <- addr2')) m'
              | false, false =>
                  Next (undef_regs (map DR tr) rs) m'
              end
          | None => Stuck
          end
      | None => Stuck
      end
  | _, _ => Stuck
  end.

Definition exec_memcpy (cp: memcpy_instruction) (ras rad: ireg) (ns nd: int)
                       (si di: bool) (rs: regset) (m: mem) :=
  match cp with
  | Pmemcpy8 tr =>
      if PregEq.eq rad tr || (si && di && PregEq.eq ras rad)
      then Stuck
      else exec_memcpy_aux (IR tr :: nil) ras rad ns nd 1 si di rs m
  | Pmemcpy16 tr =>
      if PregEq.eq rad tr || (si && di && PregEq.eq ras rad)
      then Stuck
      else exec_memcpy_aux (IR tr :: nil) ras rad ns nd 2 si di rs m
  | Pmemcpy32 tr =>
      if PregEq.eq rad tr || (si && di && PregEq.eq ras rad)
      then Stuck
      else exec_memcpy_aux (IR tr :: nil) ras rad ns nd 4 si di rs m
  | Pmemcpy64 tr1 tr2 =>
      if PregEq.eq rad tr1 || PregEq.eq rad tr2 ||
         (si && di && PregEq.eq ras rad) ||
         negb (thumb tt || ls_valid_regs tr1 tr2)
      then Stuck
      else exec_memcpy_aux (IR tr1 :: IR tr2 :: nil) ras rad ns nd 8 si di rs m
  | Pmemcpyf64 tr =>
      if (si || di) then Stuck
      else exec_memcpy_aux (FR tr :: nil) ras rad ns nd 8 si di rs m
  end.

(** execution of arithmetics *)
Definition arith_undef_flags ai :=
  match ai with
  | PArithRO Pmov _ _  | PArithRO Pmvn _ _
  | PArithPPP Pasr _ _ _ | PArithPPP Plsl _ _ _
  | PArithPPP Plsr _ _ _ | PArithRRO Padd _ _ _ 
  | PArithRRO Pand _ _ _ | PArithRRO Pbic _ _ _ 
  | PArithRRO Peor _ _ _ | PArithRRO Porr _ _ _ 
  | PArithRRO Prsb _ _ _ | PArithRRO Psub _ _ _ 
      => true
  | _ => false
  end.

Definition arith_uf_fn ai :=
  if arith_undef_flags ai then undef_flags
  else (fun x => x).

Definition arith_eval_p i :=
  match i with
  | Pgetcanary => (canary_val tt)
  | Pflis f => (Vsingle f)
  | Pmovw i => Vint i
  end.

Definition arith_eval_pp i v :=
  match i with
  | Pubfx lsb sz => Val.zero_ext (Int.unsigned sz) (Val.shru v (Vint (lsb)))
  | Psbfx lsb sz => Val.sign_ext (Int.unsigned sz) (Val.shru v (Vint (lsb)))
  | Pfcpyd => v
  | Pfabsd => Val.absf v
  | Pfnegd => Val.negf v
  | Pfabss => Val.absfs v
  | Pfnegs => Val.negfs v
  | Pfcvtsd => Val.singleoffloat v
  | Pfcvtds => Val.floatofsingle v
  | Pfsitod => Val.maketotal (Val.floatofint v)
  | Pfuitod => Val.maketotal (Val.floatofintu v)
  | Pfsitos => Val.maketotal (Val.singleofint v)
  | Pfuitos => Val.maketotal (Val.singleofintu v)
  | Psingle_of_bits => Val.single_of_bits v
  | Pbits_of_single => Val.bits_of_single v
  | Phibits_of_float => Val.hiword (Val.bits_of_float v)
  end.

Definition arith_eval_ro i v :=
  match i with
  | Pmov => v
  | Pmvn => Val.notint v
  end.

Definition arith_eval_app i v :=
  match i with
  | Pmovt i => Val.or (Val.and v (Vint (Int.repr 65535)))
      (Vint (Int.shl i (Int.repr 16)))
  | Pbfc lsb sz => ExtValues.clearf lsb sz v
  end.

Definition arith_eval_ppp i v1 v2 :=
  match i with
  | Pasr => Val.shr v1 v2
  | Plsl => Val.shl v1 v2
  | Plsr => Val.shru v1 v2
  | Pmul => Val.mul v1 v2
  | Pfaddd => Val.addf v1 v2
  | Pfdivd => Val.divf v1 v2
  | Pfmuld => Val.mulf v1 v2
  | Pfsubd => Val.subf v1 v2
  | Pfadds => Val.addfs v1 v2
  | Pfdivs => Val.divfs v1 v2
  | Pfmuls => Val.mulfs v1 v2
  | Pfsubs => Val.subfs v1 v2
  | Pbfi lsb sz => ExtValues.insf lsb sz v1 v2
  end.

Definition arith_eval_rro i v1 v2 :=
  match i with
  | Padd => Val.add v1 v2
  | Pand => Val.and v1 v2
  | Pbic => Val.and v1 (Val.notint v2)
  | Peor => Val.xor v1 v2
  | Porr => Val.or v1 v2
  | Prsb => Val.sub v2 v1
  | Psub => Val.sub v1 v2
  end.

Definition arith_eval_afff i vd v1 v2 :=
  match i with
  | Pfmlad => Val.addf vd (Val.mulf v1 v2)
  | Pfmlsd => Val.subf vd (Val.mulf v1 v2)
  | Pfmlas => Val.addfs vd (Val.mulfs v1 v2)
  | Pfmlss => Val.subfs vd (Val.mulfs v1 v2)
  end.

Definition arith_eval_rrrr i v1 v2 v3 :=
  match i with
  | Pmla => Val.add (Val.mul v1 v2) v3
  | Pmls => Val.sub v3 (Val.mul v1 v2)
  end.

Definition arith_eval_drrrr1 i v1 v2 :=
  match i with
  | Psmull => Val.mul v1 v2
  | Pumull => Val.mul v1 v2
  end.

Definition arith_eval_drrrr2 i v1 v2 :=
  match i with
  | Psmull => Val.mulhs v1 v2
  | Pumull => Val.mulhu v1 v2
  end.

Definition arith_prepare_comparison_f i (v: val) :=
  match i with
  | Pfcmpzd => (v, Vfloat Float.zero)
  | Pfcmpzs => (v, Vsingle Float32.zero)
  end.

Definition arith_prepare_comparison_ff i (v1 v2: val) :=
  match i with
  | Pfcmpd | Pfcmps => (v1, v2)
  end.

Definition arith_prepare_comparison_ro i (v vo: val) :=
  match i with
  | Pcmp => (v, vo)
  | Pcmn => (v, Val.neg vo)
  end.

Definition arith_comparison_f_compare i :=
  match i with
  | Pfcmpzd => compare_float
  | Pfcmpzs => compare_float32
  end.

Definition arith_comparison_ff_compare i :=
  match i with
  | Pfcmpd => compare_float
  | Pfcmps => compare_float32
  end.

Definition arith_comparison_ro_compare i :=
  match i with
  | Pcmp | Pcmn => compare_int
  end.

Definition exec_arith_instr (ai: ar_instruction) (rs: regset) (m: mem): regset :=
  match ai with
  | PArithP i d => rs#d <- (arith_eval_p i)
  | PArithPP i d s => rs#d <- (arith_eval_pp i rs#s)
  | PArithRO i d o => (arith_uf_fn ai) rs#d <- (arith_eval_ro i (eval_shift_op o rs))
  | PArithAPP i d s => rs#d <- (arith_eval_app i rs#s)
  | PArithPPP i d s1 s2 => (arith_uf_fn ai) rs#d <- (arith_eval_ppp i rs#s1 rs#s2)
  | PArithRRO i d s o => (arith_uf_fn ai) rs#d <- (arith_eval_rro i rs#s (eval_shift_op o rs))
  | PArithAFFF i d s1 s2 => rs#d <- (arith_eval_afff i rs#d rs#s1 rs#s2)
  | PArithRRRR i d s1 s2 s3 => rs#d <- (arith_eval_rrrr i rs#s1 rs#s2 rs#s3)
  | PArithDRRRR i d1 d2 s1 s2 => rs#d1 <- (arith_eval_drrrr1 i rs#s1 rs#s2)
                                   #d2 <- (arith_eval_drrrr2 i rs#s1 rs#s2)
  | PArithComparisonF i s =>
      let (v1, v2) := arith_prepare_comparison_f i rs#s in
      arith_comparison_f_compare i rs v1 v2
  | PArithComparisonFF i s1 s2 =>
      let (v1, v2) := arith_prepare_comparison_ff i rs#s1 rs#s2 in
      arith_comparison_ff_compare i rs v1 v2
  | PArithComparisonRO i s o =>
      let (v1, v2) := arith_prepare_comparison_ro i rs#s (eval_shift_op o rs) in
      arith_comparison_ro_compare i rs v1 v2 m
  | Pflid d f => rs#IR14 <- Vundef #d <- (Vfloat f)
  | Pftosizd d s => rs #FR6 <- Vundef #d <- (Val.maketotal (Val.intoffloat rs#s))
  | Pftouizd d s => rs #FR6 <- Vundef #d <- (Val.maketotal (Val.intuoffloat rs#s))
  | Pftosizs d s => rs #FR6 <- Vundef #d <- (Val.maketotal (Val.intofsingle rs#s))
  | Pftouizs d s => rs #FR6 <- Vundef #d <- (Val.maketotal (Val.intuofsingle rs#s))
  | Pmovite c d ifso ifnot =>
      rs #d <- match eval_testcond c rs with
               | Some true => eval_shift_op ifso rs
               | Some false => eval_shift_op ifnot rs
               | None => Vundef
               end
  | Pfmovite c d ifso ifnot =>
      rs #d <- match eval_testcond c rs with
        | Some true => rs#ifso
        | Some false => rs#ifnot
        | None => Vundef
        end
  end.

(* basic exec *)
Definition exec_basic (b: basic) (rs: regset) (m: mem): outcome :=
  match b with
  | PArith ai => Next (exec_arith_instr ai rs m) m
  | PLoad ldi => exec_load ldi rs m
  | PStore sti => exec_store sti rs m
  | PMemcpy cp ras rad ns nd si di => exec_memcpy cp ras rad ns nd si di rs m
  | Pallocframe sz pos =>
      let (m1, stk) := Mem.alloc m 0 sz in
      let sp := (Vptr stk Ptrofs.zero) in
      match Mem.storev Mint32 m1 (Val.offset_ptr sp pos) rs#IR13 with
      | None => Stuck
      | Some m2 => Next (rs #IR12 <- (rs#IR13) #IR13 <- sp) m2
      end
  | Pfreeframe sz pos =>
      match Mem.loadv Mint32 m (Val.offset_ptr rs#IR13 pos) with
      | None => Stuck
      | Some v =>
          match rs#IR13 with
          | Vptr stk ofs =>
              match Mem.free m stk 0 sz with
              | None => Stuck
              | Some m' => Next (rs#IR13 <- v) m'
              end
          | _ => Stuck
          end
      end
  | Ploadsymbol rd id pos =>
      Next (rs#rd <- (Genv.symbol_address ge id pos)) m
  | Psdiv rd r1 r2 =>
      match Val.divs rs#r1 rs#r2 with
      | Some v => if Archi.hardware_idiv tt then
                    Next (rs#rd <- v) m
                  else
                    let rs := undef_regs
                       (DR IR0 :: DR IR1 :: DR IR2 :: DR IR3 :: DR IR12
                        :: DR FR0 :: DR FR1 :: DR FR2 :: DR FR3
                        :: DR FR4 :: DR FR5 :: DR FR6 :: DR FR7 :: nil) rs in
                    Next (rs#rd <- v) m
      | None => Stuck
      end
  | Pudiv rd r1 r2 =>
      match Val.divu rs#r1 rs#r2 with
      | Some v => if Archi.hardware_idiv tt then
                    Next (rs#rd <- v) m
                  else
                    let rs := undef_regs
                       (DR IR0 :: DR IR1 :: DR IR2 :: DR IR3 :: DR IR12
                        :: DR FR0 :: DR FR1 :: DR FR2 :: DR FR3
                        :: DR FR4 :: DR FR5 :: DR FR6 :: DR FR7 :: nil) rs in
                    Next (rs#rd <- v) m
      | None => Stuck
      end
  | Pnop _ | Pcfi_rel_offset _ => Next rs m
  end.

(** Note: copypaste from aarch64/Asmblock.v *)

(**  execution of the body of a bblock *)
Fixpoint exec_body (body: list basic) (rs: regset) (m: mem): outcome :=
  match body with
  | nil => Next rs m
  | bi :: body' =>
      match exec_basic bi rs m with
      | Next rs' m' => exec_body body' rs' m'
      | Stuck => Stuck
      end
  end.

Definition incrPC size_b (rs: regset) :=
  rs#PC <- (Val.offset_ptr rs#PC size_b).

Definition estep (f: function) oc size_b (rs: regset) (m: mem) :=
  match oc with
  | Some (PCtlFlow cfi) => exec_cfi f cfi (incrPC size_b rs) m
  | Some (Pbuiltin ef args res) => Next (incrPC size_b rs) m
  | None => Next (incrPC size_b rs) m
  end.

(**  execution of the exit instruction of a bblock *)
Inductive exec_exit (f: function) size_b (rs: regset) (m: mem): (option control) -> trace -> regset -> mem -> Prop :=
  | none_step:
      exec_exit f size_b rs m None E0 (incrPC size_b rs) m
  | cfi_step (cfi: cf_instruction) rs' m':
      exec_cfi f cfi (incrPC size_b rs) m = Next rs' m' ->
      exec_exit f size_b rs m (Some (PCtlFlow cfi)) E0 rs' m'
  | builtin_step ef args res vargs t vres rs' m':
      eval_builtin_args ge (fun (r: dreg) => rs r) rs#SP m args vargs ->
      external_call ef ge vargs m t vres m' ->
      rs' = incrPC size_b
              (set_res (map_builtin_res DR res) vres
                (undef_regs (DR (IR IR14) :: map preg_of (destroyed_by_builtin ef)) rs)) ->
      exec_exit f size_b rs m (Some (Pbuiltin ef args res)) t rs' m'
      .

(**  execution of the exit instruction of a bblock *)
Definition bbstep f bb rs m :=
  match exec_body (body bb) rs m with
  | Next rs' m' => estep f (exit bb) (Ptrofs.repr (size bb)) rs' m'
  | Stuck => Stuck
  end.

Definition exec_bblock (f: function) (b: bblock) (rs: regset) (m: mem) (t:trace) (rs':regset) (m':mem): Prop
  := exists rs1 m1, exec_body (body b) rs m = Next rs1 m1 /\ exec_exit f (Ptrofs.repr (size b)) rs1 m1 (exit b) t rs' m'.

Fixpoint find_bblock (pos: Z) (lb: bblocks) {struct lb} : option bblock :=
  match lb with
  | nil => None
  | b :: il =>
    if zlt pos 0 then None  (* NOTE: It is impossible to branch inside a block *)
    else if zeq pos 0 then Some b
    else find_bblock (pos - (size b)) il
  end.

(** Execution of the instruction at [rs PC]. *)

Inductive step: state -> trace -> state -> Prop :=
  | exec_step_internal:
      forall b ofs f bi rs m t rs' m',
      rs PC = Vptr b ofs ->
      Genv.find_funct_ptr ge b = Some (Internal f) ->
      find_bblock (Ptrofs.unsigned ofs) (fn_blocks f) = Some bi ->
      exec_bblock f bi rs m t rs' m' ->
      step (State rs m) t (State rs' m')
  | exec_step_external:
      forall b ef args res rs m t rs' m',
      rs PC = Vptr b Ptrofs.zero ->
      Genv.find_funct_ptr ge b = Some (External ef) ->
      external_call ef ge args m t res m' ->
      extcall_arguments rs m (ef_sig ef) args ->
      rs' = (set_pair (loc_external_result (ef_sig ef) ) res (undef_caller_save_regs rs))#PC <- (rs RA) ->
      step (State rs m) t (State rs' m').

End RELSEM.


(** Execution of whole programs. *)

Inductive initial_state (p: program): state -> Prop :=
  | initial_state_intro: forall m0,
      let ge := Genv.globalenv p in
      let rs0 :=
        (Pregmap.init Vundef)
        # PC <- (Genv.symbol_address ge p.(prog_main) Ptrofs.zero)
        # IR14 <- Vzero
        # IR13 <- Vzero in
      Genv.init_mem p = Some m0 ->
      initial_state p (State rs0 m0).

Inductive final_state: state -> int -> Prop :=
  | final_state_intro: forall rs m r,
      rs#PC = Vzero ->
      rs#IR0 = Vint r ->
      final_state (State rs m) r.

Definition semantics (p: program) :=
  Semantics step (initial_state p) final_state (Genv.globalenv p).
