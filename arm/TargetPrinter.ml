(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

(* Printing ARM assembly code in asm syntax *)

open Printf
open Camlcoq
open Sections
open AST
open Asm
open PrintAsmaux
open Fileinfo

module IntSet = Set.Make (struct type t = int let compare = ( - ) end)

(* Module type for the options *)
module type PRINTER_OPTIONS =
sig
  val vfpv3: bool
end

(* Basic printing functions *)

let int_reg_name = function
  | IR0 -> "r0" | IR1 -> "r1" | IR2 -> "r2" | IR3 -> "r3"
  | IR4 -> "r4" | IR5 -> "r5" | IR6 -> "r6" | IR7 -> "r7"
  | IR8 -> "r8" | IR9 -> "r9" | IR10 -> "r10" | IR11 -> "r11"
  | IR12 -> "r12" | IR13 -> "sp" | IR14 -> "lr"

let float_reg_name = function
  | FR0 -> "d0"  | FR1 -> "d1"  | FR2 -> "d2"  | FR3 -> "d3"
  | FR4 -> "d4"  | FR5 -> "d5"  | FR6 -> "d6"  | FR7 -> "d7"
  | FR8 -> "d8"  | FR9 -> "d9"  | FR10 -> "d10"  | FR11 -> "d11"
  | FR12 -> "d12"  | FR13 -> "d13"  | FR14 -> "d14"  | FR15 -> "d15"

let single_float_reg_name = function
  | FR0 -> "s0"  | FR1 -> "s2"  | FR2 -> "s4"  | FR3 -> "s6"
  | FR4 -> "s8"  | FR5 -> "s10"  | FR6 -> "s12"  | FR7 -> "s14"
  | FR8 -> "s16"  | FR9 -> "s18"  | FR10 -> "s20"  | FR11 -> "s22"
  | FR12 -> "s24"  | FR13 -> "s26"  | FR14 -> "s28"  | FR15 -> "s30"

let single_param_reg_name = function
    | SR0 -> "s0" | SR1 -> "s1" | SR2 -> "s2" | SR3 -> "s3"
    | SR4 -> "s4" | SR5 -> "s5" | SR6 -> "s6" | SR7 -> "s7"
    | SR8 -> "s8" | SR9 -> "s9" | SR10 -> "s10" | SR11 -> "s11"
    | SR12 -> "s12" | SR13 -> "s13" | SR14 -> "s14" | SR15 -> "s15"
    | SR16 -> "s16" | SR17 -> "s17" | SR18 -> "s18" | SR19 -> "s19"
    | SR20 -> "s20" | SR21 -> "s21" | SR22 -> "s22" | SR23 -> "s23"
    | SR24 -> "s24" | SR25 -> "s25" | SR26 -> "s26" | SR27 -> "s27"
    | SR28 -> "s28" | SR29 -> "s29" | SR30 -> "s30" | SR31 -> "s31"

let preg_annot = function
  | DR (IR r) -> int_reg_name r
  | DR (FR r) -> float_reg_name r
  | _ -> assert false

let condition_name = function
  | TCeq -> "eq"
  | TCne -> "ne"
  | TChs -> "hs"
  | TClo -> "lo"
  | TCmi -> "mi"
  | TCpl -> "pl"
  | TChi -> "hi"
  | TCls -> "ls"
  | TCge -> "ge"
  | TClt -> "lt"
  | TCgt -> "gt"
  | TCle -> "le"

let neg_condition_name = function
  | TCeq -> "ne"
  | TCne -> "eq"
  | TChs -> "lo"
  | TClo -> "hs"
  | TCmi -> "pl"
  | TCpl -> "mi"
  | TChi -> "ls"
  | TCls -> "hi"
  | TCge -> "lt"
  | TClt -> "ge"
  | TCgt -> "le"
  | TCle -> "gt"


(* Module containing the printing functions *)

module Target (Opt: PRINTER_OPTIONS)  =
struct

  (* Basic printing functions *)

  let label = elf_label

  let print_label oc lbl = elf_label oc (transl_label lbl)

  let comment = "@"

  let symbol = elf_symbol

  let symbol_paren oc symb =
    let s = PrintAST.name_of_qualident symb in
    if String.length s > 0 && s.[0] = '$'
    then fprintf oc "(%s)" s
    else fprintf oc "%s" s

  let symbol_offset oc (symb, ofs) =
    let ofs = camlint64_of_ptrofs ofs in
    if ofs = 0L then
      symbol_paren oc symb
    else
      fprintf oc "(%a + %Ld)" symbol symb ofs

  let ireg oc r = output_string oc (int_reg_name r)
  let freg oc r = output_string oc (float_reg_name r)
  let freg_single oc r = output_string oc (single_float_reg_name r)
  let freg_param_single oc r = output_string oc (single_param_reg_name r)

  let preg_asm oc ty = function
    | DR (IR r) -> ireg oc r
    | DR (FR r) -> if ty = Tsingle then freg_single oc r else freg oc r
    | _    -> assert false

  (* In Thumb2 mode, some arithmetic instructions have shorter encodings
     if they carry the "S" flag (update condition flags):
         add   (but not sp + imm)
         and
         asr
         bic
         eor
         lsl
         lsr
         mvn
         orr
         rsb
         sub    (but not sp - imm)
     On the other hand, "mov rd, rs" and "mov rd, #imm" have shorter
     encodings if they do not have the "S" flag.  Moreover, the "S"
     flag is not supported if rd or rs is sp.

     The proof of Asmgen shows that CompCert-generated code behaves the
     same whether flags are updated or not by those instructions.  The
     following printing function adds a "S" suffix if we are in Thumb2
     mode. *)

  let thumbS oc =
    if !Clflags.option_mthumb then output_char oc 's'

  (* Names of sections *)

  let name_of_section = function
    | Section_text -> ".text"
    | Section_text_function name ->
      Printf.sprintf ".section .text.%s" (* ,\"ax\",@progbits" *)
        (PrintAST.name_of_qualident name)
    | Section_data(i, true) ->
      failwith "_Thread_local unsupported on this platform"
    | Section_data(i, false) | Section_small_data(i) ->
        variable_section ~sec:".data" ~bss:".bss" i
    | Section_const i | Section_small_const i ->
        variable_section
          ~sec:".section      .rodata"
          ~reloc:".section    .data.rel.ro,\"aw\",%progbits"
          i
    | Section_string _ -> ".section	.rodata"
    | Section_literal _ -> ".text"
    | Section_jumptable -> ".text"
    | Section_user(s, wr, ex) ->
      sprintf ".section	\"%s\",\"a%s%s\",%%progbits"
        s (if wr then "w" else "") (if ex then "x" else "")
    | Section_debug_info _ -> ".section	.debug_info,\"\",%progbits"
    | Section_debug_loc -> ".section	.debug_loc,\"\",%progbits"
    | Section_debug_abbrev -> ".section	.debug_abbrev,\"\",%progbits"
    | Section_debug_line _ -> ".section	.debug_line,\"\",%progbits"
    | Section_debug_ranges -> ".section	.debug_ranges,\"\",%progbits"
    | Section_debug_str -> ".section	.debug_str,\"MS\",%progbits,1"
    | Section_ais_annotation ->  sprintf ".section	\"__compcert_ais_annotations\",\"\",%%note"

  let section oc sec =
    fprintf oc "	%s\n" (name_of_section sec)

  (* Emit .file / .loc debugging directives *)

  let print_file_line oc file line =
    print_file_line oc comment file line


  (* Printing of instructions *)

  let print_literal64 oc n lbl =
    let bfhi = Int64.shift_right_logical n 32
    and bflo = Int64.logand n 0xFFFF_FFFFL in
    if Archi.big_endian
    then fprintf oc ".L%d:	.word	0x%Lx, 0x%Lx\n" lbl bfhi bflo
    else fprintf oc ".L%d:	.word	0x%Lx, 0x%Lx\n" lbl bflo bfhi

  let print_constants oc = function
    | Float32 (lbl,c) ->
      let c = camlint_of_coqint (Floats.Float32.to_bits c) in
      fprintf oc "%a:	.word	0x%lx\n"  print_label lbl c
    | Float64 (lbl,bf) ->
      let bf = camlint64_of_coqint (Floats.Float.to_bits  bf)
      and lbl = transl_label lbl in
      print_literal64 oc bf lbl
    | Symbol (lbl,id,ofs) ->
      fprintf oc "%a:	.word	%a\n" print_label lbl symbol_offset (id, ofs)

  let shift_op oc = function
    | SOimm n -> fprintf oc "#%a" coqint n
    | SOreg r -> ireg oc r
    | SOlsl(r, n) -> fprintf oc "%a, lsl #%a" ireg r coqint n
    | SOlsr(r, n) -> fprintf oc "%a, lsr #%a" ireg r coqint n
    | SOasr(r, n) -> fprintf oc "%a, asr #%a" ireg r coqint n
    | SOror(r, n) -> fprintf oc "%a, ror #%a" ireg r coqint n


    let next_profiling_label =
      let profiling_label_counter = ref 0 in
      fun () ->
      let r = sprintf ".Lprofiling_label%d" !profiling_label_counter in
      incr profiling_label_counter; r;;
                   
    let print_profiling_logger oc id kind =
      assert (kind >= 0);
      assert (kind <= 1);
      let ofs = profiling_offset id kind and olbl = next_profiling_label () in
      fprintf oc "%s begin profiling %a %d: non-atomic increment\n" comment
        Profilingaux.pp_id id kind;
      fprintf oc "	ldr	r2, %s\n" olbl;
      fprintf oc "	ldr	r3, [r2, #%d]\n"
        (if Configuration.is_big_endian then 8 else 0);
      fprintf oc "	ldr	r12, [r2, #%d]\n"
        (if Configuration.is_big_endian then 0 else 8);
      fprintf oc "	adds	r3, r3, #1\n";
      fprintf oc "	adc	r12, r12, #0\n";
      fprintf oc "	str	r3, [r2, #%d]\n"
        (if Configuration.is_big_endian then 8 else 0);
      fprintf oc "	str	r12, [r2, #%d]\n"
        (if Configuration.is_big_endian then 0 else 8);
      let jlbl = next_profiling_label () in
      fprintf oc "	b	%s\n" jlbl;
      fprintf oc "%s:\n" olbl;
      fprintf oc "	.word	%s + %d\n" profiling_counter_table_name ofs;
      fprintf oc "%s:\n" jlbl;
      fprintf oc "%s end profiling %a %d\n" comment
        Profilingaux.pp_id id kind;;
    
    let print_instruction oc previous insn =
      begin
      match insn with
    (* Core instructions *)
    | Padc (r1,r2,so) ->
      fprintf oc "	adc	%a, %a, %a\n" ireg r1 ireg r2 shift_op so
    | Padd(r1, r2, so) ->
      fprintf oc "	add%s	%a, %a, %a\n"
        (if !Clflags.option_mthumb && r2 <> IR13 then "s" else "")
        ireg r1 ireg r2 shift_op so
    | Padds (r1,r2,so) ->
      fprintf oc "	adds	%a, %a, %a\n" ireg r1 ireg r2 shift_op so
    | Pand(r1, r2, so) ->
      fprintf oc "	and%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 shift_op so
    | Pasr(r1, r2, r3) ->
      fprintf oc "	asr%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 ireg r3
    | Pb lbl ->
       fprintf oc "	b	%a\n" print_label lbl
    | Pcbz(r, lbl) ->
       assert(!Clflags.option_mthumb);
       fprintf oc "	cbz	%a, %a\n" ireg r print_label lbl
    | Pcbnz(r, lbl) ->
       assert(!Clflags.option_mthumb);
       fprintf oc "	cbnz	%a, %a\n" ireg r print_label lbl
    | Pbc(bit, lbl) ->
      fprintf oc "	b%s	%a\n" (condition_name bit) print_label lbl
    | Pbne lbl ->
      fprintf oc "	bne	%a\n" print_label lbl
    | Pbsymb(id, sg) ->
      fprintf oc "	b	%a\n" symbol_paren id
    | Pbreg(r, sg) ->
      fprintf oc "	bx	%a\n" ireg r
    | Pblsymb(id, sg) ->
      fprintf oc "	bl	%a\n" symbol_paren id
    | Pblreg(r, sg) ->
      fprintf oc "	blx	%a\n" ireg r
    | Pbic(r1, r2, so) ->
      fprintf oc "	bic%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 shift_op so
    | Pclz (r1,r2) ->
      fprintf oc "	clz	%a, %a\n" ireg r1 ireg r2
    | Pcmp(r1, so) ->
      fprintf oc "	cmp	%a, %a\n" ireg r1 shift_op so
    | Pcmn(r1, so) ->
      fprintf oc "	cmn	%a, %a\n" ireg r1 shift_op so
    | Pdmb ->
      fprintf oc "	dmb\n"
    | Pdsb ->
      fprintf oc "	dsb\n"
    |  Peor(r1, r2, so) ->
      fprintf oc "	eor%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 shift_op so
    | Pisb ->
      fprintf oc "	isb\n"
    | Pldr(r1, r2, sa) | Pldr_a(r1, r2, sa) ->
      fprintf oc "	ldr	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pldrd(r1, r2, r3, _, _, n) ->
       let n' = Z.to_int32 n in
       if !Clflags.option_mthumb then
         begin
           assert(n' >= -1020l);
           assert(n' <= 1020l);
           assert((Int32.logand n' 3l) = 0l);
           fprintf oc "	ldrd	%a, %a, [%a, #%a]\n" ireg r1 ireg r2 ireg r3 coqint n
         end
       else
         begin
           assert (ls_double_next_reg (DR (IR r1)) = Some r2);
           assert(n' >= -255l);
           assert(n' <= 255l);
           fprintf oc "	ldrd	%a, [%a, #%a]\n" ireg r1 ireg r3 coqint n
         end
    | Pldrb(r1, r2, sa) ->
      fprintf oc "	ldrb	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pldrh(r1, r2, sa) ->
      fprintf oc "	ldrh	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pldrsb(r1, r2, sa) ->
      fprintf oc "	ldrsb	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pldrsh(r1, r2, sa) ->
      fprintf oc "	ldrsh	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pldr_pi(r1, r2, sa) | Pldr_api(r1, r2, sa) ->
      fprintf oc "	ldr	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrb_pi(r1, r2, sa) ->
      fprintf oc "	ldrb	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrh_pi(r1, r2, sa) ->
      fprintf oc "	ldrh	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrsb_pi(r1, r2, sa) ->
      fprintf oc "	ldrsb	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrsh_pi(r1, r2, sa) ->
      fprintf oc "	ldrsh	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrd_pi(r1, r2, r3, _, _, n) ->
       let n' = Z.to_int32 n in
       if !Clflags.option_mthumb then
         begin
           assert(n' >= -1020l);
           assert(n' <= 1020l);
           assert((Int32.logand n' 3l) = 0l);
           fprintf oc "	ldrd	%a, %a, [%a], #%a\n" ireg r1 ireg r2 ireg r3 coqint n
         end
       else
         begin
           assert (ls_double_next_reg (DR (IR r1)) = Some r2);
           assert(n' >= -255l);
           assert(n' <= 255l);
           fprintf oc "	ldrd	%a, [%a], #%a\n" ireg r1 ireg r3 coqint n
         end
    | Pldr_p(r1, r2, sa)  ->
      fprintf oc "	ldr	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrb_p(r1, r2, sa) ->
      fprintf oc "	ldrb	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pldrh_p(r1, r2, sa) ->
      fprintf oc "	ldrh	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Plsl(r1, r2, r3) ->
      fprintf oc "	lsl%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 ireg r3
    | Plsr(r1, r2, r3) ->
      fprintf oc "	lsr%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 ireg r3
    | Pmla(r1, r2, r3, r4) ->
      fprintf oc "	mla	%a, %a, %a, %a\n" ireg r1 ireg r2 ireg r3 ireg r4
    | Pmls(r1, r2, r3, r4) ->
      if Archi.thumb2_support
      then fprintf oc "	mls	%a, %a, %a, %a\n" ireg r1 ireg r2 ireg r3 ireg r4
      else failwith "mls not supported on this processor?!"
    | Pmov(r1, SOreg reg) ->
      (* No S flag even in Thumb2 mode *)
      fprintf oc "	mov	%a, %a\n" ireg r1 ireg reg
    | Pmov(r1, so) ->
      fprintf oc "	mov%t	%a, %a\n" thumbS ireg r1 shift_op so
    | Pmovw(r1, n) ->
      fprintf oc "	movw	%a, #%a\n" ireg r1 coqint n
    | Pmovt(r1, n) ->
      fprintf oc "	movt	%a, #%a\n" ireg r1 coqint n
    | Pmul(r1, r2, r3) ->
      fprintf oc "	mul	%a, %a, %a\n" ireg r1 ireg r2 ireg r3
    | Pmvn(r1, so) ->
      fprintf oc "	mvn%t	%a, %a\n" thumbS ireg r1 shift_op so
    | Porr(r1, r2, so) ->
      fprintf oc "	orr%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 shift_op so
    | Prev (r1,r2) ->
      fprintf oc "	rev	%a, %a\n" ireg r1 ireg r2
    | Prev16 (r1,r2) ->
      fprintf oc "	rev16	%a, %a\n" ireg r1 ireg r2
    | Prsb(r1, r2, so) ->
      fprintf oc "	rsb%t	%a, %a, %a\n"
        thumbS ireg r1 ireg r2 shift_op so
    | Prsbs(r1, r2, so) ->
      fprintf oc "	rsbs	%a, %a, %a\n"
        ireg r1 ireg r2 shift_op so
    | Prsc (r1,r2,so) ->
      fprintf oc "	rsc	%a, %a, %a\n" ireg r1 ireg r2 shift_op so
    | Pfsqrt (f1,f2) ->
      fprintf oc "	vsqrt.f64 %a, %a\n" freg f1 freg f2
    | Psbc (r1,r2,sa) ->
      fprintf oc "	sbc	%a, %a, %a\n" ireg r1 ireg r2 shift_op sa
    | Pnop real -> if real then output_string oc "	nop\n"
    | Pstr(r1, r2, sa) | Pstr_a(r1, r2, sa) ->
      fprintf oc "	str	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pstrd(r1, r2, r3, _, _, n) ->
       let n' = Z.to_int32 n in
       if !Clflags.option_mthumb then
         begin
           assert(n' >= -1020l);
           assert(n' <= 1020l);
           assert(Int32.rem n' 4l = 0l);
           fprintf oc "	strd	%a, %a, [%a, #%a]\n" ireg r1 ireg r2 ireg r3 coqint n
         end
       else
         begin
           assert (ls_double_next_reg (DR (IR r1)) = Some r2);
           assert(n' >= 0l);
           assert(n' <= 255l);
           fprintf oc "	strd	%a, [%a, #%a]\n" ireg r1 ireg r3 coqint n
         end
    | Pstrb(r1, r2, sa) ->
      fprintf oc "	strb	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pstrh(r1, r2, sa) ->
      fprintf oc "	strh	%a, [%a, %a]\n" ireg r1 ireg r2 shift_op sa
    | Pstr_pi(r1, r2, sa) | Pstr_api(r1, r2, sa) ->
      fprintf oc "	str	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pstrb_pi(r1, r2, sa) ->
      fprintf oc "	strb	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pstrh_pi(r1, r2, sa) ->
      fprintf oc "	strh	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pstrd_pi(r1, r2, r3, _, _, n) ->
       let n' = Z.to_int32 n in
       if !Clflags.option_mthumb then
         begin
           assert(n' >= -1020l);
           assert(n' <= 1020l);
           assert((Int32.logand n' 3l) = 0l);
           fprintf oc "	strd	%a, %a, [%a], #%a\n" ireg r1 ireg r2 ireg r3 coqint n
         end
       else
         begin
           assert (ls_double_next_reg (DR (IR r1)) = Some r2);
           assert(n' >= -255l);
           assert(n' <= 255l);
           fprintf oc "	strd	%a, [%a], #%a\n" ireg r1 ireg r3 coqint n
         end
    | Pstr_p(r1, r2, sa) ->
      fprintf oc "	str	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pstrb_p(r1, r2, sa) ->
      fprintf oc "	strb	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Pstrh_p(r1, r2, sa) ->
      fprintf oc "	strh	%a, [%a], %a\n" ireg r1 ireg r2 shift_op sa
    | Psdiv (r, r1, r2) ->
      if Archi.hardware_idiv () then
        fprintf oc "	sdiv	%a, %a, %a\n" ireg r ireg r1 ireg r2
      else
        fprintf oc "	bl	__aeabi_idiv\n"
    | Pubfx(r1, r2, lsb, sz) ->
       if Archi.thumb2_support
       then fprintf oc "	ubfx	%a, %a, #%a, #%a\n" ireg r1 ireg r2 coqint lsb coqint sz
       else failwith "ubfx on machine not supporting ubfx"
    | Psbfx(r1, r2, lsb, sz) ->
       if Archi.thumb2_support
       then fprintf oc "	sbfx	%a, %a, #%a, #%a\n" ireg r1 ireg r2 coqint lsb coqint sz
       else failwith "sbfx on machine not supporting sbfx"
    | Pbfc(r1, lsb, sz) ->
       if Archi.thumb2_support
       then fprintf oc "	bfc	%a, #%a, #%a\n" ireg r1 coqint lsb coqint sz
       else failwith "bfc on machine not supporting bfc"
    | Pbfi(r1, r2, lsb, sz) ->
       if Archi.thumb2_support
       then fprintf oc "	bfi	%a, %a, #%a, #%a\n" ireg r1 ireg r2 coqint lsb coqint sz
       else failwith "bfi on machine not supporting bfi"
       
    | Psmull(r1, r2, r3, r4) ->
      fprintf oc "	smull	%a, %a, %a, %a\n" ireg r1 ireg r2 ireg r3 ireg r4
    | Psub(r1, r2, so) ->
      fprintf oc "	sub%s	%a, %a, %a\n"
        (if !Clflags.option_mthumb && r2 <> IR13 then "s" else "")
        ireg r1 ireg r2 shift_op so
    | Psubs(r1, r2, so) ->
      fprintf oc "	subs	%a, %a, %a\n"
        ireg r1 ireg r2 shift_op so
    | Pudiv (r, r1, r2) ->
      if Archi.hardware_idiv () then
        fprintf oc "	udiv	%a, %a, %a\n" ireg r ireg r1 ireg r2
      else
         fprintf oc "	bl	__aeabi_uidiv\n"
    | Pumull(r1, r2, r3, r4) ->
      fprintf oc "	umull	%a, %a, %a, %a\n" ireg r1 ireg r2 ireg r3 ireg r4
    (* Floating-point VFD instructions *)
    | Pfcpyd(r1, r2) ->
      fprintf oc "	vmov.f64	%a, %a\n" freg r1 freg r2
    | Pfabsd(r1, r2) ->
      fprintf oc "	vabs.f64	%a, %a\n" freg r1 freg r2
    | Pfnegd(r1, r2) ->
      fprintf oc "	vneg.f64	%a, %a\n" freg r1 freg r2
    | Pfaddd(r1, r2, r3) ->
      fprintf oc "	vadd.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pfdivd(r1, r2, r3) ->
      fprintf oc "	vdiv.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pfmuld(r1, r2, r3) ->
      fprintf oc "	vmul.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pfmlad(r1, r2, r3) ->
      fprintf oc "	vmla.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pfmlsd(r1, r2, r3) ->
      fprintf oc "	vmls.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pfsubd(r1, r2, r3) ->
      fprintf oc "	vsub.f64	%a, %a, %a\n" freg r1 freg r2 freg r3
    | Pflid(r1, f) -> assert false (* Should be eliminated in expand constants *)
    | Pfcmpd(r1, r2) ->
      fprintf oc "	vcmp.f64	%a, %a\n" freg r1 freg r2;
      fprintf oc "	vmrs	APSR_nzcv, FPSCR\n"
    | Pfcmpzd(r1) ->
      fprintf oc "	vcmp.f64	%a, #0\n" freg r1;
      fprintf oc "	vmrs	APSR_nzcv, FPSCR\n"
    | Pfsitod(r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2;
      fprintf oc "	vcvt.f64.s32	%a, %a\n" freg r1 freg_single r1
    | Pfuitod(r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2;
      fprintf oc "	vcvt.f64.u32	%a, %a\n" freg r1 freg_single r1
    | Pftosizd(r1, r2) ->
      fprintf oc "	vcvt.s32.f64	%a, %a\n" freg_single FR6 freg r2;
      fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single FR6
    | Pftouizd(r1, r2) ->
      fprintf oc "	vcvt.u32.f64	%a, %a\n" freg_single FR6 freg r2;
      fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single FR6
    | Pfabss(r1, r2) ->
      fprintf oc "	vabs.f32	%a, %a\n" freg_single r1 freg_single r2
    | Pfnegs(r1, r2) ->
      fprintf oc "	vneg.f32	%a, %a\n" freg_single r1 freg_single r2
    | Pfadds(r1, r2, r3) ->
      fprintf oc "	vadd.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Pfdivs(r1, r2, r3) ->
      fprintf oc "	vdiv.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Pfmuls(r1, r2, r3) ->
      fprintf oc "	vmul.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Pfmlas(r1, r2, r3) ->
      fprintf oc "	vmla.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Pfmlss(r1, r2, r3) ->
      fprintf oc "	vmls.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Ppush rl ->
      let first = ref true in
      let sep () = if !first then first := false else output_string oc ", " in
      fprintf oc "	push	{%a}\n"  (fun oc rl -> List.iter (fun ir -> sep (); ireg oc ir) rl) rl
    | Pfsubs(r1, r2, r3) ->
      fprintf oc "	vsub.f32	%a, %a, %a\n" freg_single r1 freg_single r2 freg_single r3
    | Pflis(r1, f) -> assert false (* Should be eliminated in expand constants *)
    | Pfcmps(r1, r2) ->
      fprintf oc "	vcmp.f32	%a, %a\n" freg_single r1 freg_single r2;
      fprintf oc "	vmrs	APSR_nzcv, FPSCR\n"
    | Pfcmpzs(r1) ->
      fprintf oc "	vcmp.f32	%a, #0\n" freg_single r1;
      fprintf oc "	vmrs	APSR_nzcv, FPSCR\n"
    | Pfsitos(r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2;
      fprintf oc "	vcvt.f32.s32	%a, %a\n" freg_single r1 freg_single r1
    | Pfuitos(r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2;
      fprintf oc "	vcvt.f32.u32	%a, %a\n" freg_single r1 freg_single r1
    | Pftosizs(r1, r2) ->
      fprintf oc "	vcvt.s32.f32	%a, %a\n" freg_single FR6 freg_single r2;
      fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single FR6
    | Pftouizs(r1, r2) ->
      fprintf oc "	vcvt.u32.f32	%a, %a\n" freg_single FR6 freg_single r2;
      fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single FR6
    | Pfcvtsd(r1, r2) ->
      fprintf oc "	vcvt.f32.f64	%a, %a\n" freg_single r1 freg r2
    | Pfcvtds(r1, r2) ->
      fprintf oc "	vcvt.f64.f32	%a, %a\n" freg r1 freg_single r2
    | Pfldd(r1, r2, n) | Pfldd_a(r1, r2, n) ->
       let n' = Z.to_int32 n in
       begin
         assert(n' >= -1020l);
         assert(n' <= 1020l);
         assert((Int32.logand n' 3l) = 0l);
         fprintf oc "	vldr	%a, [%a, #%a]\n" freg r1 ireg r2 coqint n
       end
    | Pflds(r1, r2, n) ->
       let n' = Z.to_int32 n in
       begin
         assert(n' >= -1020l);
         assert(n' <= 1020l);
         assert((Int32.logand n' 3l) = 0l);
         fprintf oc "	vldr	%a, [%a, #%a]\n" freg_single r1 ireg r2 coqint n
       end
    | Pfstd(r1, r2, n) | Pfstd_a(r1, r2, n) ->
       let n' = Z.to_int32 n in
       begin
         assert(n' >= -1020l);
         assert(n' <= 1020l);
         assert((Int32.logand n' 3l) = 0l);
         fprintf oc "	vstr	%a, [%a, #%a]\n" freg r1 ireg r2 coqint n
       end
    | Pfsts(r1, r2, n) ->
       let n' = Z.to_int32 n in
       begin
         assert(n' >= -1020l);
         assert(n' <= 1020l);
         assert((Int32.logand n' 3l) = 0l);
         fprintf oc "	vstr	%a, [%a, #%a]\n" freg_single r1 ireg r2 coqint n
       end
    | Pbits_of_single(r1, r2) ->
       fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single r2
    | Psingle_of_bits(r1, r2) ->
       fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2
    | Phibits_of_float(r1, r2) ->
       fprintf oc "	vmov	%a, %a[1]\n" ireg r1 freg r2
    (* Pseudo-instructions *)
    | Pallocframe(sz, ofs) ->
      assert false
    | Pfreeframe(sz, ofs) ->
      assert false
    | Plabel lbl ->
      fprintf oc "%a:\n" print_label lbl
    | Ploadsymbol(r1, id, ofs) -> assert false (* Should be eliminated in expand constants *)
    | Pmovite(cond, r1, ifso, ifnot) ->
       if shift_op_eq (SOreg r1) ifso
       then
         begin
          fprintf oc "	it	%s\n" (neg_condition_name cond);
          fprintf oc "	mov%s	%a, %a\n"
            (neg_condition_name cond) ireg r1 shift_op ifnot
         end
       else
         begin
          fprintf oc "	ite	%s\n" (condition_name cond);
          fprintf oc "	mov%s	%a, %a\n"
            (condition_name cond) ireg r1 shift_op ifso;
          fprintf oc "	mov%s	%a, %a\n"
            (neg_condition_name cond) ireg r1 shift_op ifnot
         end
    | Pfmovite(cond, r1, ifso, ifnot) ->
       if freg_eq r1 ifso
       then
         begin
           fprintf oc "	it	%s\n" (neg_condition_name cond);
           fprintf oc "	vmov%s.f64	%a, %a\n"
             (neg_condition_name cond) freg r1 freg ifnot
         end
       else
         begin
           fprintf oc "	ite	%s\n" (condition_name cond);
           fprintf oc "	vmov%s.f64	%a, %a\n"
             (condition_name cond) freg r1 freg ifso;
           fprintf oc "	vmov%s.f64	%a, %a\n"
             (neg_condition_name cond) freg r1 freg ifnot
         end
    | Pbtbl(r, tbl) ->
       if !Clflags.option_mthumb then
         if !Clflags.option_fast_jumptables &&
              (List.for_all (fun lbl ->
                not (IntSet.mem (P.to_int lbl) previous)) tbl)
         then
           if false
           then
             (* This is unusable without some means to get an overapproximation of instruction PC ranges to check if the differences fit within bytes. Keeping the code here in case we add such an overapproximation. *)
             begin
               fprintf oc "	tbb	[pc, %a]\n0:\n" ireg r;
               List.iter
                 (fun l -> fprintf oc "	.byte	(((%a - 0b)/2) & (%a >= 0b)) | (1000000 & (%a < 0b))\n" print_label l print_label l print_label l)
                 tbl;
               output_string oc "	.p2align	1\n"
             end
           else
             begin
               fprintf oc "	tbh	[pc, %a]\n0:\n" ireg r;
               fprintf oc "%s In case of assembler errors about value 1000000 not within acceptable range in the following lines, recompile with -fno-fast-jumptables\n" comment;
               (* The convoluted expression below ensures that the values to be stored in the table all fit in [0, 65535]: negative offsets yield a 1000000 value that does not fit, and the assembler refuses values above 65535. *)
               List.iter
                 (fun l -> fprintf oc "	.2byte	(((%a - 0b)/2) & (%a >= 0b)) | (1000000 & (%a < 0b))\n" print_label l print_label l print_label l)
                 tbl
             end
         else
           begin
             fprintf oc "	lsl	r14, %a, #2\n" ireg r;
             fprintf oc "	add	pc, r14\n";   (* 16-bit encoding *)
             fprintf oc "	nop\n";            (* 16-bit encoding *)
             List.iter
               (fun l -> fprintf oc "	b.w	%a\n" print_label l)
               tbl
           end
       else
         begin
           fprintf oc "	add	pc, pc, %a, lsl #2\n" ireg r;
           fprintf oc "	nop\n";
           List.iter
             (fun l -> fprintf oc "	b	%a\n" print_label l)
             tbl
         end
    | Pbuiltin(ef, args, res) ->
      begin match ef with
        | EF_annot(kind,txt, targs) ->
            begin match (P.to_int kind) with
              | 1 -> let annot = annot_text preg_annot "sp" (camlstring_of_coqstring txt) args in
                fprintf oc "%s annotation: %S\n" comment annot
              | 2 -> let lbl = new_label () in
                fprintf oc "%a:\n" label lbl;
                AisAnnot.add_ais_annot lbl preg_annot "r13" (camlstring_of_coqstring txt) args
              | _ -> assert false
            end
        | EF_debug(kind, txt, targs) ->
          print_debug_info comment print_file_line preg_annot "sp" oc
            (P.to_int kind) (extern_atom txt) args
        | EF_inline_asm(txt, sg, clob) ->
          fprintf oc "%s begin inline assembly\n\t" comment;
          print_inline_asm preg_asm oc (camlstring_of_coqstring txt) sg args res;
          fprintf oc "%s end inline assembly\n" comment
        | EF_profiling(id, coq_kind) -> print_profiling_logger oc id  (Z.to_int coq_kind)
        | _ ->
          assert false
      end
    | Pcfi_adjust sz -> cfi_adjust oc (camlint_of_coqint sz)
    | Pcfi_rel_offset ofs -> cfi_rel_offset oc "lr" (camlint_of_coqint ofs)
    (* Fixup instructions for calling conventions *)
    | Pfcpy_fs(r1, r2) ->
      fprintf oc "	vmov.f32	%a, %a\n" freg_single r1 freg_param_single r2
    | Pfcpy_sf(r1, r2) ->
      fprintf oc "	vmov.f32	%a, %a\n" freg_param_single r1 freg_single r2
    | Pfcpy_fii (r1, r2, r3) ->
      fprintf oc "	vmov	%a, %a, %a\n" freg r1 ireg r2 ireg r3
    | Pfcpy_fi (r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" freg_single r1 ireg r2
    | Pfcpy_iif (r1, r2, r3) ->
      fprintf oc "	vmov	%a, %a, %a\n" ireg r1 ireg r2 freg r3
    |  Pfcpy_if (r1, r2) ->
      fprintf oc "	vmov	%a, %a\n" ireg r1 freg_single r2
    | Pconstants consts ->
      fprintf oc "	.balign	4\n";
      List.iter (print_constants oc) consts
    | Ploadsymbol_imm (r1,id,ofs) ->
        fprintf oc "	movw	%a, #:lower16:%a\n"
        ireg r1 symbol_offset (id, ofs);
        fprintf oc "	movt	%a, #:upper16:%a\n"
          ireg r1 symbol_offset (id, ofs)
    | Pflid_lbl (r1,lbl,f) ->
      let f = camlint64_of_coqint(Floats.Float.to_bits f) in
      fprintf oc "	vldr	%a, %a %s %.12g\n"
        freg r1 print_label lbl comment (Int64.float_of_bits f)
    | Pflis_lbl (r1,lbl,f) ->
      let f = camlint_of_coqint(Floats.Float32.to_bits f) in
      fprintf oc "	vldr	%a, %a %s %.12g\n"
        freg_single r1 print_label lbl comment (Int32.float_of_bits f)
    | Pflid_imm (r1,f) ->
      let f = camlint64_of_coqint(Floats.Float.to_bits f) in
      fprintf oc "	vmov.f64	%a, #%.15F\n"
        freg r1 (Int64.float_of_bits f)
    | Pflis_imm (r1,f) ->
      let f = camlint_of_coqint(Floats.Float32.to_bits f) in
       fprintf oc "	vmov.f32 %a, #%.15F\n"
         freg_single r1 (Int32.float_of_bits f)
    | Ploadsymbol_lbl (r1,lbl,id,ofs) ->
      fprintf oc "	ldr	%a, %a %s %a\n"
        ireg r1 print_label lbl comment symbol_offset (id, ofs)
    | Pgetcanary rd ->
       if Archi.thumb2_support
       then
         begin
           fprintf oc "	movw	%a, #:lower16: __stack_chk_guard\n" ireg rd;
           fprintf oc "	movt	%a, #:upper16:  __stack_chk_guard\n" ireg rd;
           fprintf oc "	ldr	%a, [%a]\n" ireg rd ireg rd
         end
       else
         begin
           fprintf oc "	ldr	%a, 1f\n" ireg rd;
           fprintf oc "	b	0f\n";
           fprintf oc "1:	.word	__stack_chk_guard\n";
           fprintf oc "0:	ldr	%a, [%a]\n" ireg rd ireg rd
         end
    | Pstack_chk_fail -> fprintf oc "	bl	__stack_chk_fail\n"
    (* Mem. copies should be eliminated in expand constants *)
    | Pmemcpy8 _ -> assert false
    | Pmemcpy16 _ -> assert false
    | Pmemcpy32 _ -> assert false
    | Pmemcpy64 _ -> assert false
    | Pmemcpyf64 _ -> assert false
      end;
      match insn with
      | Plabel lbl ->
         IntSet.add (P.to_int lbl) previous 
      | _ -> previous;;

  let print_align oc alignment =
    fprintf oc "	.balign %d\n" alignment

  let print_jumptable _ _ = ()

  let print_optional_fun_info oc =
    if !Clflags.option_mthumb then
      fprintf oc "	.thumb_func\n"


  let text_print_fun_info oc name =
    fprintf oc "	.type	%s, %%function\n" name;
    fprintf oc "	.size	%s, . - %s\n" name name

  let print_fun_info oc name =
    fprintf oc "	.type	%a, %%function\n" symbol name;
    fprintf oc "	.size	%a, . - %a\n" symbol name symbol name

  let print_var_info oc name =
    fprintf oc "	.type	%a, %%object\n" symbol name;
    fprintf oc "	.size	%a, . - %a\n" symbol name symbol name

  let print_comm_symb oc sz name align =
    if C2C.atom_is_static name then
      fprintf oc "	.local	%a\n" symbol name;
    fprintf oc "	.comm	%a, %s, %d\n"
      symbol name
      (Z.to_string sz)
      align

  let print_instructions oc fn =
    current_function_sig := fn.fn_sig;
    ignore (List.fold_left (print_instruction oc) IntSet.empty fn.fn_code)

  (* Data *)

  let print_prologue oc =
    fprintf oc "	.syntax	unified\n";
    fprintf oc "	.arch	%s\n"
      (match Configuration.model with
       | "armv6"   -> "armv6"
       | "armv6t2" -> "armv6t2"
       | "armv7a"  -> "armv7-a"
       | "armv7r"  -> "armv7-r"
       | "armv7m"  -> "armv7-m"
       | _ -> "armv7");
    (if !Clflags.option_mcpu <> ""
     then fprintf oc "	.cpu %s\n" !Clflags.option_mcpu);
    fprintf oc "	.fpu	%s\n"
      (if Opt.vfpv3 then "vfpv3-d16" else "vfpv2");
    fprintf oc "	.eabi_attribute Tag_ABI_VFP_args, %d\n"
      (match Configuration.abi with
       | "hardfloat" -> 1
       | _ -> 0);
    fprintf oc "	.%s\n"
      (if !Clflags.option_mthumb then "thumb" else "arm");
    if !Clflags.option_g then begin
      section oc Section_text;
      cfi_section oc
      end

  let arm_profiling_stub oc nr_items
          profiling_id_table_name
          profiling_counter_table_name =
        fprintf oc "	ldr	r2, = %s\n" profiling_counter_table_name;
        fprintf oc "	ldr	r1, = %s\n" profiling_id_table_name;
	fprintf oc "	mov	r0, #%d\n" nr_items;
	fprintf oc "	b	%s\n" profiling_write_table_helper;;
  
  let print_atexit oc to_be_called =
      	fprintf oc "	ldr	r0, = %s\n" to_be_called;
	fprintf oc "	b	atexit\n";;

  let print_epilogue oc =
    print_profiling_epilogue text_print_fun_info (Init_atexit print_atexit) arm_profiling_stub oc;
    if !Clflags.option_g then begin
      Debug.compute_gnu_file_enum (fun f -> ignore (print_file oc f));
      section oc Section_text;
    end

  let default_falignment = 4

  let address = if Archi.ptr64 then ".quad" else ".4byte"
end

let sel_target () =
  let module S : PRINTER_OPTIONS = struct

    let vfpv3 = Configuration.model >= "armv7"
  end in
  (module Target(S) : TARGET)
