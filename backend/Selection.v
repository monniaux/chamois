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

(** Instruction selection *)

(** The instruction selection pass recognizes opportunities for using
  combined arithmetic and logical operations and addressing modes
  offered by the target processor.  For instance, the expression [x + 1]
  can take advantage of the "immediate add" instruction of the processor,
  and on the PowerPC, the expression [(x >> 6) & 0xFF] can be turned
  into a "rotate and mask" instruction.

  Instruction selection proceeds by bottom-up rewriting over expressions.
  The source language is Cminor and the target language is CminorSel. *)

Require String.
Require Import Coqlib Maps.
Require Import AST Errors Integers Globalenvs Builtins Switch.
Require Cminor.
Require Import Op CminorSel OpHelpers Cminortyping.
Require Import SelectOp SplitLong SelectLong SelectDiv Floats.
Require Machregs.

Local Open Scope cminorsel_scope.
Local Open Scope error_monad_scope.

(** Conversion of conditions *)

Function condexpr_of_expr (e: expr) (expected : option bool) : condexpr :=
  match e with
  | Eop (Ocmp c) el => CEcond c expected el
  | Econdition a b c => CEcondition a (condexpr_of_expr b expected)
                                      (condexpr_of_expr c expected)
  | Elet a b => CElet a (condexpr_of_expr b expected)
  | _ => CEcond (Ccompuimm Cne Int.zero) expected (e ::: Enil)
  end.

Function condition_of_expr (e: expr) : condition * exprlist :=
  match e with
  | Eop (Ocmp c) el => (c, el)
  | _ => (Ccompuimm Cne Int.zero, e ::: Enil)
  end.

(** Conversion of loads and stores *)

Definition load (chunk: memory_chunk) (e1: expr) :=
  match addressing chunk e1 with
  | (mode, args) => Eload chunk mode args
  end.

Definition store (chunk: memory_chunk) (e1 e2: expr) :=
  match addressing chunk e1 with
  | (mode, args) => Sstore chunk mode args e2
  end.

(** Instruction selection for operator applications.  Most of the work
    is done by the processor-specific smart constructors defined
    in modules [SelectOp] and [SelectLong]. *)

Section SELECTION.

Definition globdef := AST.globdef Cminor.fundef unit.
Variable defmap: QITree.t globdef.
Context {hf: helper_functions}.

Definition sel_constant (cst: Cminor.constant) : expr :=
  match cst with
  | Cminor.Ointconst n => Eop (Ointconst n) Enil
  | Cminor.Ofloatconst f => Eop (Ofloatconst f) Enil
  | Cminor.Osingleconst f => Eop (Osingleconst f) Enil
  | Cminor.Olongconst n => longconst n
  | Cminor.Oaddrsymbol id ofs => addrsymbol id ofs
  | Cminor.Oaddrstack ofs => addrstack ofs
  end.

Definition sel_unop (op: Cminor.unary_operation) (arg: expr) : expr :=
  match op with
  | Cminor.Ocast8unsigned => cast8unsigned arg
  | Cminor.Ocast8signed => cast8signed arg
  | Cminor.Ocast16unsigned => cast16unsigned arg
  | Cminor.Ocast16signed => cast16signed arg
  | Cminor.Onegint => negint arg
  | Cminor.Onotint => notint arg
  | Cminor.Onegf => negf arg
  | Cminor.Oabsf => absf arg
  | Cminor.Onegfs => negfs arg
  | Cminor.Oabsfs => absfs arg
  | Cminor.Osingleoffloat => singleoffloat arg
  | Cminor.Ofloatofsingle => floatofsingle arg
  | Cminor.Ointoffloat => intoffloat arg
  | Cminor.Ointuoffloat => intuoffloat arg
  | Cminor.Ofloatofint => floatofint arg
  | Cminor.Ofloatofintu => floatofintu arg
  | Cminor.Ointofsingle => intofsingle arg
  | Cminor.Ointuofsingle => intuofsingle arg
  | Cminor.Osingleofint => singleofint arg
  | Cminor.Osingleofintu => singleofintu arg
  | Cminor.Onegl => negl arg
  | Cminor.Onotl => notl arg
  | Cminor.Ointoflong => intoflong arg
  | Cminor.Olongofint => longofint arg
  | Cminor.Olongofintu => longofintu arg
  | Cminor.Olongoffloat => longoffloat arg
  | Cminor.Olonguoffloat => longuoffloat arg
  | Cminor.Ofloatoflong => floatoflong arg
  | Cminor.Ofloatoflongu => floatoflongu arg
  | Cminor.Olongofsingle => longofsingle arg
  | Cminor.Olonguofsingle => longuofsingle arg
  | Cminor.Osingleoflong => singleoflong arg
  | Cminor.Osingleoflongu => singleoflongu arg
  end.

Definition expr_false := Eop (Ointconst Int.zero) Enil.
Definition expr_true := Eop (Ointconst Int.one) Enil.
Definition expr_single fs := Eop (Osingleconst fs) Enil.
Definition expr_to_single f:= expr_single (Float.to_single f).
Definition expr_to_single_UP f:= expr_single (Float.to_single_UP f).
Definition expr_to_single_DN f:= expr_single (Float.to_single_DN f).

Definition compf_const (c: comparison) (e1: expr) (f2: float) : expr :=
  match c with
  | Ceq =>
      if double_representable_as_single_dec f2
      then compfs Ceq e1 (expr_to_single f2)
      else expr_false
  | Cne =>
      if double_representable_as_single_dec f2
      then compfs Cne e1 (expr_to_single f2)
      else expr_true
  | Cge => compfs Cge e1 (expr_to_single_UP f2)
  | Clt => compfs Clt e1 (expr_to_single_UP f2)
  | Cle => compfs Cle e1 (expr_to_single_DN f2)
  | Cgt => compfs Cgt e1 (expr_to_single_DN f2)
  end.
                
(** Original definition:
<<
Nondetfunction compf (c: comparison) (e1: expr) (e2: expr) :=
  match e1, e2 with
  | Eop Ofloatofsingle (x1 ::: Enil), Eop (Ofloatconst f2) Enil =>
      if Compopts.optim_float_compare tt
      then compf_const c x1 f2
      else Eop (Ocmp (Ccompf c)) (e1 ::: e2 ::: Enil)
  | Eop (Ofloatconst f1) Enil, Eop Ofloatofsingle (x2 ::: Enil) =>
      if Compopts.optim_float_compare tt
      then compf_const (swap_comparison c) x2 f1
      else Eop (Ocmp (Ccompf c)) (e1 ::: e2 ::: Enil)
  | _, _ => Eop (Ocmp (Ccompf c)) (e1 ::: e2 ::: Enil)
  end.
>>
*)

Inductive compf1_cases: forall (e1: expr) (e2: expr), Type :=
  | compf1_case1: forall x1 f2, compf1_cases (Eop Ofloatofsingle (x1 ::: Enil)) (Eop (Ofloatconst f2) Enil)
  | compf1_case2: forall f1 x2, compf1_cases (Eop (Ofloatconst f1) Enil) (Eop Ofloatofsingle (x2 ::: Enil))
  | compf1_default: forall (e1: expr) (e2: expr), compf1_cases e1 e2.

Definition compf1_match (e1: expr) (e2: expr) :=
  match e1 as zz1, e2 as zz2 return compf1_cases zz1 zz2 with
  | Eop Ofloatofsingle (x1 ::: Enil), Eop (Ofloatconst f2) Enil => compf1_case1 x1 f2
  | Eop (Ofloatconst f1) Enil, Eop Ofloatofsingle (x2 ::: Enil) => compf1_case2 f1 x2
  | e1, e2 => compf1_default e1 e2
  end.

Definition compf1 (c: comparison) (e1: expr) (e2: expr) :=
  match compf1_match e1 e2 with
  | compf1_case1 x1 f2 => (* Eop Ofloatofsingle (x1 ::: Enil), Eop (Ofloatconst f2) Enil *) 
      if Compopts.optim_float_compare tt
      then compf_const c x1 f2
      else compf c e1 e2
  | compf1_case2 f1 x2 => (* Eop (Ofloatconst f1) Enil, Eop Ofloatofsingle (x2 ::: Enil) *) 
      if Compopts.optim_float_compare tt
      then compf_const (swap_comparison c) x2 f1
      else compf c e1 e2
  | compf1_default e1 e2 => compf c e1 e2
  end.

Definition sel_binop (op: Cminor.binary_operation) (arg1 arg2: expr) : expr :=
  match op with
  | Cminor.Oexpect ty => arg1
  | Cminor.Oadd => add arg1 arg2
  | Cminor.Osub => sub arg1 arg2
  | Cminor.Omul => mul arg1 arg2
  | Cminor.Odiv => divs arg1 arg2
  | Cminor.Odiv_exact => divs_exact arg1 arg2
  | Cminor.Odivu => divu arg1 arg2
  | Cminor.Omod => mods arg1 arg2
  | Cminor.Omodu => modu arg1 arg2
  | Cminor.Oand => and arg1 arg2
  | Cminor.Oor => or arg1 arg2
  | Cminor.Oxor => xor arg1 arg2
  | Cminor.Oshl => shl arg1 arg2
  | Cminor.Oshr => shr arg1 arg2
  | Cminor.Oshru => shru arg1 arg2
  | Cminor.Oaddf => addf arg1 arg2
  | Cminor.Osubf => subf arg1 arg2
  | Cminor.Omulf => mulf arg1 arg2
  | Cminor.Odivf => divf arg1 arg2
  | Cminor.Oaddfs => addfs arg1 arg2
  | Cminor.Osubfs => subfs arg1 arg2
  | Cminor.Omulfs => mulfs arg1 arg2
  | Cminor.Odivfs => divfs arg1 arg2
  | Cminor.Oaddl => addl arg1 arg2
  | Cminor.Osubl => subl arg1 arg2
  | Cminor.Omull => mull arg1 arg2
  | Cminor.Odivl => divls arg1 arg2
  | Cminor.Odivl_exact => divls_exact arg1 arg2
  | Cminor.Odivlu => divlu arg1 arg2
  | Cminor.Omodl => modls arg1 arg2
  | Cminor.Omodlu => modlu arg1 arg2
  | Cminor.Oandl => andl arg1 arg2
  | Cminor.Oorl => orl arg1 arg2
  | Cminor.Oxorl => xorl arg1 arg2
  | Cminor.Oshll => shll arg1 arg2
  | Cminor.Oshrl => shrl arg1 arg2
  | Cminor.Oshrlu => shrlu arg1 arg2
  | Cminor.Ocmp c => comp c arg1 arg2
  | Cminor.Ocmpu c => compu c arg1 arg2
  | Cminor.Ocmpf c => compf1 c arg1 arg2
  | Cminor.Ocmpfs c => compfs c arg1 arg2
  | Cminor.Ocmpl c => cmpl c arg1 arg2
  | Cminor.Ocmplu c => cmplu c arg1 arg2
  end.

Definition sel_select (ty: typ) (cnd ifso ifnot: expr) : expr :=
   let (cond, args) := condition_of_expr cnd in
   match SelectOp.select ty cond args ifso ifnot with
   | Some a => a
   | None => Econdition (condexpr_of_expr cnd None) ifso ifnot
   end.

(** Conversion from Cminor expression to Cminorsel expressions *)

Fixpoint sel_expr (a: Cminor.expr) : expr :=
  match a with
  | Cminor.Evar id => Evar id
  | Cminor.Econst cst => sel_constant cst
  | Cminor.Eunop op arg => sel_unop op (sel_expr arg)
  | Cminor.Ebinop op arg1 arg2 => sel_binop op (sel_expr arg1) (sel_expr arg2)
  | Cminor.Eload chunk addr => load chunk (sel_expr addr)
  end.

Fixpoint sel_exprlist (al: list Cminor.expr) : exprlist :=
  match al with
  | nil => Enil
  | a :: bl => Econs (sel_expr a) (sel_exprlist bl)
  end.

Definition sel_select_opt (ty: typ) (arg1 arg2 arg3: Cminor.expr) : option expr :=
  let (cond, args) := condition_of_expr (sel_expr arg1) in
  SelectOp.select ty cond args (sel_expr arg2) (sel_expr arg3).

(** Recognition of immediate calls and calls to built-in functions
    that should be inlined *)

Inductive call_kind : Type :=
  | Call_default
  | Call_imm (id: qualident)
  | Call_builtin (ef: external_function).

Definition expr_is_addrof_ident (e: Cminor.expr) : option qualident :=
  match e with
  | Cminor.Econst (Cminor.Oaddrsymbol id ofs) =>
      if Ptrofs.eq ofs Ptrofs.zero then Some id else None
  | _ => None
  end.

Definition classify_call (e: Cminor.expr) : call_kind :=
  match expr_is_addrof_ident e with
  | None => Call_default
  | Some id =>
      match defmap!.id with
      | Some(Gfun(External ef)) => if ef_inline ef then Call_builtin ef else Call_imm id
      | _ => Call_imm id
      end
  end.

(** Builtin arguments and results *)

Definition sel_builtin_arg
       (e: Cminor.expr) (c: builtin_arg_constraint): AST.builtin_arg expr :=
  let e' := sel_expr e in
  let ba := builtin_arg e' in
  if builtin_arg_ok ba c then ba else BA e'.

Fixpoint sel_builtin_args
       (el: list Cminor.expr)
       (cl: list builtin_arg_constraint): list (AST.builtin_arg expr) :=
  match el with
  | nil => nil
  | e :: el =>
      sel_builtin_arg e (List.hd OK_default cl) :: sel_builtin_args el (List.tl cl)
  end.

Definition sel_builtin_res (optid: option ident) : builtin_res ident :=
  match optid with
  | None => BR_none
  | Some id => BR id
  end.

(** Known builtin functions *)
Inductive case_intconst : expr -> Type :=
  | case_intconst_int:
    forall n, case_intconst (Eop (Ointconst n) Enil)
  | case_intconst_other:
    forall e, case_intconst e.

Definition build_case_intconst (e: expr) : case_intconst e :=
  match e return case_intconst e with
  | Eop (Ointconst n) Enil => case_intconst_int n
  | e => case_intconst_other e
  end.

Function sel_known_builtin (bf: builtin_function) (args: exprlist) :=
  match bf, args with
  | BI_platform b, _ =>
      SelectOp.platform_builtin b args
  | BI_standard BI_i32_udiv_exact, a1 ::: a2 ::: Enil =>
      Some (divu_exact a1 a2)
  | BI_standard BI_i32_sdiv_exact, a1 ::: a2 ::: Enil =>
      Some (divs_exact a1 a2)
  | BI_standard BI_i64_udiv_exact, a1 ::: a2 ::: Enil =>
      Some (divlu_exact a1 a2)
  | BI_standard BI_i64_sdiv_exact, a1 ::: a2 ::: Enil =>
      Some (divls_exact a1 a2)
  | BI_standard (BI_select ty), a1 ::: a2 ::: a3 ::: Enil =>
      Some (sel_select ty a1 a2 a3)
  | BI_standard (BI_copy ty), e1 ::: e2 ::: Enil =>
      match build_case_intconst e2 with
      | case_intconst_other _ =>
          Some (Eop (Ocopy) (e1 ::: e2 ::: Enil))
      | case_intconst_int n =>
          Some (Eop (Ocopyimm n) (e1 ::: Enil))
      end
  | BI_standard BI_fabs, a1 ::: Enil =>
      Some (SelectOp.absf a1)
  | BI_standard BI_fabsf, a1 ::: Enil =>
      Some (SelectOp.absfs a1)
  | BI_standard BI_isnanf, e ::: Enil => Some (compfs Cne e e)
  | BI_standard BI_isnan, e ::: Enil => Some (compf Cne e e)
  | BI_standard BI_isinf, e ::: Enil =>
        let inf := Eop (Ofloatconst (Binary.B754_infinity 53 1024 false)) Enil in
        let abs := SelectOp.absf e in
        Some (compf Ceq abs inf)
  | BI_standard BI_isinff, e ::: Enil =>
        let inf := Eop (Osingleconst (Binary.B754_infinity 24 128 false)) Enil in
        let abs := SelectOp.absfs e in
        Some (compfs Ceq abs inf)
  | BI_standard BI_isfinitef, e ::: Enil =>
      match (if Compopts.optim_fast_isxx tt
             then SelectOp.fast_isfinitef e else None) with
      | None =>
        let inf := Eop (Osingleconst (Binary.B754_infinity 24 128 false)) Enil in
        let abs := SelectOp.absfs e in
        Some (compfs Clt abs inf)
      | some_e' => some_e'
      end
  | BI_standard BI_isfinite, e ::: Enil =>
      match (if Compopts.optim_fast_isxx tt
             then SelectOp.fast_isfinite e else None) with
      | None =>
        let inf := Eop (Ofloatconst (Binary.B754_infinity 53 1024 false)) Enil in
        let abs := SelectOp.absf e in
        Some (compf Clt abs inf)
      | some_e' => some_e'
      end
  | BI_standard BI_fsqrt, a1 ::: Enil =>
      SelectOp.sqrtf a1
  | BI_standard BI_fsqrtf, a1 ::: Enil =>
      SelectOp.sqrtfs a1
  | _, _ =>
      None
  end.

(** A CminorSel statement that does nothing, like [Sskip], but reduces. *)

Definition Sno_op := Sseq Sskip Sskip.

(** Builtin functions in general *)

Definition sel_builtin_default (optid: option ident) (ef: external_function)
                               (args: list Cminor.expr) :=
  Sbuiltin (sel_builtin_res optid) ef
           (sel_builtin_args args (Machregs.builtin_constraints ef)).

Definition sel_builtin (optid: option ident) (ef: external_function)
                               (args: list Cminor.expr) :=
  match ef with
  | EF_builtin name sg =>
      match lookup_builtin_function name sg with
      | Some bf =>
          match optid with
          | Some id =>
              match sel_known_builtin bf (sel_exprlist args) with
              | Some a => Sassign id a
              | None => sel_builtin_default optid ef args
              end
          | None =>
              Sno_op   (**r builtins with semantics are pure *)
          end
      | None => sel_builtin_default optid ef args
      end
  | _ =>
      sel_builtin_default optid ef args
  end.

(** Conversion of Cminor [switch] statements to decision trees. *)

Parameter compile_switch: function_attributes -> Z -> nat -> table -> comptree.

Section SEL_SWITCH.

Variable make_cmp_eq: expr -> Z -> expr.
Variable make_cmp_ltu: expr -> Z -> expr.
Variable make_sub: expr -> Z -> expr.
Variable make_to_int: expr -> expr.

Fixpoint sel_switch (arg: nat) (t: comptree): exitexpr :=
  match t with
  | CTaction act =>
      XEexit act
  | CTifeq key act t' =>
      XEcondition (condexpr_of_expr (make_cmp_eq (Eletvar arg) key) None)
                  (XEexit act)
                  (sel_switch arg t')
  | CTiflt key t1 t2 =>
      XEcondition (condexpr_of_expr (make_cmp_ltu (Eletvar arg) key) None)
                  (sel_switch arg t1)
                  (sel_switch arg t2)
  | CTjumptable ofs sz tbl t' =>
      XElet (make_sub (Eletvar arg) ofs)
        (XEcondition (condexpr_of_expr (make_cmp_ltu (Eletvar O) sz) None)
                     (XEjumptable (make_to_int (Eletvar O)) tbl)
                     (sel_switch (S arg) t'))
  end.

End SEL_SWITCH.

Definition sel_switch_int :=
  sel_switch
    (fun arg n => comp Ceq arg (Eop (Ointconst (Int.repr n)) Enil))
    (fun arg n => compu Clt arg (Eop (Ointconst (Int.repr n)) Enil))
    (fun arg ofs => sub arg (Eop (Ointconst (Int.repr ofs)) Enil))
    (fun arg => arg).

Definition sel_switch_long :=
  sel_switch
    (fun arg n => cmpl Ceq arg (longconst (Int64.repr n)))
    (fun arg n => cmplu Clt arg (longconst (Int64.repr n)))
    (fun arg ofs => subl arg (longconst (Int64.repr ofs)))
    lowlong.

(** "If conversion": conversion of certain if-then-else statements
  into branchless conditional move instructions. *)

(** Recognition of "then" and "else" statements that support if-conversion.
  Basically we are interested in assignments to local variables [id = e].
  However the front-end may have put [skip] statements and debug annotations
  around these assignments. *)

Inductive stmt_class : Type :=
  | SCskip
  | SCassign (id: ident) (a: Cminor.expr)
  | SCother.

Fixpoint classify_stmt (s: Cminor.stmt) : stmt_class :=
  match s with
  | Cminor.Sskip => SCskip
  | Cminor.Sassign id a =>
      match a with
      | Cminor.Evar id2 => if ident_eq id id2 then SCskip else SCassign id a
      | _ =>  SCassign id a
      end
  | Cminor.Sbuiltin None (EF_debug _ _ _) _ => SCskip
  | Cminor.Sseq s1 s2 =>
      match classify_stmt s1, classify_stmt s2 with
      | SCskip, c2 => c2
      | c1, SCskip => c1
      | _, _ => SCother
      end
  | _ => SCother
  end.

(** External heuristic to limit the amount of if-conversion performed.
    Arguments are: the condition, the "then" and the "else" expressions,
    and the type at which selection is done. *)

Parameter if_conversion_heuristic:
  ident -> Cminor.expr -> Cminor.expr -> Cminor.expr -> AST.typ -> CminorSel.stmt -> bool.

Definition if_conversion_base
      (ki: known_idents) (env: typenv)
      (cond: Cminor.expr) (id: ident) (ifso ifnot:  Cminor.expr)
      (kont: stmt) : option stmt :=
  let ty := env id in
  if is_known ki id
  && safe_expr ki ifso && safe_expr ki ifnot
  && if_conversion_heuristic id cond ifso ifnot ty kont
  then option_map
         (fun sel => Sassign id sel)
         (sel_select_opt ty cond ifso ifnot)
  else None.

Definition if_conversion
      (ki: known_idents) (env: typenv)
      (cond: Cminor.expr) (ifso ifnot: Cminor.stmt)
      (kont: stmt) : option stmt :=
  match classify_stmt ifso, classify_stmt ifnot with
  | SCskip, SCassign id a =>
      if_conversion_base ki env cond id (Cminor.Evar id) a kont
  | SCassign id a, SCskip =>
      if_conversion_base ki env cond id a (Cminor.Evar id) kont
  | SCassign id1 a1, SCassign id2 a2 =>
      if ident_eq id1 id2
      then if_conversion_base ki env cond id1 a1 a2 kont
      else None
  | _, _ => None
  end.

Definition extract_expect1 (e : Cminor.expr) : option bool :=
  match e with
  | Cminor.Ebinop (Cminor.Oexpect ty) e1 (Cminor.Econst (Cminor.Ointconst c)) =>
    Some (if Int.eq_dec c Int.zero then false else true)
  | Cminor.Ebinop (Cminor.Oexpect ty) e1 (Cminor.Econst (Cminor.Olongconst c)) =>
    Some (if Int64.eq_dec c Int64.zero then false else true)
  | _ => None
  end.

Definition extract_expect (e : Cminor.expr) : option bool :=
  match e with
  | Cminor.Ebinop (Cminor.Ocmpu Cne) e1 (Cminor.Econst (Cminor.Ointconst c)) =>
    if Int.eq_dec c Int.zero then extract_expect1 e1 else None
  | _ => extract_expect1 e
  end.

(** Conversion from Cminor statements to Cminorsel statements. *)

Variable attr: function_attributes.

(** [sel_stmt ki env s k] returns the Cminorsel statement corresponding
    to the Cminor statement [s].
    [ki] and [env] are typing information used for if-conversion.
    [k] is the "continuation" of [s]: a Cminorsel statement that comes
    next after executing the translation of [s].  It's only approximate,
    and used only by the if-conversion heuristics. [Sskip] is used as
    the "don't know" value for [k]. *)

Fixpoint sel_stmt (ki: known_idents) (env: typenv) (s: Cminor.stmt) (k: stmt): res stmt :=
  match s with
  | Cminor.Sskip => OK Sskip
  | Cminor.Sassign id e => OK (Sassign id (sel_expr e))
  | Cminor.Sstore chunk addr rhs => OK (store chunk (sel_expr addr) (sel_expr rhs))
  | Cminor.Scall optid sg fn args =>
      OK (match classify_call fn with
      | Call_default => Scall optid sg (inl _ (sel_expr fn)) (sel_exprlist args)
      | Call_imm id  => Scall optid sg (inr _ id) (sel_exprlist args)
      | Call_builtin ef => sel_builtin optid ef args
      end)
  | Cminor.Sbuiltin optid ef args =>
      OK (sel_builtin optid ef args)
  | Cminor.Stailcall sg fn args =>
      OK (match classify_call fn with
      | Call_imm id  => Stailcall sg (inr _ id) (sel_exprlist args)
      | _            => Stailcall sg (inl _ (sel_expr fn)) (sel_exprlist args)
      end)
  | Cminor.Sseq s1 s2 =>
      do s2' <- sel_stmt ki env s2 k;
      do s1' <- sel_stmt ki env s1 s2';
      OK (Sseq s1' s2')
  | Cminor.Sifthenelse e ifso ifnot =>
      match if_conversion ki env e ifso ifnot k with
      | Some s => OK s
      | None =>
        do ifso' <- sel_stmt ki env ifso k;
        do ifnot' <- sel_stmt ki env ifnot k;
        OK (Sifthenelse (condexpr_of_expr (sel_expr e)
                          (extract_expect e)) ifso' ifnot')
      end
  | Cminor.Sloop body =>
      do body' <- sel_stmt ki env body Sskip; OK (Sloop body')
  | Cminor.Sblock body =>
      do body' <- sel_stmt ki env body k; OK (Sblock body')
  | Cminor.Sexit n => OK (Sexit n)
  | Cminor.Sswitch false e cases dfl =>
      let t := compile_switch attr Int.modulus dfl cases in
      if validate_switch Int.modulus dfl cases t
      then OK (Sswitch (XElet (sel_expr e) (sel_switch_int O t)))
      else Error (msg "Selection: bad switch (int)")
  | Cminor.Sswitch true e cases dfl =>
      let t := compile_switch attr Int64.modulus dfl cases in
      if validate_switch Int64.modulus dfl cases t
      then OK (Sswitch (XElet (sel_expr e) (sel_switch_long O t)))
      else Error (msg "Selection: bad switch (long)")
  | Cminor.Sreturn None => OK (Sreturn None)
  | Cminor.Sreturn (Some e) => OK (Sreturn (Some (sel_expr e)))
  | Cminor.Slabel lbl body =>
      do body' <- sel_stmt ki env body k; OK (Slabel lbl body')
  | Cminor.Sgoto lbl => OK (Sgoto lbl)
  end.

End SELECTION.

(** Conversion of functions. *)

Definition known_id (f: Cminor.function) : known_idents :=
  let add (ki: known_idents) (id: ident) := PTree.set id tt ki in
  List.fold_left add f.(Cminor.fn_vars)
      (List.fold_left add f.(Cminor.fn_params) (PTree.empty unit)).

Definition sel_function (dm: QITree.t globdef) (hf: helper_functions) (f: Cminor.function) : res function :=
  let ki := known_id f in
  do env <- Cminortyping.type_function f;
  do body' <- sel_stmt dm (Cminor.fn_attr f) ki env f.(Cminor.fn_body) Sskip;
  OK (mkfunction
        f.(Cminor.fn_sig)
        f.(Cminor.fn_params)
        f.(Cminor.fn_vars)
        f.(Cminor.fn_stackspace)
        body'
        f.(Cminor.fn_attr)).

Definition sel_fundef (dm: QITree.t globdef) (hf: helper_functions) (f: Cminor.fundef) : res fundef :=
  transf_partial_fundef (sel_function dm hf) f.

(** Setting up the helper functions. *)

(** We build a partial mapping from global identifiers to their definitions,
  restricting ourselves to the globals we are interested in, namely
  the external function declarations that are marked as runtime library
  helpers.
  This ensures that the mapping remains small and that [lookup_helper]
  below is efficient. *)

Definition globdef_of_interest (gd: globdef) : bool :=
  match gd with
  | Gfun (External (EF_runtime name sg)) => true
  | _ => false
  end.

Definition record_globdefs (defmap: QITree.t globdef) : QITree.t globdef :=
  QITree.fold
    (fun m id gd => if globdef_of_interest gd then QITree.set id gd m else m)
    defmap QITree.empty.

Definition lookup_helper_aux
     (name: String.string) (sg: signature) (res: option ident)
     (id: qualident) (gd: globdef) :=
  match id, gd with
  | exist _ (cons id nil) _, Gfun (External (EF_runtime name' sg')) =>
      if String.string_dec name name' && signature_eq sg sg'
      then Some id
      else res
  | _, _ => res
  end.

Definition lookup_helper (globs: QITree.t globdef)
                         (name: String.string) (sg: signature) : res ident :=
  match QITree.fold (lookup_helper_aux name sg) globs None with
  | Some id => OK id
  | None    => Error (MSG name :: MSG ": missing or incorrect declaration" :: nil)
  end.

Local Open Scope string_scope.

Definition get_helpers (defmap: QITree.t globdef) : res helper_functions :=
  let globs := record_globdefs defmap in
  do i64_dtos <- lookup_helper globs "__compcert_i64_dtos" sig_f_l ;
  do i64_dtou <- lookup_helper globs "__compcert_i64_dtou" sig_f_l ;
  do i64_stod <- lookup_helper globs "__compcert_i64_stod" sig_l_f ;
  do i64_utod <- lookup_helper globs "__compcert_i64_utod" sig_l_f ;
  do i64_stof <- lookup_helper globs "__compcert_i64_stof" sig_l_s ;
  do i64_utof <- lookup_helper globs "__compcert_i64_utof" sig_l_s ;
  do i64_sdiv <- lookup_helper globs "__compcert_i64_sdiv" sig_ll_l ;
  do i64_udiv <- lookup_helper globs "__compcert_i64_udiv" sig_ll_l ;
  do i64_smod <- lookup_helper globs "__compcert_i64_smod" sig_ll_l ;
  do i64_umod <- lookup_helper globs "__compcert_i64_umod" sig_ll_l ;
  do i64_shl <- lookup_helper globs "__compcert_i64_shl" sig_li_l ;
  do i64_shr <- lookup_helper globs "__compcert_i64_shr" sig_li_l ;
  do i64_sar <- lookup_helper globs "__compcert_i64_sar" sig_li_l ;
  do i64_umulh <- lookup_helper globs "__compcert_i64_umulh" sig_ll_l ;
  do i64_smulh <- lookup_helper globs "__compcert_i64_smulh" sig_ll_l ;
  do i32_sdiv <- lookup_helper globs "__compcert_i32_sdiv" sig_ii_i ;
  do i32_udiv <- lookup_helper globs "__compcert_i32_udiv" sig_ii_i ;
  do i32_smod <- lookup_helper globs "__compcert_i32_smod" sig_ii_i ;
  do i32_umod <- lookup_helper globs "__compcert_i32_umod" sig_ii_i ;
  do f64_div <- lookup_helper globs "__compcert_f64_div" sig_ff_f ;
  do f32_div <- lookup_helper globs "__compcert_f32_div" sig_ss_s ;
  OK (mk_helper_functions
     i64_dtos i64_dtou i64_stod i64_utod i64_stof i64_utof
     i64_sdiv i64_udiv i64_smod i64_umod
     i64_shl i64_shr i64_sar
     i64_umulh i64_smulh
     i32_sdiv i32_udiv i32_smod i32_umod
     f64_div f32_div).

(** Conversion of programs. *)

Definition sel_program (p: Cminor.program) : res program :=
  let dm := prog_defmap p in
  do hf <- get_helpers dm;
  transform_partial_program (sel_fundef dm hf) p.

