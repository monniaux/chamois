(* *********************************************************************)
(*                                                                     *)
(*              The Compcert verified compiler                         *)
(*                                                                     *)
(*          Xavier Leroy, INRIA Paris-Rocquencourt                     *)
(*                                                                     *)
(*     +  Boulmé & Monniaux, VERIMAG, for memcpy realignments          *)
(*                                                                     *)
(*  Copyright Institut National de Recherche en Informatique et en     *)
(*  Automatique.  All rights reserved.  This file is distributed       *)
(*  under the terms of the INRIA Non-Commercial License Agreement.     *)
(*                                                                     *)
(* *********************************************************************)

(** Constant propagation over RTL.  This is one of the optimizations
  performed at RTL level.  It proceeds by a standard dataflow analysis
  and the corresponding code rewriting. *)

Require Import Coqlib Maps Integers Floats Lattice Kildall.
Require Import AST Memcpy Linking Builtins.
Require Compopts Machregs.
Require Import Op Registers RTL.
Require Import Liveness ValueDomain ValueAOp ValueAnalysis.
Require Import ConstpropOp.

(** The code transformation builds on the results of the static analysis
  of values from module [ValueAnalysis].  It proceeds instruction by
  instruction.
- Operators whose arguments are all statically known are turned into
  ``load integer constant'', ``load float constant'' or ``load
  symbol address'' operations.  Likewise for loads whose result can
  be statically predicted.
- Operators for which some but not all arguments are known are subject
  to strength reduction (replacement by cheaper operators) and
  similarly for the addressing modes of load and store instructions.
- Cast operators that have no effect (because their arguments are
  already normalized to the destination type) are removed.
- Conditional branches and multi-way branches are statically resolved
  into [Inop] instructions when possible.
- Other instructions are unchanged.

  In addition, we try to jump over conditionals whose condition can
  be statically resolved based on the abstract state "after" the
  instruction that branches to the conditional.  A typical example is:
<<
          1: x := 0 and goto 2
          2: if (x == 0) goto 3 else goto 4
>>
    where other instructions branch into 2 with different abstract values
    for [x].  We transform this code into:
<<
          1: x := 0 and goto 3
          2: if (x == 0) goto 3 else goto 4
>>
*)

Definition transf_ros (ae: AE.t) (ros: reg + qualident) : reg + qualident :=
  match ros with
  | inl r =>
      match areg ae r with
      | Ptr(Gl symb ofs) => if Ptrofs.eq ofs Ptrofs.zero then inr _ symb else ros
      | _ => ros
      end
  | inr s => ros
  end.

Fixpoint successor_rec (n: nat) (f: function) (ae: AE.t) (pc: node) : node :=
  match n with
  | O => pc
  | S n' =>
      match f.(fn_code)!pc with
      | Some (Inop s)
      | Some (Iassert _ _ s) =>
          successor_rec n' f ae s
      | Some (Icond cond args s1 s2 _) =>
          match resolve_branch (eval_static_condition cond (aregs ae args)) with
          | Some b => successor_rec n' f ae (if b then s1 else s2)
          | None => pc
          end
      | _ => pc
      end
  end.

Definition num_iter := 10%nat.

Definition successor (f: function) (ae: AE.t) (pc: node) : node :=
  successor_rec num_iter f ae pc.

Fixpoint builtin_arg_reduction (ae: AE.t) (a: builtin_arg reg) :=
  match a with
  | BA r =>
      match areg ae r with
      | I n => BA_int n
      | L n => BA_long n
      | F n => if Compopts.generate_float_constants tt then BA_float n else a
      | FS n => if Compopts.generate_float_constants tt then BA_single n else a
      | _ => a
      end
  | BA_splitlong hi lo =>
      match builtin_arg_reduction ae hi, builtin_arg_reduction ae lo with
      | BA_int nhi, BA_int nlo => BA_long (Int64.ofwords nhi nlo)
      | hi', lo' => BA_splitlong hi' lo'
      end
  | BA_addptr a1 a2 =>
      BA_addptr (builtin_arg_reduction ae a1) (builtin_arg_reduction ae a2)
  | _ => a
  end.

Definition builtin_arg_strength_reduction
      (ae: AE.t) (a: builtin_arg reg) (c: builtin_arg_constraint) :=
  let a' := builtin_arg_reduction ae a in
  if builtin_arg_ok a' c then a' else a.

Fixpoint builtin_args_strength_reduction
      (ae: AE.t) (al: list (builtin_arg reg)) (cl: list builtin_arg_constraint) :=
  match al with
  | nil => nil
  | a :: al =>
      builtin_arg_strength_reduction ae a (List.hd OK_default cl)
      :: builtin_args_strength_reduction ae al (List.tl cl)
  end.

(** For debug annotations, add constant values to the original info
    instead of replacing it. *)

Fixpoint debug_strength_reduction (ae: AE.t) (al: list (builtin_arg reg)) :=
  match al with
  | nil => nil
  | a :: al =>
      let a' := builtin_arg_reduction ae a in
      let al' := a :: debug_strength_reduction ae al in
      match a, a' with
      | BA _, (BA_int _ | BA_long _ | BA_float _ | BA_single _) => a' :: al'
      | _, _ => al'
      end
  end.

Definition builtin_strength_reduction
             (ae: AE.t) (ef: external_function) (al: list (builtin_arg reg)) :=
  match ef with
  | EF_debug _ _ _ => debug_strength_reduction ae al
  | _ => builtin_args_strength_reduction ae al (Machregs.builtin_constraints ef)
  end.

(*
Definition transf_builtin
             (ae: AE.t) (am: amem) (rm: romem)
             (ef: external_function)
             (args: list (builtin_arg reg)) (res: builtin_res reg) (s: node) :=
  let dfl := Ibuiltin ef (builtin_strength_reduction ae ef args) res s in
  match ef, res with
  | EF_builtin name sg, BR rd =>
      match lookup_builtin_function name sg with
      | Some bf => 
          match eval_static_builtin_function ae am rm bf args with
          | Some a =>
              match const_for_result a with
              | Some cop => Iop cop nil rd s
              | None => dfl
              end
          | None => dfl
          end
      | None => dfl
      end
  | _, _ => dfl
  end.
*)

Definition ofs_of_aptr (ap : aptr): option Z :=
  match ap with
  | Gl _ ofs | Stk ofs => Some (Ptrofs.unsigned ofs)
  | _ => None
  end.

Definition ofs_of_aval (av : aval) :=
  match av with
  | Uns ap _ | Sgn ap _ | Num ap | Ptr ap | Ifptr ap => ofs_of_aptr ap
  | _ => None
  end.

Definition block_align_of_aptr stk_al (global_alignof: qualident -> Z) (ap: aptr): Z :=
  match ap with
  | Gl id _ | Glo id => global_alignof id
  | Stk _ => stk_al
  | _ => 1 (* safe by default and useless in principle *)
  end.


Definition block_align_of_aval stk_al (global_alignof: qualident -> Z) (av: aval): Z :=
  match av with
  | Uns ap _ | Sgn ap _ | Num ap | Ptr ap | Ifptr ap =>
    block_align_of_aptr stk_al global_alignof ap
  | _ => 1 (* safe by default and useless in principle *)
  end.

(*
Definition builtin_arg_get arg ae :=
  match arg with
  | BA r => Some (areg ae r)
  | BA_int i => Some (I i)
  | BA_long l => Some (L l)
  | BA_float f => Some (F f)
  | BA_single s => Some (FS s)
  | _ => None
  end.
 *)

Definition transf_instr (f: function) (an: PMap.t VA.t) (rm: romem) glob_al
                        (pc: node) (instr: instruction) :=
  match an!!pc with
  | VA.Bot =>
      instr
  | VA.State ae am =>
      match instr with
      | Iop op args res s =>
          let aargs := aregs ae args in
          let a := eval_static_operation op aargs in
          let s' := successor f (AE.set res a ae) s in
          match (match const_for_result a with
                 | (Some c) as c' => if is_cheaper_than c op then c' else None
                 | None => None
                 end) with
          | Some cop =>
              Iop cop nil res s'
          | None =>
              let (op', args') := op_strength_reduction op args aargs in
              Iop op' args' res s'
          end
      | Iload TRAP chunk addr args dst s =>
          let aargs := aregs ae args in
          let a := ValueDomain.loadv chunk rm am (eval_static_addressing addr aargs) in
          match const_for_result a with
          | Some cop =>
              Iop cop nil dst s
          | None =>
              let (addr', args') := addr_strength_reduction addr args aargs in
              Iload TRAP chunk addr' args' dst s
          end
      | Istore chunk addr args src s =>
          let aargs := aregs ae args in
          let (addr', args') := addr_strength_reduction addr args aargs in
          Istore chunk addr' args' src s
      | Icall sig ros args res s =>
          Icall sig (transf_ros ae ros) args res s
      | Itailcall sig ros args =>
          Itailcall sig (transf_ros ae ros) args
      | Ibuiltin ef args res s =>
          let red_args := builtin_strength_reduction ae ef args in
          let dfl := Ibuiltin ef red_args res s in
          match ef with
          | EF_memcpy None => 
             match res with
             | BR_none => Inop s (** elimination of 0 memcpy *)
             | _ => dfl
             end
          | EF_memcpy (Some chk) =>
              let sz := Zpos (cpy_sz chk) in
              let al := cpy_al chk in
              if Compopts.optim_reduce_memcpy tt
              then
                match args with
                | dst :: src :: nil =>
                    let adst := abuiltin_arg ae am rm dst in
                    let asrc := abuiltin_arg ae am rm src in
                    match ofs_of_aval adst, ofs_of_aval asrc with
                    | Some odst, Some osrc =>
                       let stk_al := Memory.Mem.size_alignment (fn_stacksize f) in
                       let glob_al := Z.gcd
                          (block_align_of_aval stk_al glob_al adst)
                          (block_align_of_aval stk_al glob_al asrc) in
                       Ibuiltin (EF_memcpy (Some (update_bal chk glob_al odst osrc))) red_args res s
                    | _, _ => dfl
                    end
                | _ => dfl
                end
              else dfl
          | EF_builtin name sg =>
              match res, lookup_builtin_function name sg with
              | BR rd, Some bf => 
                  match eval_static_builtin_function ae am rm bf args with
                  | Some a =>
                      match const_for_result a with
                      | Some cop => Iop cop nil rd s
                      | None => dfl
                      end
                 | None => dfl
                 end
             | _, _ => dfl
             end
          | _ => dfl
          end
      | Icond cond args s1 s2 i =>
          let aargs := aregs ae args in
          match resolve_branch (eval_static_condition cond aargs) with
          | Some b =>
              if b then Inop s1 else Inop s2
          | None =>
              let (cond', args') := cond_strength_reduction cond args aargs in
              Icond cond' args' s1 s2 i
          end
      | Ijumptable arg tbl =>
          match areg ae arg with
          | I n =>
              match list_nth_z tbl (Int.unsigned n) with
              | Some s => Inop s
              | None => instr
              end
          | _ => instr
          end
      | Iassert _ _ s => Inop s
      | _ =>
          instr
      end
  end.

Definition vrelax := true. (* relaxation in analyze *)

Definition print {A: Type} (printer: A -> unit) (v: A) : A :=
  let unused := printer v in v.

Definition print_if_debug {A: Type} (printer: A -> unit) (v: A) (flag: bool) : A :=
  if flag then print printer v else v.

Parameter print_va_fn : function -> PMap.t VA.t -> unit.

Definition cp_ctx: Type := (va_ctx * (qualident -> Z))%type.

Definition varmap_align {F V} (dm: globmap (globdef F V)) id: Z :=
 match QITree.get id dm with
 | Some (Gvar v) => v.(gvar_align)
 | _ => 1 (* default value *)
 end.

Definition ctx_for (p: program): cp_ctx := (vc_for p, varmap_align (prog_defmap p)). (* FIXME: two computations of prog_defmap here ! *)

Definition transf_function (ctx:cp_ctx) (f: function) : function :=
  let vc := fst ctx in
  let an := print_if_debug (print_va_fn f) (ValueAnalysis.analyze vrelax vc f) (Compopts.print_constprop_va tt) in
  mkfunction
    f.(fn_sig)
    f.(fn_params)
    f.(fn_stacksize)
<<<<<<< HEAD
    (PTree.map (transf_instr f an vc) f.(fn_code))
    f.(fn_entrypoint)
    f.(fn_attr).
=======
    (PTree.map (transf_instr f an vc (snd ctx)) f.(fn_code))
    f.(fn_entrypoint).
>>>>>>> origin/chamois-merge-btlmemcpy

Definition transf_fundef ctx (fd: fundef) : fundef :=
  AST.transf_fundef (transf_function ctx) fd.

Definition transf_program (p: program) : program :=
  transform_program (transf_fundef (ctx_for p)) p. 
