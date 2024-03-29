(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Copyright VERIMAG. All rights reserved.                   *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib Maps List Integers.
Import ListNotations.
Require Import AST.
Require Import RTL Op Registers.

(** This pass adds intra-procedural control-flow checking *)

(** State monad *)

Record state : Type := mkstate {
  st_nextnode: positive;                (**r last used CFG node *)
  st_code: code;                        (**r current CFG  *)
}.

(** Monotone evolution of the state. *)

Inductive sincr (s1 s2: state) : Prop :=
  Sincr (NEXTNODE: Ple s1.(st_nextnode) s2.(st_nextnode)).

Remark sincr_refl: forall s, sincr s s.
Proof.
  intros; constructor; extlia.
Qed.

Lemma sincr_trans: forall s1 s2 s3, sincr s1 s2 -> sincr s2 s3 -> sincr s1 s3.
Proof.
  intros. inv H; inv H0. constructor; extlia.
Qed.

(** Dependently-typed state monad, ensuring that the final state is
  greater or equal (in the sense of predicate [sincr] above) than
  the initial state. *)

Inductive res {A: Type} {s: state}: Type := R (x: A) (s': state) (I: sincr s s').

Definition proj_val {A: Type} {st: state} (r: @res A st) :=
  let '(R v _ _) := r in v.

Definition proj_st {A: Type} {st: state} (r: @res A st) :=
  let '(R _ st' _) := r in st'.

Definition mon (A: Type) : Type := forall (s: state), @res A s.

(** Operations on this monad. *)

Definition ret {A: Type} (x: A): mon A :=
  fun s => R x s (sincr_refl s).

Definition bind {A B: Type} (x: mon A) (f: A -> mon B): mon B :=
  fun s1 => match x s1 with R vx s2 I1 =>
              match f vx s2 with R vy s3 I2 =>
                R vy s3 (sincr_trans s1 s2 s3 I1 I2)
              end
            end.

Notation "'do' X <- A ; B" := (bind A (fun X => B))
   (at level 200, X ident, A at level 100, B at level 200).

Program Definition set_instr (pc: node) (i: instruction): mon unit :=
  fun s =>
    R tt
      (mkstate s.(st_nextnode) (PTree.set pc i s.(st_code)))
      _.
Next Obligation.
  intros; constructor; simpl; extlia.
Qed.

Program Definition add_instr (i: instruction): mon node :=
  fun s =>
    let pc := s.(st_nextnode) in
    R pc
      (mkstate (Pos.succ pc) (PTree.set pc i s.(st_code)))
      _.
Next Obligation.
  intros; constructor; simpl; extlia.
Qed.

Program Definition reserve_nodes (numnodes: positive): mon positive :=
  fun s =>
    R s.(st_nextnode)
      (mkstate (Pos.add s.(st_nextnode) numnodes) s.(st_code))
      _.
Next Obligation.
  intros; constructor; simpl; extlia.
Qed.

Program Definition ptree_mfold {A: Type} (f: positive -> A -> mon unit) (t: PTree.t A): mon unit :=
  fun s =>
    R tt
      (PTree.fold (fun s1 k v => match f k v s1 return _ with R _ s2 _ => s2 end) t s)
      _.
Next Obligation.
  apply PTree_Properties.fold_rec.
  auto.
  apply sincr_refl.
  intros. destruct (f k v a). eapply sincr_trans; eauto.
Qed.

Section transfer_instruction.

Variable gsr rts : reg.
Variable abort : node.
Variable inb : node.
Variable is_entrypoint : bool.

(* Definition int_of_node (i: node) := Int.repr (Zpos i). *)

Definition set_xor_gsr pc c rs sig1 sig2 pred (next: node) :=
  do pc1   <- add_instr (Iop (Oxorimm sig1) [gsr] rts next);
  do pc2   <- add_instr (Iop (Oxorimm sig2) [gsr] rts next);
  do dcond <- set_instr pc (Icond c rs pc1 pc2 pred);
  ret tt.

Definition add_test d sig :=
  do pc2 <- add_instr (Icond (Ccompimm Cne sig) [gsr] abort d (Some false));
  do pc1 <- add_instr (Iop Oxor [gsr;rts] gsr pc2);
  ret pc1.

Parameter hash_signature : node -> int.

Definition mk_signatures (d1 d2 : node) :=
  let s1 := hash_signature d1 in
  let s2 := hash_signature d2 in
  if Int.eq s1 s2 then
    if Int.eq s1 Int.zero then (Int.one, s2) else (Int.zero, s2)
  else (s1, s2).

Definition transf_instr (pc : node) (i : instruction) :=
  match i with
  | Icond c rs d1 d2 pred =>
      let sigs := mk_signatures d1 d2 in
      let sig1 := fst sigs in
      let sig2 := snd sigs in
      do pcchk1 <- add_test d1 sig1;
      do pcchk2 <- add_test d2 sig2;
      do pcnext <- add_instr (Icond c rs pcchk1 pcchk2 pred);
      do pcgsr  <- set_xor_gsr pc c rs sig1 sig2 pred pcnext;
      ret tt
  (* TODO jump tables *)
  | _ => ret tt
  end.

End transfer_instruction.

Definition insert_abort_blk :=
  let abort := Ibuiltin EF_cm_catch [] BR_none in
  do pc  <- add_instr (abort xH);
  do di  <- set_instr pc (abort pc);
  ret pc.

Definition transf_function (f : function) : function :=
  let res :=
    if in_dec eq_function_attr (Harden CFC) (fn_attr f) then
      let initstate := mkstate (Pos.succ (max_pc_function f)) (fn_code f) in
      let maxr := max_reg_function f in
      let gsr := Pos.succ maxr in
      let rts := Pos.succ gsr in
      let res :=
        (do abort   <- insert_abort_blk;
         do dco     <- ptree_mfold (fun pc i => transf_instr gsr rts abort pc i) (fn_code f);
         do pcentry <- add_instr (Iop (Ointconst (Int.repr 42)) [] gsr (fn_entrypoint f));
         ret pcentry) initstate in
      ((proj_st res).(st_code), proj_val res)
    else (fn_code f, fn_entrypoint f)
  in mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) (fst res) (snd res) (fn_attr f).

Definition transf_fundef (fd: fundef) : fundef :=
  AST.transf_fundef transf_function fd.

Definition transf_program (p: program): program :=
  AST.transform_program transf_fundef p.
