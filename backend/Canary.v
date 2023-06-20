Require Import Coqlib Wfsimpl Maps Errors Integers Values.
Require Import AST Linking Globalenvs.
Require Import Op Registers RTL.
Require Compopts.

Definition canary_needed (f : function) : bool :=
  match getcanary with
  | Some _ =>
         zle 0 f.(fn_stacksize) &&
      Compopts.stack_protector tt &&
      (Compopts.stack_protector_all tt ||
         zlt 0 f.(fn_stacksize))
  | None => false
  end.

Definition canary_size (f : function) :=
  if canary_needed f
  then if Archi.canary64 then 8 else 4
  else 0.

Definition canary_chunk :=
  if Archi.canary64 then Mint64 else Mint32.

Definition code_append (st : code * positive) fop :=
  let (co, pc) := st in
  (PTree.set pc (fop pc) co, Pos.succ pc).

Definition entry_sequence entrypoint offset tmpreg code0 :=
  match getcanary with
  | None => code0
  | Some canary_op =>
      let code1 := code_append code0
                     (fun pc => Iop canary_op nil tmpreg (Pos.succ pc)) in
      let code2 := code_append code1
                               (fun pc => Istore canary_chunk (Ainstack offset) nil tmpreg (Pos.succ pc)) in
      code_append code2 (fun _ => Iop clearcanary nil tmpreg entrypoint)
  end.

Lemma code_append_remain: forall pc' st fop (LT: Plt pc' (snd st)),
    (fst (code_append st fop)) ! pc' = (fst st) ! pc'.
Proof.
  unfold code_append, Plt. intros.
  destruct st as (co, pc). cbn in *.
  apply PTree.gso. lia.
Qed.

Lemma code_append_incr: forall st fop,
    (snd (code_append st fop)) = Pos.succ (snd st).
Proof.
  unfold code_append. intros.
  destruct st as (co, pc). reflexivity.
Qed.

Ltac rew_code_append_remain := rewrite code_append_remain by (repeat rewrite code_append_incr ; unfold Plt in *; cbn; lia).

Lemma entry_sequence_remain: forall pc' entrypoint offset tmpreg co pc
  (LT: Plt pc' pc),
    (fst (entry_sequence entrypoint offset tmpreg (co, pc))) ! pc' = co ! pc'.
Proof.
  intros. unfold entry_sequence.
  destruct getcanary. 2: reflexivity.
  repeat rew_code_append_remain.
  reflexivity.
Qed.
  
Definition transf_function (f : function) : function :=
  let needed := canary_needed f in
  let tmpreg := Pos.succ (max_reg_function f) in
  let next_pc := Pos.succ (max_pc_function f) in
  let offset := Ptrofs.repr f.(fn_stacksize) in
  {| fn_sig := f.(fn_sig);
     fn_params := f.(fn_params);
     fn_code :=
      if needed
      then
        fst (entry_sequence f.(fn_entrypoint) offset tmpreg (f.(fn_code), next_pc))
      else f.(fn_code);
    fn_stacksize :=f.(fn_stacksize) + (canary_size f);
    fn_entrypoint := if needed then next_pc else f.(fn_entrypoint) |}.

Definition transf_fundef (fd: fundef) : fundef :=
  transf_fundef transf_function fd.

Definition transf_program (p: program) : program :=
  transform_program transf_fundef p.
