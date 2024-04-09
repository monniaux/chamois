(**************************************************************)
(*                                                            *)
(*             The Compcert verified compiler                 *)
(*                                                            *)
(*           Basile Pesin          VERIMAG, UGA               *)
(*                                                            *)
(*  Protectedright VERIMAG. All rights reserved.                   *)
(*  This file is distributed under the terms of the INRIA     *)
(*  Non-Commercial License Agreement.                         *)
(*                                                            *)
(**************************************************************)

Require Import Coqlib List Permutation Maps Integers.
Import ListNotations.
Require Import AST Linking Smallstep.
Require Import Globalenvs Values.
Require Import Op Registers Memory RTL.
Require Import CFC IPCFC.
(* Require Import Kildall. *)
(* Require Import RTLpast. *)
(* Require Import RTLtyping. *)

(** Static specification of the IPCFC transformation *)

Lemma bind_inv {A B} : forall x k st v st' P,
    @bind A B x k st = Errors.OK (R v st' P) ->
    exists vx st1 P1 P2, x st = Errors.OK (R vx st1 P1) /\ k vx st1 = Errors.OK (R v st' P2).
Proof.
  intros * BIND.
  unfold bind in BIND.
  destruct (x st) as [[vx st1]|] eqn:X; [|inv BIND].
  destruct (k vx st1) as [[]|] eqn:K; inv BIND.
  repeat (esplit; eauto).
Qed.

Ltac monadInv :=
  match goal with
  | H:bind _ _ _ = Errors.OK (R _ _ _) |- _ =>
      apply bind_inv in H as (?v&?st&?INCR&?INCR&?X&?K)
  | H: bind _ _ _ = Errors.OK ?res |- _ => destruct res as [?v ?st ?INCR]
  | H: ret _ _ = Errors.OK _ |- _ => inv H
  | H: add_instr' _ _ = Errors.OK _ |- _ => inv H
  | H: set_instr' _ _ _ = Errors.OK _ |- _ => inv H
  | H: sincr _ _ |- _ => inv H; unfold Ple in *
  | v:unit |- _ => destruct v
  end; simpl in *.

Lemma ptree_mfold_rec {A} f tree st st' (P : state -> Prop) :
  P st ->
  (forall pc i st1 st2,
      sincr st st1 ->
      tree!pc = Some i ->
      P st1 ->
      f pc i st1 = Errors.OK st2 ->
      P (proj_st st2)) ->
  @ptree_mfold A f tree st = Errors.OK st' ->
  P (proj_st st').
Proof.
  intros * P0 FP. revert st'.
  unfold ptree_mfold.
  apply PTree_Properties.fold_rec; auto using sincr_refl.
  - intros * BIND. now inv BIND.
  - intros * NONE FIND1 IND [] BIND.
    repeat monadInv.
    eapply IND in X; eauto.
    eapply FP in K; eauto.
Qed.

Lemma ptree_mfold_rec2 {A} f m_final st st' (P : PTree.t A -> state -> Prop) :
  (forall m m' a, (forall x, m ! x = m' ! x) -> P m a -> P m' a) ->
  P (PTree.empty _) st ->
  (forall m pc i st1 st2,
      sincr st st1 ->
      m!pc = None ->
      m_final!pc = Some i ->
      P m st1 ->
      f pc i st1 = Errors.OK st2 ->
      P (PTree.set pc i m) (proj_st st2)) ->
  @ptree_mfold A f m_final st = Errors.OK st' ->
  P m_final (proj_st st').
Proof.
  intros * COMPAT P0 FP. revert st'.
  unfold ptree_mfold; simpl.
  apply PTree_Properties.fold_rec; auto using sincr_refl.
  - intros * EQ IND * F. eauto.
  - intros * F. monadInv. auto using sincr_refl.
  - intros * NONE FIND1 IND * BIND.
    repeat monadInv.
    specialize (IND _ X); simpl in *.
    eapply FP in K; eauto.
Qed.

Opaque ptree_mfold.

Definition st_code_preserves st st' pc :=
  forall i, (st_code st)!pc = Some i -> (st_code st')!pc = Some i.

Ltac simpl_ptree_set :=
  repeat
    match goal with
    | |- (PTree.set ?pc _ _) ! ?pc = _ => rewrite PTree.gss; eauto
    | |- (PTree.set ?pc _ _) ! _ = _ => rewrite PTree.gso; eauto
    | |- _ <> _ => lia
    | |- Pos.lt _ _ => lia
    | PRES: forall _, _ -> st_code_preserves _ ?st _ |- (st_code ?st) ! ?pc = _ =>
        eapply PRES; eauto; simpl
    | PRES: forall _, _ -> _ -> st_code_preserves _ ?st _ |- (st_code ?st) ! ?pc = _ =>
        eapply PRES; eauto; simpl
    end.

Lemma harden_name'_spec: forall id st id' st' I,
    harden_name' id st = Errors.OK (R id' st' I) ->
    harden_name id = Errors.OK id' /\ st' = st.
Proof.
  intros * TR. unfold harden_name', lift_error in TR.
  destruct (harden_name _); repeat monadInv; eauto.
  inv TR.
Qed.

Lemma add_instr'_preserves : forall i st pc st' I,
    add_instr' i st = Errors.OK (R pc st' I) ->
    forall pc, (pc < st_nextnode st)%positive -> st_code_preserves st st' pc.
Proof.
  intros * ADD ?? LT FIND.
  repeat monadInv; simpl.
  repeat simpl_ptree_set.
Qed.

Definition sig_spec (fhash: qualident -> int) code pc id rd pcnext :=
  code!pc = Some (Iop (Ointconst (fhash id)) [] rd pcnext).

Lemma set_entry_sig_spec : forall id rd pcnext st pc st' I,
    set_entry_sig id rd pcnext st = Errors.OK (R pc st' I) ->
    sig_spec hash_entry_sig (st_code st') pc id rd pcnext
    /\ pc = st_nextnode st
    /\ (st_nextnode st < st_nextnode st')%positive
    /\ forall pc, (pc < st_nextnode st)%positive -> st_code_preserves st st' pc.
Proof.
  intros * SET; split; [|split; [|split]].
  - unfold set_entry_sig in SET. unfold sig_spec.
    repeat monadInv; simpl; repeat simpl_ptree_set.
  - unfold set_entry_sig in SET. now repeat monadInv.
  - unfold set_entry_sig in SET. repeat monadInv. lia.
  - intros. eapply add_instr'_preserves in SET; eauto.
Qed.

Lemma set_exit_sig_spec : forall id rd pcnext st pc st' I,
    set_exit_sig id rd pcnext st = Errors.OK (R pc st' I) ->
    sig_spec hash_exit_sig (st_code st') pc id rd pcnext
    /\ pc = st_nextnode st
    /\ (st_nextnode st < st_nextnode st')%positive
    /\ forall pc, (pc < st_nextnode st)%positive -> st_code_preserves st st' pc.
Proof.
  intros * SET; split; [|split; [|split]].
  - unfold set_exit_sig in SET. unfold sig_spec.
    repeat monadInv; simpl; repeat simpl_ptree_set.
  - unfold set_exit_sig in SET. now repeat monadInv.
  - unfold set_exit_sig in SET. repeat monadInv. lia.
  - intros. eapply add_instr'_preserves in SET; eauto.
Qed.

(** ** Spec for transf_call *)

Definition call_spec' code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext pcentry pcxor1 pccall pcload pcexit pcxor2 pccheck pcstore :=
    exists id',
      harden_name id = Errors.OK id'
      /\ code!pc = Some (Inop pcentry)
      /\ sig_spec hash_entry_sig code pcentry id' tmp1 pcxor1
      /\ code!pcxor1 = Some (mk_xor [gsrv; tmp1] tmp1 pccall)
      /\ code!pccall = Some (Icall (transf_sig sig) (inr id') (gsr::tmp1::args) r pcload)
      /\ code!pcload = Some (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr] tmp1 pcexit)
      /\ sig_spec hash_exit_sig code pcexit id' tmp2 pcxor2
      /\ code!pcxor2 = Some (mk_xor [tmp1; tmp2] tmp1 pccheck)
      /\ code!pccheck = Some (mk_cond [tmp1; gsrv] abort pcstore (Some false))
      /\ code!pcstore = Some (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv pcnext).

Definition call_spec code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext :=
    exists pcentry pcxor1 pccall pcload pcexit pcxor2 pccheck pcstore,
      call_spec' code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext pcentry pcxor1 pccall pcload pcexit pcxor2 pccheck pcstore.

Definition strong_call_spec code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext minpc maxpc :=
    exists pcentry pcxor1 pccall pcload pcexit pcxor2 pccheck pcstore,
      call_spec' code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext pcentry pcxor1 pccall pcload pcexit pcxor2 pccheck pcstore
      /\ Forall (fun pc => (minpc <= pc)%positive) [pcentry;pcxor1;pccall;pcload;pcexit;pcxor2;pccheck;pcstore]
      /\ Forall (fun pc => (pc < maxpc)%positive) [pcentry;pcxor1;pccall;pcload;pcexit;pcxor2;pccheck;pcstore].

Lemma strong_call_spec_bounds : forall code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext minpc minpc' maxpc maxpc',
    (minpc' <= minpc)%positive ->
    (maxpc <= maxpc')%positive ->
    strong_call_spec code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext minpc maxpc ->
    strong_call_spec code gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext minpc' maxpc'.
Proof.
  intros * LE1 LE2 SPEC.
  unfold strong_call_spec, call_spec, call_spec' in *.
  repeat
    match goal with
    | H: exists _, _ |- _ => destruct H
    | H: _ /\ _ |- _ => destruct H
    | H: Forall _ _ |- _ => inv H
    end.
  repeat esplit; eauto.
  1,2:repeat constructor; lia.
Qed.

Lemma transf_call_preserves : forall gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st st' I,
    transf_call gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st = Errors.OK (R tt st' I) ->
    forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * CALL.
  unfold transf_call, set_exit_sig, set_entry_sig in CALL.
  repeat monadInv.
  apply harden_name'_spec in X as (?&?); subst.
  intros * NEQ LT' ??; simpl. simpl_ptree_set.
Qed.

Lemma transf_strong_call_spec : forall gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st st' I,
    (pc < st_nextnode st)%positive ->
    transf_call gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st = Errors.OK (R tt st' I) ->
    strong_call_spec (st_code st') gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext (st_nextnode st) (st_nextnode st')
    /\ forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * LT CALL. split; eauto using transf_call_preserves.
  unfold transf_call, set_exit_sig in CALL.
  repeat monadInv.
  repeat
    match goal with
    | X: harden_name' _ _ = Errors.OK _ |- _ =>
        apply harden_name'_spec in X as (?X&?EQ); subst
    | X: set_entry_sig _ _ _ _ = Errors.OK _ |- _ =>
        eapply set_entry_sig_spec in X as (?SSPEC&?EQ&?LT&?SPRES); subst
    end; repeat monadInv.
  do 8 esplit. firstorder. eauto.
  do 1 esplit. firstorder. eauto.
  1-9:unfold sig_spec in *; simpl; simpl_ptree_set.
  all:repeat constructor; auto; lia.
Qed.

Corollary transf_call_spec : forall gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st st' I,
    (pc < st_nextnode st)%positive ->
    transf_call gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext st = Errors.OK (R tt st' I) ->
    call_spec (st_code st') gsr gsrv tmp1 tmp2 abort pc sig id args r pcnext
    /\ forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * LT CALL.
  edestruct transf_strong_call_spec as (SPEC&?); eauto.
  split; auto.
  unfold strong_call_spec, call_spec in *.
  repeat
    match goal with
    | H: exists _, _ |- _ => destruct H
    | H: _ /\ _ |- _ => destruct H
    end; eauto 17.
Qed.

(** ** Spec for transf_return *)

Definition return_spec' code fid gsr gsrv rts tmp1 pc o pcexit pcxor2 pcstore pcret :=
  code!pc = Some (mk_xor [rts;gsrv] rts pcexit)
  /\ sig_spec hash_exit_sig code pcexit fid tmp1 pcxor2
  /\ code!pcxor2 = Some (mk_xor [tmp1; rts] rts pcstore)
  /\ code!pcstore = Some (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] rts pcret)
  /\ code!pcret = Some (Ireturn o).

Definition return_spec code fid gsr gsrv rts tmp1 pc o :=
    exists pcexit pcxor2 pcstore pcret,
      return_spec' code fid gsr gsrv rts tmp1 pc o pcexit pcxor2 pcstore pcret.

Definition strong_return_spec code fid gsr gsrv rts tmp1 pc o minpc maxpc :=
  exists pcexit pcxor2 pcstore pcret,
      return_spec' code fid gsr gsrv rts tmp1 pc o pcexit pcxor2 pcstore pcret
      /\ Forall (fun pc => (minpc <= pc)%positive) [pcexit;pcxor2;pcstore;pcret]
      /\ Forall (fun pc => (pc < maxpc)%positive) [pcexit;pcxor2;pcstore;pcret].

Lemma strong_return_spec_bounds : forall code fid gsr gsrv rts tmp1 pc o minpc minpc' maxpc maxpc',
    (minpc' <= minpc)%positive ->
    (maxpc <= maxpc')%positive ->
    strong_return_spec code fid gsr gsrv rts tmp1 pc o minpc maxpc ->
    strong_return_spec code fid gsr gsrv rts tmp1 pc o minpc' maxpc'.
Proof.
  intros * LE1 LE2 SPEC.
  unfold strong_return_spec, return_spec, return_spec' in *.
  repeat
    match goal with
    | H: exists _, _ |- _ => destruct H
    | H: _ /\ _ |- _ => destruct H
    | H: Forall _ _ |- _ => inv H
    end.
  repeat esplit; eauto.
  1,2:repeat constructor; lia.
Qed.

Lemma transf_return_preserves : forall fid gsr gsrv rts tmp1 pc o st st' I,
    transf_return fid gsr gsrv rts tmp1 pc o st = Errors.OK (R tt st' I) ->
    forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * RETURN.
  unfold transf_return, set_exit_sig, set_entry_sig in RETURN.
  repeat monadInv.
  intros * NEQ LT' ??; simpl. simpl_ptree_set.
Qed.

Lemma transf_strong_return_spec : forall fid gsr gsrv rts tmp1 pc o st st' I,
    (pc < st_nextnode st)%positive ->
    transf_return fid gsr gsrv rts tmp1 pc o st = Errors.OK (R tt st' I) ->
    strong_return_spec (st_code st') fid gsr gsrv rts tmp1 pc o (st_nextnode st) (st_nextnode st')
    /\ forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * LT RETURN. split; eauto using transf_return_preserves.
  unfold transf_return in RETURN.
  repeat monadInv.
  repeat
    match goal with
    | X: harden_name' _ _ = Errors.OK _ |- _ =>
        apply harden_name'_spec in X as (?X&?EQ); subst
    | X: set_exit_sig _ _ _ _ = Errors.OK _ |- _ =>
        eapply set_exit_sig_spec in X as (?SSPEC&?EQ&?LT&?SPRES); subst
    end; repeat monadInv.
  do 4 esplit. firstorder. eauto.
  1-5:unfold sig_spec in *; simpl; simpl_ptree_set.
  all:repeat constructor; auto; lia.
Qed.

Corollary transf_return_spec : forall fid gsr gsrv rts tmp1 pc o st st' I,
    (pc < st_nextnode st)%positive ->
    transf_return fid gsr gsrv rts tmp1 pc o st = Errors.OK (R tt st' I) ->
    return_spec (st_code st') fid gsr gsrv rts tmp1 pc o
    /\ forall pc', pc' <> pc -> (pc' < st_nextnode st)%positive -> st_code_preserves st st' pc'.
Proof.
  intros * LT RETURN.
  edestruct transf_strong_return_spec as (SPEC&?); eauto.
  split; auto.
  unfold strong_return_spec, return_spec in *.
  repeat
    match goal with
    | H: exists _, _ |- _ => destruct H
    | H: _ /\ _ |- _ => destruct H
    end; eauto 17.
Qed.

(** ** Spec for insert_abort_blk *)

Definition abort_blk_spec code pc :=
  code!pc = Some (Ibuiltin EF_cm_catch [] BR_none pc).

Lemma insert_abort_blk_spec : forall st pc st' I,
  insert_abort_blk' st = Errors.OK (R pc st' I) ->
  abort_blk_spec (st_code st') pc
  /\ (st_nextnode st < st_nextnode st')%positive.
Proof.
  intros * INS. inv INS; simpl.
  unfold abort_blk_spec.
  split; [|lia]. simpl_ptree_set.
Qed.

Definition gsr_spec code fid gsrv gsrp stacksize pc pcnext pcstore pcgsr :=
  code!pc = Some (Iop (Ointconst (hash_entry_sig fid)) [] gsrv pcstore)
  /\ code!pcstore = Some (Istore Mint32 (Ainstack stacksize) [] gsrv pcgsr)
  /\ code!pcgsr = Some (Iop (Oaddrstack stacksize) [] gsrp pcnext).

Open Scope positive.

Lemma init_gsr_spec : forall fid gsrv gsrp stacksize pcnext st pc st' I,
    init_gsr fid gsrv gsrp stacksize pcnext st = Errors.OK (R pc st' I) ->
    exists pcstore pcgsr,
      gsr_spec (st_code st') fid gsrv gsrp stacksize pc pcnext pcstore pcgsr
      /\ st_nextnode st <= pcstore < st_nextnode st'
      /\ st_nextnode st <= pcgsr < st_nextnode st'
      /\ st_nextnode st <= pc < st_nextnode st'.
Proof.
  intros * INIT.
  unfold init_gsr in INIT. repeat monadInv.
  do 2 esplit. repeat split.
  all:simpl_ptree_set. all:lia.
Qed.

Definition gsr f := Pos.succ (max_reg_function f).
Definition gsrv f := Pos.succ (gsr f).
Definition rts f := Pos.succ (gsrv f).
Definition tmp1 f := Pos.succ (rts f).
Definition tmp2 f := Pos.succ (tmp1 f).

Lemma transf_unprotected_entry:
  forall id f f',
    transf_function_unprotected id f = Errors.OK f' ->
    exists pcabort pcret pcstore pcgsr,
         gsr_spec (fn_code f') id (gsrv f) (gsr f) Ptrofs.zero (fn_entrypoint f') (fn_entrypoint f) pcstore pcgsr
      /\ call_spec (fn_code f') (gsr f) (gsrv f) (rts f) (tmp1 f) pcabort (fn_entrypoint f) (fn_sig f) id (fn_params f) (tmp2 f) pcret
      /\ (fn_code f')!pcret = Some (Ireturn (match sig_res (fn_sig f) with Tvoid => None | _ => Some (tmp2 f) end)).
Proof.
  intros * TR.
  unfold transf_function_unprotected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND in TR; inv TR; simpl.
  repeat monadInv. simpl in *.
  apply insert_abort_blk_spec in X as (?&?LT).
  apply init_gsr_spec in X0 as (?&?&(C1&C2&C3)&B1&B2&B3). repeat monadInv.
  apply transf_call_spec in X2 as (?&PRES); [|simpl; lia].
  repeat monadInv.
  do 4 eexists. split; [|split]; [|eauto|simpl_ptree_set].
  split; [|split].
  all:simpl_ptree_set.
Qed.

Lemma transf_protected_entry internals:
  forall id f f',
    transf_function_protected internals id f = Errors.OK f' ->
    exists id' pcabort pcxor pcstore pcsig pccheck,
      harden_name id = Errors.OK id'
      /\ (fn_code f')!(fn_entrypoint f') = Some (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr f] (gsrv f) pcxor)
      /\ (fn_code f')!pcxor = Some (mk_xor [gsrv f; rts f] (gsrv f) pcstore)
      /\ (fn_code f')!pcstore = Some (Istore Mint32 (Aindexed Ptrofs.zero) [gsr f] (gsrv f) pcsig)
      /\ sig_spec hash_entry_sig (fn_code f') pcsig id' (tmp1 f) pccheck
      /\ (fn_code f')!pccheck = Some (mk_cond [gsrv f;tmp1 f] pcabort (fn_entrypoint f) (Some false)).
Proof.
  intros * TR.
  unfold transf_function_protected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND in TR; inv TR; simpl.
  repeat monadInv. simpl in *.
  apply harden_name'_spec in X as (?&?); subst.
  apply set_entry_sig_spec in X3 as (?&ESIG&?LT&PRES). repeat monadInv.
  unfold sig_spec in *.
  do 6 eexists. firstorder.
  all:simpl_ptree_set. auto.
Qed.

Ltac cases :=
  repeat
    match goal with
    | H: context [ match ?x with _ => _ end ] |- _ => destruct x
    end.

Fact transf_instr_protected_preserves :
  forall internals fid gsr gsrv rts tmp1 tmp2 abort pc i st st' INCR,
    transf_instr_protected internals fid gsr gsrv rts tmp1 tmp2 abort pc i st = Errors.OK (R tt st' INCR) ->
    (forall pc', pc' <> pc -> pc' < st_nextnode st -> st_code_preserves st st' pc').
Proof.
  intros * TR * NEQ LT ? FIND.
  unfold transf_instr_protected, transf_return in *; cases; repeat monadInv; auto.
  - (* call *)
    eapply transf_call_preserves in TR; eauto.
  - (* tail call *)
    inv TR.
  - (* return *)
    eapply set_exit_sig_spec in X2 as (?&?&?&PRES); simpl in *; subst.
    simpl_ptree_set.
Qed.

Definition protected_instr_spec (internals: QITree.t unit) code f fid pc i :=
  match i with
  | Icall sig (inr cfid) rs r pcnext =>
      match internals!.cfid with
      | Some _ =>
          exists abort, call_spec code (gsr f) (gsrv f) (tmp1 f) (tmp2 f) abort pc sig cfid rs r pcnext
      | None => code!pc = Some i
      end
  | Itailcall _ _ _ => False
  | Ireturn o =>
      return_spec code fid (gsr f) (gsrv f) (rts f) (tmp1 f) pc o
  | _ => code ! pc = Some i
  end.

Definition strong_protected_instr_spec (internals: QITree.t unit) m code f fid pc i minpc maxpc :=
  match i with
  | Icall sig (inr cfid) rs r pcnext =>
      match internals!.cfid with
      | Some _ =>
          m!pc = Some i ->
          exists abort, strong_call_spec code (gsr f) (gsrv f) (tmp1 f) (tmp2 f) abort pc sig cfid rs r pcnext minpc maxpc
      | None => code!pc = Some i
      end
  | Itailcall _ _ _ => m!pc = Some i -> False
  | Ireturn o =>
      m!pc = Some i ->
      strong_return_spec code fid (gsr f) (gsrv f) (rts f) (tmp1 f) pc o minpc maxpc
  | _ => code ! pc = Some i
  end.

Ltac conjs :=
  repeat
    match goal with
    | H: exists _, _ |- _ => destruct H
    | H: _ /\ _ |- _ => destruct H
    end.

Lemma strong_protected_instr_spec_protected_instr_spec : forall internals m code f fid pc i minpc maxpc,
    m!pc = Some i ->
    strong_protected_instr_spec internals m code f fid pc i minpc maxpc ->
    protected_instr_spec internals code f fid pc i.
Proof.
  intros * M SPEC.
  destruct i; simpl in *; cases; repeat monadInv; auto.
  - specialize (SPEC M).
    unfold strong_call_spec, call_spec in *.
    conjs; eauto 18.
  - specialize (SPEC M).
    unfold strong_return_spec, return_spec in *.
    conjs; eauto 18.
Qed.

Lemma strong_protected_instr_spec_preserves : forall internals m f fid pc i minpc maxpc st1 st2,
    sincr st1 st2 ->
    st_code_preserves st1 st2 pc ->
    (forall pc', (minpc <= pc' < maxpc)%positive -> st_code_preserves st1 st2 pc') ->
    strong_protected_instr_spec internals m (st_code st1) f fid pc i minpc maxpc ->
    strong_protected_instr_spec internals m (st_code st2) f fid pc i minpc maxpc.
Proof.
  intros * INCR PRES1 PRES SPEC.
  destruct i; simpl in *; cases; eauto.
  - intros M. specialize (SPEC M).
    unfold strong_call_spec, call_spec, call_spec' in *.
    conjs.
    repeat match goal with H: Forall _ _ |- _ => inv H end.
    repeat esplit; eauto.
    all:try eapply PRES; eauto.
    1,2:repeat constructor; auto.
  - intros M. specialize (SPEC M).
    unfold strong_return_spec, return_spec, return_spec' in *.
    conjs.
    repeat match goal with H: Forall _ _ |- _ => inv H end.
    repeat esplit. eapply PRES1; eauto.
    all:try eapply PRES; eauto.
Qed.

Lemma strong_protected_instr_spec_set : forall internals m f fid pc i pc' i' minpc maxpc st1,
    pc <> pc' ->
    strong_protected_instr_spec internals m (st_code st1) f fid pc i minpc maxpc ->
    strong_protected_instr_spec internals (PTree.set pc' i' m) (st_code st1) f fid pc i minpc maxpc.
Proof.
  intros * NEQ SPEC.
  destruct i; simpl in *; cases; eauto.
  - intros M. rewrite PTree.gso in M; eauto.
  - intros M. rewrite PTree.gso in M; eauto.
  - intros M. rewrite PTree.gso in M; eauto.
Qed.

Lemma strong_protected_instr_spec_bounds : forall internals m f fid pc i minpc minpc' maxpc maxpc' st1,
    minpc' <= minpc ->
    maxpc <= maxpc' ->
    strong_protected_instr_spec internals m (st_code st1) f fid pc i minpc maxpc ->
    strong_protected_instr_spec internals m (st_code st1) f fid pc i minpc' maxpc'.
Proof.
  intros * LE1 LE2 SPEC.
  destruct i; simpl in *; cases; eauto.
  - intros M. specialize (SPEC M).
    destruct SPEC. esplit. eapply strong_call_spec_bounds; eauto.
  - intros M. specialize (SPEC M).
    eapply strong_return_spec_bounds; eauto.
Qed.

Lemma transf_protected_spec internals:
  forall id id' f f' pc i,
    harden_name id = Errors.OK id' ->
    transf_function_protected internals id f = Errors.OK f' ->
    (fn_code f) ! pc = Some i -> protected_instr_spec internals (fn_code f') f id' pc i.
Proof.
  intros * HARDEN TR FIND.
  unfold transf_function_protected in TR.
  destruct (bind _ _) as [[]|] eqn:BIND in TR; inv TR; simpl.
  repeat monadInv.
  apply harden_name'_spec in X as (HARDEN'&?); subst.
  rewrite HARDEN in HARDEN'; inv HARDEN'.
  apply set_entry_sig_spec in X3 as (_&?&?LT&?PRES); simpl in *; repeat monadInv.
  apply max_pc_function_sound in FIND as MAX1.
  assert (max_pc_function f < st_nextnode st0) as MAX2.
  { clear X1 X0. repeat monadInv. lia. }
  repeat rewrite PTree.gso; try extlia.
  assert ((st_code st0)!pc = Some i) as FIND'.
  { unfold insert_abort_blk', lift_state in *. inv X0. simpl. simpl_ptree_set; extlia. }
  assert (max_pc_function f < st_nextnode st0) as ?LT.
  { clear X0. inv INCR1. simpl in *. extlia. }
  assert (pc < st_nextnode st0) as ?LT by extlia.
  assert (max_pc_function f < st_nextnode st1) as ?LT.
  { clear X1. inv INCR3. simpl in *. extlia. }
  eapply ptree_mfold_rec2 with
    (P:=fun m st => strong_protected_instr_spec internals m (st_code st) f v pc i (Pos.succ (max_pc_function f)) (st_nextnode st))
  in X1; simpl in X1; auto.
  - eapply strong_protected_instr_spec_protected_instr_spec. all:cycle -1.
    eapply strong_protected_instr_spec_preserves with (st2:=mkstate (st_nextnode st3) _) in X1; simpl in X1. eapply X1.
    (* + clear X. inv INCR. inv INCR1. simpl in *. extlia. *)
    + constructor; simpl. extlia.
    + intros ? ?FIND; simpl.
      simpl_ptree_set; try extlia.
    + intros * PC ? ?FIND; simpl.
      simpl_ptree_set; try extlia.
    + auto.
  - intros * EQ SPEC. destruct i; simpl in *; cases; auto.
    1-3:now rewrite <- EQ.
  - destruct i; simpl in *; auto.
     + destruct s0; auto. destruct (internals!.q); auto.
       intros * EMP. rewrite PTree.gempty in EMP. inv EMP.
     + intros * EMP. rewrite PTree.gempty in EMP. inv EMP.
     + intros * EMP. rewrite PTree.gempty in EMP. inv EMP.
  - intros * ?INCR NONE FIND1 IMP TR.
    destruct (peq pc pc0); subst.
    + (* the PC we are interested in *)
      rewrite FIND in FIND1; inv FIND1.
      destruct i0; simpl in *; cases; repeat monadInv; auto.
      * (* call *)
        intros FIND2. rewrite PTree.gss in FIND2; inv FIND2.
        destruct st4, x. eapply transf_strong_call_spec in TR as (?&TR); eauto; [|lia].
        esplit. eapply strong_call_spec_bounds, H; simpl; [|lia]. extlia.
      * (* tail call *)
        inv TR.
      * (* return *)
        intros FIND2. rewrite PTree.gss in FIND2; inv FIND2.
        destruct st4, x. eapply transf_strong_return_spec in TR as (?&TR); eauto; [|lia].
        eapply strong_return_spec_bounds, H; simpl; [|lia]. extlia.
    + destruct st4, x. specialize (transf_instr_protected_preserves _ _ _ _ _ _ _ _ _ _ _ _ _ TR) as ?PRES.
      eapply strong_protected_instr_spec_bounds, strong_protected_instr_spec_preserves, strong_protected_instr_spec_set, IMP; simpl; auto.
      * clear TR. inv I. inv INCR. extlia.
      * intros * ?LT. apply PRES0; auto.
        clear TR. inv I. inv INCR. extlia.
      * intros * BOUNDS. eapply PRES0; try lia.
        apply max_pc_function_sound in FIND1. extlia.
Qed.
