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

Require Import Coqlib Maps List Integers Errors HashedSet.
Import ListNotations.
Require Import AST.
Require Import Op Registers.
Require Import RTL RTLtyping.
Require Import CFC. (* Because we use the state monad from CFC *)

Definition transf_sig sig :=
  mksignature (Tptr::Tint::sig_args sig) (sig_res sig) (sig_cc sig).

Definition mk_xor := Iop Oxor.

Definition mk_cond := Icond (Ccomp Cne).

Parameter ipcfc_pre: ident.
Parameter hash_entry_sig : qualident -> int.
Parameter hash_exit_sig : qualident -> int.

Definition harden_name qi := Errors.bind (prefix_qualident ipcfc_pre qi) (fun qi => OK (proj1_sig qi)).

Lemma harden_name_not_twice : forall qi1 qi2 qi3,
    harden_name qi1 = OK qi2 ->
    ~harden_name qi2 = OK qi3.
Proof.
  unfold harden_name.
  intros * HARD1 HARD2. monadInv HARD1. monadInv HARD2.
  eapply prefix_qualident_not_twice in EQ; eauto.
Qed.

Lemma harden_name_qualident_prefix : forall id id',
    harden_name id = Errors.OK id' ->
    ~qualident_not_prefix id' ipcfc_pre.
Proof.
  intros * HARD PREF.
  unfold harden_name in *. Errors.monadInv1 HARD.
  destruct x as [[](?&?)]; simpl in *; subst.
  unfold qualident_not_prefix in PREF; simpl in *. congruence.
Qed.

Lemma harden_name_inj : forall id1 id2 id',
    harden_name id1 = Errors.OK id' ->
    harden_name id2 = Errors.OK id' ->
    id1 = id2.
Proof.
  intros * HARD1 HARD2.
  unfold harden_name in *. Errors.monadInv1 HARD1. Errors.monadInv1 HARD2.
  destruct x as [[](?&?)], x0 as [[](?&?)]; simpl in *; subst. inv H0.
  destruct id1, id2; simpl in *; subst. f_equal. apply QualIdent.bounded_length_proofs_unicity.
Qed.

(* Combining error monad with CFC state monad *)

Definition mon (A: Type) : Type := forall (s: state), Errors.res (@res A s).

(** Operations on this monad. *)

Definition ret {A: Type} (x: A): mon A :=
  fun s => OK (R x s (sincr_refl s)).

Definition bind {A B: Type} (x: mon A) (f: A -> mon B): mon B :=
  fun s1 => match x s1 with
         | OK (R vx s2 I1) =>
             match f vx s2 with
             | OK (R vy s3 I2) => OK (R vy s3 (sincr_trans s1 s2 s3 I1 I2))
             | Error e => Error e
             end
         | Error e => Error e
         end.

Definition ptree_mfold {A: Type} (f: positive -> A -> mon unit) (t: PTree.t A): mon unit :=
    PTree.fold (fun m k v => bind m (fun _ => f k v)) t (ret tt).

Notation "'do' X <- A ; B" := (bind A (fun X => B))
   (at level 200, X ident, A at level 100, B at level 200).

(* Liftings *)

Definition lift_error {A} (k: Errors.res A) : mon A :=
  match k with
  | OK v => ret v
  | Error e => fun _ => Error e
  end.

Definition lift_state {A} (k: CFC.mon A) : mon A :=
  fun st => OK (k st).

Definition harden_name' f := lift_error (harden_name f).

Definition add_instr' i := lift_state (add_instr i).
Definition set_instr' pc i := lift_state (set_instr pc i).
Definition insert_abort_blk' := lift_state insert_abort_blk.

Section transfer_function.

Variable protected : QITree.t unit.
Variable fid : qualident.

(* Definition transf_ros (ros: reg + qualident) := *)
(*   match ros with *)
(*   | inl r => Errors.OK (inl r) *)
(*   | inr f => *)
(*       Errors.bind (harden_name f) (fun f => Errors.OK (inr f)) *)
(*   end. *)
(* Definition transf_ros' ros := lift_error (transf_ros ros). *)

Section transfer_instruction.

Variable fid' : qualident.
Variable gsr gsrv rts tmp1 tmp2 : reg.
Variable abort : node.

Definition set_entry_sig (id: qualident) (rd: reg) (pcnext: node) :=
  add_instr' (Iop (Ointconst (hash_entry_sig id)) [] rd pcnext).

Definition set_exit_sig (id: qualident) (rd: reg) (pcnext: node) :=
  add_instr' (Iop (Ointconst (hash_exit_sig id)) [] rd pcnext).

Definition transf_call pc sig id args r l :=
  do id' <- harden_name' id;
  do pcstore <- add_instr' (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv l);
  do pccheck <- add_instr' (mk_cond [tmp1; gsrv] abort pcstore (Some false));
  do pcxor2 <- add_instr' (mk_xor [tmp1; tmp2] tmp1 pccheck);
  do pcexit <- set_exit_sig id' tmp2 pcxor2;
  do pcload <- add_instr' (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr] tmp1 pcexit);
  let args' := gsr::tmp1::args in
  do pccall <- add_instr' (Icall (transf_sig sig) (inr id') args' r pcload);
  do pcxor1 <- add_instr' (mk_xor [gsrv; tmp1] tmp1 pccall);
  do pcentry <- set_entry_sig id' tmp1 pcxor1;
  set_instr' pc (Inop pcentry).

Definition transf_return pc o :=
  do pcret <- add_instr' (Ireturn o);
  do pcstore <- add_instr' (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] rts pcret);
  do pcxor2 <- add_instr' (mk_xor [tmp1; rts] rts pcstore);
  do pcexit <- set_exit_sig fid' tmp1 pcxor2;
  set_instr' pc (mk_xor [rts; gsrv] rts pcexit).

Definition transf_instr_prot (pc : node) (i : instruction) :=
  match i with
  (* | Iop (Oaddrsymbol x off) rs r next => *)
  (*     do x <- harden_name' x; *)
  (*     set_instr' pc (Iop (Oaddrsymbol x off) rs r next) *)
  | Icall sig (inr id) args r l =>
      match protected!.id with
      | Some _ => transf_call pc sig id args r l
      | _ => ret tt
      end
  | Itailcall _ _ _ => fun _ => Error (msg "IPCFC does not support tail calls")
  | Ireturn o => transf_return pc o
  | _ => ret tt
  end.

End transfer_instruction.

(* Transform the init_prot function *)
Section transfer_function_init_prot.

Definition init_gsr gsrv gsrp stacksize pcnext :=
  do pcgsr <- add_instr' (Iop (Oaddrstack stacksize) [] gsrp pcnext);
  do pcstore <- add_instr' (Istore Mint32 (Ainstack stacksize) [] gsrv pcgsr);
  add_instr' (Iop (Ointconst (hash_entry_sig fid)) [] gsrv pcstore).

(* Just call the transformed function and return the result *)
Definition transf_function_init_prot (f : function) : Errors.res function :=
  let initstate := mkstate (Pos.succ (Pos.max (max_pc_function f) (fn_entrypoint f))) (fn_code f) in
  let maxr := max_reg_function f in
  let gsr := Pos.succ maxr in
  let gsrv := Pos.succ gsr in
  let rts := Pos.succ gsrv in
  let tmp1 := Pos.succ rts in
  let tmp2 := Pos.succ tmp1 in
  let oret := match sig_res (fn_sig f) with Tvoid => None | _ => Some tmp2 end in
  match
    (do abort <- insert_abort_blk';
     do pcgsr <- init_gsr gsrv gsr Ptrofs.zero (fn_entrypoint f);
     do pcret <- add_instr' (Ireturn oret);
     do dco <- transf_call gsr gsrv rts tmp1 abort
                (fn_entrypoint f) (fn_sig f) fid
                (fn_params f) tmp2 pcret;
     ret pcgsr) initstate
  with
  | OK (R entry st _) => OK (mkfunction (fn_sig f) (fn_params f) (Memdata.size_chunk Mint32) st.(st_code) entry (fn_attr f))
  | Error e => Error e
  end.

End transfer_function_init_prot.

(* Transform the protected of the function *)
Section transfer_function_prot.

Definition transf_function_prot (f : function) : Errors.res function :=
  let initstate := mkstate (Pos.succ (max_pc_function f)) (fn_code f) in
  let maxr := max_reg_function f in
  let gsr := Pos.succ maxr in
  let gsrv := Pos.succ gsr in
  let rts := Pos.succ gsrv in
  let tmp1 := Pos.succ rts in
  let tmp2 := Pos.succ tmp1 in
  match
    (do fid'   <- harden_name' fid;
     do abort  <- insert_abort_blk';
     do dco    <- ptree_mfold (fun pc i => transf_instr_prot fid' gsr gsrv rts tmp1 tmp2 abort pc i) (fn_code f);
     do pccheck<- add_instr' (mk_cond [gsrv; tmp1] abort (fn_entrypoint f) (Some false));
     do pcsig  <- set_entry_sig fid' tmp1 pccheck;
     do pcstore<- add_instr' (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv pcsig);
     do pcxor  <- add_instr' (mk_xor [gsrv; rts] gsrv pcstore);
     do pcload <- add_instr' (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv pcxor);
     ret pcload) initstate
  with
  | OK (R entry st _) => OK (mkfunction (transf_sig (fn_sig f)) (gsr::rts::fn_params f) (fn_stacksize f) st.(st_code) entry (fn_attr f))
  | Error e => Error e
  end.

End transfer_function_prot.

End transfer_function.

(** Protected each function into two instances.
    The init_prot is transformed by [transf1], the protected by [transf2].
    Both transformation function take as input the renaming environment. *)

Open Scope error_monad_scope.

(* TODO move *)
Definition check_norepet (ids : list qualident) :=
  (fix aux l t :=
     match l with
     | [] => OK tt
     | hd::tl => match QITree.get hd t with
               | Some _ => Error (MSG "Duplicate qualident " :: errcode_of_qualident hd)
               | None => aux tl (QITree.set hd tt t)
               end
     end) ids QITree.empty.

Lemma check_norepet_spec : forall ids,
    check_norepet ids = OK tt ->
    list_norepet ids.
Proof.
  unfold check_norepet. intros * CHECK.
  assert (list_norepet ids /\ forall x v, QITree.get x (@QITree.empty unit) = Some v -> ~In x ids) as (?&_); auto.
  revert CHECK.
  generalize (@QITree.empty unit) as acc.
  induction ids; intros ? CHECK.
  - split; [constructor|].
    intros * ACC IN. inv IN.
  - destruct (QITree.get a acc) eqn:GET; [congruence|].
    specialize (IHids _ CHECK) as (ND&NIN).
    split; [constructor; auto|].
    + specialize (NIN a). rewrite QITree.gsspec in NIN.
      destruct (QITree.elt_eq _ _); try congruence; eauto.
    + intros ?? GET' [|IN]; subst; [congruence|].
      specialize (NIN x). rewrite QITree.gsspec in NIN.
      destruct (QITree.elt_eq _ _); try congruence; eauto.
      eapply NIN; eauto.
Qed.

(** Indicates which functions to protect; currently all except the private ones *)
Definition protected (p: RTL.program) :=
  let public := QITree_Properties.of_list (List.map (fun x => (x, tt)) (prog_public p)) in
  QITree_Properties.of_list
    (map_filter (fun '(qi, gd) =>
                   match gd with
                   | Gfun (Internal _) =>
                       match (public!.qi) with Some _ => Some (qi, tt) | _ => None end
                   | _ => None
                   end) (prog_defs p)).

Definition transf_program (p: program) :=
  let defs := prog_defs p in
  let defids := List.map fst defs in
  let prot := protected p in
  do tt <- Errors.mmap (fun id =>
                         if qualident_eq_prefix id ipcfc_pre
                         then Error (MSG "Bad qualident " :: errcode_of_qualident id ++ msg " before ipcfc.")
                         else OK tt) defids;
  let defm := prog_defmap p in
  do tt <- Errors.mmap (fun id =>
                         match defm!.id with
                         | Some _ => OK tt
                         | None => Error (errcode_of_qualident id ++ msg " is marked public but not declared.")
                         end) (prog_public p);
  do tt <- check_norepet defids;
  do tt <- type_program p;
  do defs <- Errors.mmap (fun '(id, d) =>
                           match d, prot!.id with
                           | Gfun (Internal f), Some _ =>
                               do id' <- harden_name id;
                               do f1 <- transf_function_init_prot id f;
                               do f2 <- transf_function_prot prot id f;
                               OK (id, Gfun (Internal f1), Some (id', Gfun (Internal f2)))
                           | _, _ => OK ((id, d), None)
                           end) defs;
  let defs := List.map fst defs ++ map_filter snd defs in
  OK (mkprogram defs (prog_public p) (prog_main p)).
