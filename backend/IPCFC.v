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

Require Import Coqlib Maps List Integers HashedSet.
Import ListNotations.
Require Import AST.
Require Import Op Registers.
Require Import RTL RTLtyping.
Require Import CounterMeasures.
Require Import Errors.
Open Scope error_monad_scope.

Definition transf_sig sig :=
  mksignature (Tptr::Tint::sig_args sig) (sig_res sig) (sig_cc sig).

Parameter ipcfc_pre: ident.
Parameter hash_entry_sig : qualident -> int.
Parameter hash_exit_sig : qualident -> int.

Definition harden_name qi := bind (prefix_qualident ipcfc_pre qi) (fun qi => OK (proj1_sig qi)).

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
  unfold harden_name in *. monadInv1 HARD.
  destruct x as [[](?&?)]; simpl in *; subst.
  unfold qualident_not_prefix in PREF; simpl in *. congruence.
Qed.

Lemma harden_name_inj : forall id1 id2 id',
    harden_name id1 = Errors.OK id' ->
    harden_name id2 = Errors.OK id' ->
    id1 = id2.
Proof.
  intros * HARD1 HARD2.
  unfold harden_name in *. monadInv1 HARD1. monadInv1 HARD2.
  destruct x as [[](?&?)], x0 as [[](?&?)]; simpl in *; subst. inv H0.
  destruct id1, id2; simpl in *; subst. f_equal. apply QualIdent.bounded_length_proofs_unicity.
Qed.

Section transfer_function.

Variable protected : QITree.t unit.
Variable fid : qualident.

Section transfer_instruction.

Variable fid' : qualident.
Variable gsr gsrv rts tmp1 tmp2 : reg.
Variable abort : node.

Definition set_entry_sig {e} (id: qualident) (rd: reg) : _ -> seqinstr e :=
  Ssinstr (Iop (Ointconst (hash_entry_sig id)) [] rd).

Definition set_exit_sig {e} (id: qualident) (rd: reg) : _ -> seqinstr e :=
  Ssinstr (Iop (Ointconst (hash_exit_sig id)) [] rd).

Definition transf_call' {e} sig id args r : res (seqinstr e -> seqinstr e) :=
  do id' <- harden_name id;
  let args' := gsr::tmp1::args in
  OK (fun seq =>
        set_entry_sig id' tmp1;;
        Ssinstr (Iop Oxor [gsrv; tmp1] tmp1);;
        Ssinstr (Icall (transf_sig sig) (inr id') args' r);;
        Ssinstr (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr] tmp1);;
        set_exit_sig id' tmp2;;
        Ssinstr (Iop Oxor [tmp1; tmp2] tmp1);;
        Sscond2 (Ccomp Cne) [tmp1; gsrv] Secatch (Seinstr Inop) (Some false);;
        Ssinstr (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv);; seq).

Definition transf_call sig ros args r (_ : node) :=
  match ros with
  | inr id =>
      match protected!.id with
      | Some _ => do seq <- transf_call' sig id args r; OK (seq;; Seinstr Inop)
      | None => OK (Seinstr (Icall sig ros args r))
      end
  | _ => OK (Seinstr (Icall sig ros args r))
  end.

Definition transf_return o :=
  OK (Ssinstr (Iop Oxor [rts; gsrv] rts);;
      set_exit_sig fid' tmp1;;
      Ssinstr (Iop Oxor [tmp1; rts] rts);;
      Ssinstr (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] rts);;
      Sereturn (Ireturn o)).

End transfer_instruction.

(* Transform the init_prot function *)
Section transfer_function_init_prot.

Definition transf_init_prot f :=
  let maxr := max_reg_function f in
  let gsr := Pos.succ maxr in
  let gsrv := Pos.succ gsr in
  let rts := Pos.succ gsrv in
  let tmp1 := Pos.succ rts in
  let tmp2 := Pos.succ tmp1 in
  let oret := match sig_res (fn_sig f) with Tvoid => None | _ => Some tmp2 end in
  do call <- transf_call' gsr gsrv rts tmp1 (fn_sig f) fid (fn_params f) tmp2;
  OK (Ssinstr (Iop (Ointconst (hash_entry_sig fid)) [] gsrv);;
      Ssinstr (Istore Mint32 (Ainstack Ptrofs.zero) [] gsrv);;
      Ssinstr (Iop (Oaddrstack Ptrofs.zero) [] gsr);;
      call;;
      Sereturn (Ireturn oret)).

(* Just call the transformed function and return the result *)
Definition transf_function_init_prot (f : function) : Errors.res function :=
  let initstate := mkstate (Pos.succ (Pos.max (max_pc_function f) (fn_entrypoint f))) (fn_code f) in
  match transf_init_prot f with
  | OK seq =>
      let '(R _ st _) :=
        (CounterMeasures.bind add_abort_blk
           (fun abort => (CounterMeasures.bind (concretize_seq (fn_entrypoint f) seq CNoExit) (add_seq abort)))
        ) initstate in
      OK (mkfunction (fn_sig f) (fn_params f) (Memdata.size_chunk Mint32) st.(st_code) (fn_entrypoint f) (fn_attr f))
  | Error e => Error e
  end.

End transfer_function_init_prot.

(* Transform the protected of the function *)
Section transfer_function_prot.

Definition prot_prologue gsr gsrv rts tmp1 fid' :=
  Ssinstr (Iload TRAP Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv);;
  Ssinstr (Iop Oxor [gsrv; rts] gsrv);;
  Ssinstr (Istore Mint32 (Aindexed Ptrofs.zero) [gsr] gsrv);;
  set_entry_sig fid' tmp1;;
  Sscond2 (Ccomp Cne) [gsrv; tmp1] Secatch (Seinstr Inop) (Some false);;
  Seinstr Inop.

Definition transf_function_prot (f : function) : Errors.res function :=
  let initstate := mkstate (Pos.succ (max_pc_function f)) (fn_code f) in
  let maxr := max_reg_function f in
  let gsr := Pos.succ maxr in
  let gsrv := Pos.succ gsr in
  let rts := Pos.succ gsrv in
  let tmp1 := Pos.succ rts in
  let tmp2 := Pos.succ tmp1 in
  match
      (do fid' <- harden_name fid;
       transf_partial_function
         (prot_prologue gsr gsrv rts tmp1 fid')
         transf_partial_nop_default transf_partial_op_default
         transf_partial_load_default transf_partial_store_default
         (transf_call gsr gsrv tmp1 tmp2)
         (fun _ _ _ => Errors.Error (msg "IPCFC: tail calls are not allowed"))
         transf_partial_builtin_default
         transf_partial_cond_default transf_partial_jumptable_default
         (transf_return fid' gsr gsrv rts tmp1)
         f)
  with
  | OK (code, entry) => OK (mkfunction (transf_sig (fn_sig f)) (gsr::rts::fn_params f) (fn_stacksize f) code entry (fn_attr f))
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
