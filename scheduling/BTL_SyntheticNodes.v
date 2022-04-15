Require Import AST Maps RTL OptionMonad.
Require Import Registers BTL BTL_Invariants.
Require Import Coqlib Errors.

(** A BTL passe to insert synthetic nodes (empty blocks) before any node having more than
   one predecessor. The verifier also feature renaming.

   The oracle is supposed to return a renaming mapping of the form:
   <src block id> |-> (<tgt block id>, <opt id if a synthetic node must be inserted>)
   for instance, for a source node
      x: my_block
   if ren_map (x) -> (y, None) then we build
      y: my_block
   else if ren_map (x) -> (y, Some z)
      y: nop; goto z (the synthetic node takes the original block position modulo renaming)
      z: my_block (the original block takes the position returned in the required second argument
         from the renaming map)
*)

Definition ren_map_t: Type := PTree.t (node * option (node)).

(** External oracles

    rem: in order to field the ghostfields for oracles correctly, we need to insert a
    **new** instance of each record when we build a new block or a new instruction.
    Thus, we embedded the constructors for defaults ghostfields as oracles.
*)
Axiom ren_synth_nodes: BTL.function -> ren_map_t.
Axiom new_def_iinfo: unit -> inst_info.
Axiom new_def_binfo: unit -> block_info.

Extract Constant ren_synth_nodes => "BTL_SyntheticNodesaux.btl_ren_synth_nodes".
Extract Constant new_def_iinfo => "BTLcommonaux.def_iinfo".
Extract Constant new_def_binfo => "BTLcommonaux.def_binfo".

Local Open Scope error_monad_scope.

Definition extract_successor (ren_map: ren_map_t) pc :=
  match ren_map ! pc with
  | Some (n, _) => OK n
  | None => Error (msg "BTL_SyntheticNodes.extract_successor: no successor in ren_map")
  end.

Fixpoint extract_successor_list (ren_map: ren_map_t) lpc :=
  match lpc with
  | nil => OK nil
  | pc :: lpc =>
      do pc <- extract_successor ren_map pc;
      do lpc <- extract_successor_list ren_map lpc;
      OK (pc :: lpc)
  end.

Definition change_final_successors ren_map fin :=
  match fin with
  | Bgoto s =>
      do new_s <- extract_successor ren_map s;
      OK (Bgoto new_s)
  | Bbuiltin ef bargs bdst s =>
      do new_s <- extract_successor ren_map s;
      OK (Bbuiltin ef bargs bdst new_s)
  | Bcall sign rid args dst s =>
      do new_s <- extract_successor ren_map s;
      OK (Bcall sign rid args dst new_s)
  | Bjumptable args tbl =>
      do tbl' <- extract_successor_list ren_map tbl;
      OK (Bjumptable args tbl')
  | _ => OK fin
  end.

Fixpoint change_ib_successors ren_map ib :=
  match ib with
  | BF fin iinfo =>
      do fin <- change_final_successors ren_map fin;
      OK (BF fin iinfo)
  | Bseq ib1 ib2 =>
      do ib1 <- change_ib_successors ren_map ib1;
      do ib2 <- change_ib_successors ren_map ib2;
      OK (Bseq ib1 ib2)
  | Bcond cond args ib1 ib2 iinfo =>
      do ib1 <- change_ib_successors ren_map ib1;
      do ib2 <- change_ib_successors ren_map ib2;
      OK (Bcond cond args ib1 ib2 iinfo)
  | _ => OK ib
  end.

Definition rename_block_in_tree (ren_map: ren_map_t) cfg ibf pc :=
  do ib <- change_ib_successors ren_map (entry ibf);
  let ibf' := mk_ibinfo ib (binfo ibf) in
  OK (PTree.set pc ibf' cfg).

Definition build_synth_nodes_block (ren_map: ren_map_t) cfg ibf n on :=
  match cfg!n with
  | None =>
      match on with
      | Some synth_node_succ =>
          match cfg!synth_node_succ with
          | None =>
              let ib_s := Bseq (Bnop (Some (new_def_iinfo())))
                (BF (Bgoto synth_node_succ) (new_def_iinfo())) in
              let ibf_s := mk_ibinfo ib_s (new_def_binfo()) in
              let cfg_s := PTree.set n ibf_s cfg in
              assertion (negb (Pos.eqb n synth_node_succ));
              rename_block_in_tree ren_map cfg_s ibf synth_node_succ
          | Some _ => Error (msg "build_synth_nodes_block: naming conflict 1")
          end
      | None =>
          rename_block_in_tree ren_map cfg ibf n
      end
  | Some _ => Error (msg "build_synth_nodes_block: naming conflict 2")
  end.

Fixpoint build_synth_nodes_code (l: list (node * (node * option (node)))) ren_map c tc :=
  match l with
  | nil => OK tc
  | (pc, (n, on)) :: l =>
      match c!pc with
      | Some ibf =>
          do tc <- build_synth_nodes_block ren_map tc ibf n on;
          build_synth_nodes_code l ren_map c tc
      | None => Error (msg "build_synth_node_code: entry")
      end
  end.

Definition verify_entrypoint (ren_map: ren_map_t) entry :=
  match ren_map ! entry with
  | Some (pc, None) =>
      if Pos.eq_dec entry pc then OK tt
      else Error (msg "BTL_SyntheticNodes.verify_entrypoint: invalid entrypoint 1")
  | _ => Error (msg "BTL_SyntheticNodes.verify_entrypoint: invalid entrypoint 2")
  end.

Definition build_synth_nodes_f ren_map f :=
  do _ <- verify_entrypoint ren_map f.(fn_entrypoint);
  do tc <- build_synth_nodes_code (PTree.elements ren_map) ren_map
    (fn_code f) (PTree.empty iblock_info);
  OK (BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f) (fn_gm f) (fn_info f)).

Inductive match_renamed_succs ren_map: iblock -> iblock -> Prop :=
  | match_renamed_nop oiinfo
      :match_renamed_succs ren_map (Bnop oiinfo) (Bnop oiinfo)
  | match_renamed_op op args dst iinfo
      :match_renamed_succs ren_map (Bop op args dst iinfo) (Bop op args dst iinfo)
  | match_renamed_load trap chk addr args dst iinfo
      :match_renamed_succs ren_map
        (Bload trap chk addr args dst iinfo) (Bload trap chk addr args dst iinfo)
  | match_renamed_store chk addr args src iinfo
      :match_renamed_succs ren_map
        (Bstore chk addr args src iinfo) (Bstore chk addr args src iinfo)
  | match_renamed_seq ib1 ib2 ib1' ib2'
      (MR1: match_renamed_succs ren_map ib1 ib1')
      (MR2: match_renamed_succs ren_map ib2 ib2')
      :match_renamed_succs ren_map (Bseq ib1 ib2) (Bseq ib1' ib2')
  | match_renamed_cond cond args ib1 ib2 ib1' ib2' iinfo
      (MR1: match_renamed_succs ren_map ib1 ib1')
      (MR2: match_renamed_succs ren_map ib2 ib2')
      :match_renamed_succs ren_map
        (Bcond cond args ib1 ib2 iinfo) (Bcond cond args ib1' ib2' iinfo)
  | match_renamed_final fin fin' iinfo iinfo'
      (CFIN: change_final_successors ren_map fin = OK fin')
      :match_renamed_succs ren_map (BF fin iinfo) (BF fin' iinfo')
  .

Inductive match_iblock ren_map (cfg': code) ib1 ib2: option node -> Prop :=
  | mib_rename
      (MR: match_renamed_succs ren_map ib1 ib2)
      :match_iblock ren_map cfg' ib1 ib2 None
  | mib_synth_node n' iinfo1 iinfo2
      (MR: exists ibf3, cfg' ! n' = Some ibf3
             /\ match_renamed_succs ren_map ib1 (entry ibf3))
      (SYNTH: ib2 = Bseq (Bnop (Some iinfo1)) (BF (Bgoto n') iinfo2))
      :match_iblock ren_map cfg' ib1 ib2 (Some n')
  .

Definition match_cfg ren_map f f' :=
  forall pc n on ibf1, ren_map ! pc = Some (n, on) ->
  (fn_code f) ! pc = Some ibf1 ->
  exists ibf2,
    (fn_code f') ! n = Some ibf2
    /\ match_iblock ren_map (fn_code f') (entry ibf1) (entry ibf2) on.

Record match_function ren_map f f': Prop := {
  ren_map_correct: match_cfg ren_map f f';
  ren_map_entrypoint: ren_map!(fn_entrypoint f) = Some (fn_entrypoint f', None);
  preserv_fnsig: fn_sig f = fn_sig f';
  preserv_fnparams: fn_params f = fn_params f';
  preserv_fnstacksize: fn_stacksize f = fn_stacksize f'
}.

Lemma verify_entrypoint_correct ren_map entry x
  (VER: verify_entrypoint ren_map entry = OK x)
  :ren_map ! entry = Some (entry, None).
Proof.
  revert VER; unfold verify_entrypoint; repeat autodestruct.
  intros; subst; reflexivity.
Qed.

Lemma change_ib_successors_correct ibf1: forall ren_map ib
  (CHG: change_ib_successors ren_map (entry ibf1) = OK ib),
   match_renamed_succs ren_map (entry ibf1) ib.
Proof.
  induction (entry ibf1); simpl; intros; monadInv CHG;
  try (econstructor; fail).
  2,3:
    econstructor; [ exploit IHi1 | exploit IHi2 ]; eauto;
    intros (ibf2 & IBEQ & MR); inv IBEQ; auto.
  destruct fi; monadInv EQ; repeat constructor.
  1-3:
    revert EQ0; simpl; unfold extract_successor;
    repeat autodestruct; intros; subst; monadInv EQ1; simpl; auto.
  induction tbl; simpl in *; monadInv EQ0; auto.
  rewrite EQ, EQ0; simpl; auto.
Qed.

Lemma build_synth_nodes_block_correct ren_map acc_c tc ibf1 n on
  (BUILD: build_synth_nodes_block ren_map acc_c ibf1 n on = OK tc)
  :exists ibf2,
    tc ! n = Some ibf2 /\ match_iblock ren_map tc (entry ibf1) (entry ibf2) on.
Proof.
  revert BUILD; unfold build_synth_nodes_block; repeat autodestruct;
  intros; monadInv BUILD.
  - assert (n <> p) by (symmetry in EQ; apply Bool.negb_sym in EQ;
      simpl in EQ; rewrite Pos.eqb_neq in EQ; auto).
    rewrite PTree.gso; auto; rewrite PTree.gss.
    eexists; split; eauto. econstructor; simpl; eauto.
    rewrite PTree.gss. eexists; split; eauto; simpl.
    eapply change_ib_successors_correct; eauto.
  - rewrite PTree.gss. eexists; split; eauto. econstructor; simpl.
    eapply change_ib_successors_correct; eauto.
Qed.

Lemma build_synth_nodes_block_safe n_any n on_any on
  ibf_any ibf1 ibf2 acc_c tc ren_map
  (ACC: acc_c ! n = Some ibf2)
  (MIB: match_iblock ren_map acc_c (entry ibf1) (entry ibf2) on)
  (BUILD: build_synth_nodes_block ren_map acc_c ibf_any n_any on_any = OK tc)
  :tc ! n = Some ibf2
  /\ match_iblock ren_map tc (entry ibf1) (entry ibf2) on.
Proof.
  revert BUILD; unfold build_synth_nodes_block; repeat autodestruct;
  intros; monadInv BUILD.
  - assert (n <> p) by (intros CONTRA; rewrite CONTRA in ACC; congruence).
    assert (n <> n_any) by (intros CONTRA; rewrite CONTRA in ACC; congruence).
    rewrite !PTree.gso; auto; split; auto.
    inv MIB; econstructor; eauto. destruct MR as (ibf3 & ACC' & MR).
    assert (n' <> p) by (intros CONTRA; rewrite CONTRA in ACC'; congruence).
    assert (n' <> n_any) by (intros CONTRA; rewrite CONTRA in ACC'; congruence).
    rewrite !PTree.gso; auto. exists ibf3; split; auto.
  - assert (n <> n_any) by (intros CONTRA; rewrite CONTRA in ACC; congruence).
    rewrite PTree.gso; auto; split; auto.
    inv MIB; econstructor; eauto. destruct MR as (ibf3 & ACC' & MR).
    assert (n' <> n_any) by (intros CONTRA; rewrite CONTRA in ACC'; congruence).
    rewrite !PTree.gso; auto. exists ibf3; split; auto.
Qed.

Lemma build_synth_nodes_code_safe l:
  forall n on ibf1 ibf2 c acc_c tc ren_map
  (ACC: acc_c ! n = Some ibf2)
  (MIB: match_iblock ren_map acc_c (entry ibf1) (entry ibf2) on)
  (BUILD: build_synth_nodes_code l ren_map c acc_c = OK tc),
  tc ! n = Some ibf2 /\ match_iblock ren_map tc (entry ibf1) (entry ibf2) on.
Proof.
  induction l; simpl; intros.
  - monadInv BUILD; split; assumption.
  - revert BUILD; repeat autodestruct; intros; subst.
    monadInv BUILD. eapply build_synth_nodes_block_safe in EQ0; eauto.
    destruct EQ0 as (GETX & MIB'); eauto.
Qed.

Lemma build_synth_nodes_code_correct l:
  forall ren_map c acc_c tc pc n on ibf1
  (BUILD: build_synth_nodes_code l ren_map c acc_c = OK tc)
  (PC1: c ! pc = Some ibf1)
  (HIN: In (pc, (n, on)) l),
  exists ibf2,
    tc ! n = Some ibf2 /\ match_iblock ren_map tc (entry ibf1) (entry ibf2) on.
Proof.
  induction l; simpl; intros; try contradiction.
  destruct HIN as [HEQ|HIN]; subst.
  - rewrite PC1 in BUILD; monadInv BUILD.
    eapply build_synth_nodes_block_correct in EQ.
    destruct EQ as (ibf2 & GETX & MIB).
    eapply build_synth_nodes_code_safe in EQ0; eauto.
  - revert BUILD; repeat autodestruct; intros; subst.
    monadInv BUILD; eauto.
Qed.

Theorem build_synth_nodes_f_correct f f' ren_map
  (BUILD: build_synth_nodes_f ren_map f = OK f')
  :match_function ren_map f f'.
Proof.
  monadInv BUILD; econstructor; simpl; auto.
  - intros pc n on ibf1 RENM PC1; simpl.
    apply PTree.elements_correct in RENM.
    eapply build_synth_nodes_code_correct; eauto.
  - eapply verify_entrypoint_correct; eauto.
Qed.

Definition transf_function (f: BTL.function) :=
  let ren_map := ren_synth_nodes f in
  build_synth_nodes_f ren_map f.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef (fun f => transf_function f) f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
