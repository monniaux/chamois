Require Import AST Maps RTL OptionMonad.
Require Import Registers BTL BTL_Invariants.
Require Import Errors.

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

Inductive extract_successor (ren_map: ren_map_t) pc : node -> Prop :=
  | extract_successor_rename n
      (RENM: ren_map ! pc = Some (n, None))
      :extract_successor ren_map pc n
  | extract_successor_synth_node n any
      (RENM: ren_map ! pc = Some (any, Some n))
      :extract_successor ren_map pc n
  .

Inductive extract_successor_list (ren_map: ren_map_t) : list node -> list node -> Prop :=
  | extract_successor_list_nil
      :extract_successor_list ren_map nil nil
  | extract_successor_list_cons pc n lpc ln
      (EXT: extract_successor ren_map pc n)
      (EXTL: extract_successor_list ren_map lpc ln)
      :extract_successor_list ren_map (pc :: lpc) (n :: ln).

Inductive change_final_successors ren_map: final -> final -> Prop :=
  | chg_fin_goto s n
      (EXT: extract_successor ren_map s n)
      :change_final_successors ren_map (Bgoto s) (Bgoto n)
  | chg_fin_builtin s n ef bargs bdst
      (EXT: extract_successor ren_map s n)
      :change_final_successors ren_map (Bbuiltin ef bargs bdst s) (Bbuiltin ef bargs bdst n)
  | chg_fin_call s n sign rid args dst
      (EXT: extract_successor ren_map s n)
      :change_final_successors ren_map (Bcall sign rid args dst s) (Bcall sign rid args dst n)
  | chg_fin_jumptable ls ln arg
      (EXT: extract_successor_list ren_map ls ln)
      :change_final_successors ren_map (Bjumptable arg ls) (Bjumptable arg ln)
  .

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
              OK (PTree.set synth_node_succ ibf cfg_s)
          | Some _ => Error (msg "build_synth_nodes_block: naming conflict 1")
          end
      | None =>
          (*rename_block_in_tree ren_map cfg ibf n*)
          OK (PTree.set n ibf cfg)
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
      (CFIN: change_final_successors ren_map fin fin')
      :match_renamed_succs ren_map (BF fin iinfo) (BF fin' iinfo')
  .

Inductive match_iblock ren_map (cfg': code) ib1 ib2: option node -> Prop :=
  | mib_rename
      (MR: match_renamed_succs ren_map ib1 ib2)
      :match_iblock ren_map cfg' ib1 ib2 None
  | mib_synth_node n' iinfo
      (MR: exists ibf3, cfg' ! n' = Some ibf3
             /\ match_renamed_succs ren_map ib1 (entry ibf3))
      (SYNTH: ib2 = Bseq (Bnop None) (BF (Bgoto n') iinfo))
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

Lemma build_synth_nodes_code_safe l: forall n ibf c acc_c tc ren_map
  (ACC: acc_c ! n = Some ibf)
  (VER: build_synth_nodes_code l ren_map c acc_c = OK tc),
  tc ! n = Some ibf.
Proof.
  induction l; simpl; intros.
  - monadInv VER; assumption.
  - revert VER; repeat autodestruct; intros; subst.
    monadInv VER; revert EQ0; unfold build_synth_nodes_block.
    repeat autodestruct; intros; subst.
    + monadInv EQ5.
      assert (n1 <> n) by (intros CONTRA; rewrite <- CONTRA in ACC; congruence).
      assert (n2 <> n) by (intros CONTRA; rewrite <- CONTRA in ACC; congruence).
      eapply IHl with (acc_c:=PTree.set n2 i (PTree.set n1
                              {| entry := Bseq (Bnop (Some (new_def_iinfo ())))
                                          (Bgoto n2 (new_def_iinfo ()));
                                 binfo := new_def_binfo () |} acc_c)); eauto.
      rewrite !PTree.gso; auto.
    + monadInv EQ5.
    + monadInv EQ3.
      assert (n1 <> n) by (intros CONTRA; rewrite <- CONTRA in ACC; congruence).
      eapply IHl with (acc_c:=PTree.set n1 i acc_c); eauto.
      rewrite PTree.gso; auto.
Qed.
(*
Lemma match_renamed_succs_refl ib: forall ren_map,
  match_renamed_succs ren_map ib ib.
Proof.
  induction ib; intros; constructor.
  - destruct fi.
    + constructor.
      constructor.

 *)
Lemma build_synth_nodes_code_correct l:
  forall ren_map c acc_c tc pc n on ibf1
  (VER: build_synth_nodes_code l ren_map c acc_c = OK tc)
  (*(RENM: ren_map ! pc = Some (n, on))*)
  (PC1: c ! pc = Some ibf1)
  (HIN: In (pc, (n, on)) l),
  exists ibf2,
    tc ! n = Some ibf2 /\ match_iblock ren_map tc (entry ibf1) (entry ibf2) on.
Proof.
  induction l; simpl; intros; try contradiction.
  destruct HIN as [HEQ|HIN]; subst.
  - rewrite PC1 in VER; monadInv VER.
    revert EQ; unfold build_synth_nodes_block;
    repeat autodestruct; intros; subst.
    + monadInv EQ4; simpl in *.
      set (nacc_c:=PTree.set n0 ibf1 (PTree.set n
           {| entry := Bseq (Bnop (Some (new_def_iinfo ())))
                       (Bgoto n0 (new_def_iinfo ()));
              binfo := new_def_binfo () |} acc_c)).
      assert (n0 <> n) by (symmetry in EQ; apply Bool.negb_sym in EQ;
        simpl in EQ; rewrite Pos.eqb_neq in EQ; auto).
      assert (SYNTH_NODE: nacc_c ! n = Some
                {| entry := Bseq (Bnop (Some (new_def_iinfo ())))
                            (Bgoto n0 (new_def_iinfo ()));
                   binfo := new_def_binfo () |})
      by (unfold nacc_c; rewrite PTree.gso; auto; rewrite PTree.gss; auto).
      exploit build_synth_nodes_code_safe; eauto.
      exists ({| entry := Bseq (Bnop (Some (new_def_iinfo ())))
                            (Bgoto n0 (new_def_iinfo ()));
                 binfo := new_def_binfo () |}).
      split; auto.
      assert (RENAMED_NODE: nacc_c ! n0 = Some ibf1)
      by (unfold nacc_c; rewrite PTree.gss; auto).
      exploit build_synth_nodes_code_safe; eauto.
      clear SYNTH_NODE RENAMED_NODE.
      econstructor.
      * exists ibf1; split; auto.

Admitted.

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
