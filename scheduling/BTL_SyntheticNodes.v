Require Import AST Maps RTL OptionMonad.
Require Import Registers BTL BTL_Invariants.
Require Import Errors.

Definition ren_map_t: Type := PTree.t (node * option (node)).

(** External oracle *)
Axiom ren_synth_nodes: BTL.function -> (inst_info * block_info * ren_map_t).

Extract Constant ren_synth_nodes => "BTL_SyntheticNodesaux.btl_ren_synth_nodes".

Local Open Scope error_monad_scope.

Definition verify_successor (ren_map: ren_map_t) s :=
  match ren_map ! s with
  | Some _ => OK tt
  | None => Error (msg "BTL_SyntheticNodes.verify_successor: ren_map is empty")
  end.

Definition verify_successor_list (ren_map: ren_map_t) l :=
  match l with
  | s :: l => verify_successor ren_map s
  | nil => OK tt
  end.

Definition extract_successor (ren_map: ren_map_t) pc :=
  match ren_map ! pc with
  | Some (n, None) | Some (_, Some n) => OK n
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
  let ibf' := mk_ibinfo ib (input_regs ibf) (binfo ibf) in
  OK (PTree.set pc ibf' cfg).

Definition build_synth_nodes_block def_iinfo def_binfo
  (ren_map: ren_map_t) cfg ibf n on :=
  match cfg!n with
  | None =>
      match on with
      | Some synth_node_succ =>
          match cfg!synth_node_succ with
          | None =>
              let ib_s := Bseq (Bnop None) (BF (Bgoto synth_node_succ) def_iinfo) in
              let ibf_s := mk_ibinfo ib_s Regset.empty def_binfo in
              let cfg_s := PTree.set n ibf_s cfg in
              (*assertion (negb (Pos.eqb n synth_node_succ));*)
              rename_block_in_tree ren_map cfg_s ibf synth_node_succ
          | Some _ => Error (msg "build_synth_nodes_block: naming conflict 1")
          end
      | None =>
          rename_block_in_tree ren_map cfg ibf n
      end
  | Some _ => Error (msg "build_synth_nodes_block: naming conflict 2")
  end.

Fixpoint build_synth_nodes_code_rec (l: list (node * (node * option (node))))
  def_iinfo def_binfo ren_map c tc :=
  match l with
  | nil => OK tc
  | (pc, (n, on)) :: l =>
      match c!pc with
      | Some ibf =>
          do tc <- build_synth_nodes_block def_iinfo def_binfo ren_map tc ibf n on;
          build_synth_nodes_code_rec l def_iinfo def_binfo ren_map c tc
      | None => Error (msg "build_synth_node_code: entry")
      end
  end.

Definition build_synth_nodes_f def_iinfo def_binfo ren_map f :=
  (*do tc <- PTree.fold (fun tc ibf ren_or_nop => PTree.empty _) ren_map (PTree.empty iblock_info);*)
  do tc <- build_synth_nodes_code_rec (PTree.elements ren_map) def_iinfo def_binfo ren_map
    (fn_code f) (PTree.empty iblock_info);
  OK (BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f) (fn_gm f) (fn_info f)).

Definition transf_function (f: BTL.function) :=
  let (iibi, ren_map) := ren_synth_nodes f in
  let (def_iinfo, def_binfo) := iibi in
  build_synth_nodes_f def_iinfo def_binfo ren_map f.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef (fun f => transf_function f) f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
