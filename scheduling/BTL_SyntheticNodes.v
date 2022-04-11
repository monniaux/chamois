Require Import AST Maps RTL OptionMonad.
Require Import Registers BTL BTL_Invariants.
Require Import Errors.

(** External oracle *)
Axiom ren_synth_nodes: BTL.function -> (inst_info * block_info * PTree.t (node * option (node))).

Extract Constant ren_synth_nodes => "BTL_SyntheticNodesaux.btl_ren_synth_nodes".

Local Open Scope error_monad_scope.

Definition build_synth_nodes_block iinfo binfo cfg ibf n on :=
  match on with
  | Some synth_node_succ =>
      let ib := Bseq (Bnop None) (BF (Bgoto synth_node_succ) iinfo) in
      let ibf := mk_ibinfo ib Regset.empty binfo in
      OK (PTree.set n ibf cfg)
  | None =>
      OK (PTree.set n ibf cfg)
  end.

Fixpoint build_synth_nodes_code_rec (l: list (node * (node * option (node)))) iinfo binfo c tc :=
  match l with
  | nil => OK tc
  | (pc, (n, on)) :: l' =>
      match c!pc with
      | Some ibf => do tc <- build_synth_nodes_block iinfo binfo tc ibf n on;
      build_synth_nodes_code_rec l' iinfo binfo c tc
      | None => Error (msg "build_synth_node_code: entry")
      end
  end.

Definition build_synth_nodes_f iinfo binfo ren_map f :=
  do tc <- build_synth_nodes_code_rec (PTree.elements ren_map) iinfo binfo
    (fn_code f) (PTree.empty iblock_info);
  OK (BTL.mkfunction (fn_sig f) (fn_params f) (fn_stacksize f) tc (fn_entrypoint f) (fn_gm f) (fn_info f)).

Definition transf_function (f: BTL.function) :=
  let (iibi, ren_map) := ren_synth_nodes f in
  let (iinfo, binfo) := iibi in
  build_synth_nodes_f iinfo binfo ren_map f.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef (fun f => transf_function f) f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
