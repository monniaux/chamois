Require Import AST Values.
Require Import Op.
Require Import BTL_SEtheory.
Require Import BTL_SEsimuref.

Import SvalNotations.

(** Rewriting a load *)

(* If we can prove that [x] and [y] are disjoints,
   then [load (store m x v) y = load m y] *)

(* TODO? sargs: [list_sval] vs [list sval] *)
Definition rewrite_load_base_offsets (sm: smem)
  (chunk: memory_chunk) (addr: addressing) (sargs : list_sval)
  : option sval
  := Some (fSload sm NOTRAP chunk addr sargs).

Lemma rewrite_load_base_offsets_correct
   (ctx : iblock_common_context) sm chunk addr sargs rew
   (RW: rewrite_load_base_offsets sm chunk addr sargs = Some rew):
   sval_equiv ctx rew (fSload sm NOTRAP chunk addr sargs).
Proof.
  injection RW as <-. reflexivity.
Qed.


Definition rewrite_load (RRULES: rrules_set) (sm: smem)
  (chunk: memory_chunk) (addr: addressing) (lsv: list_sval)
  : option sval
  := match RRULES with
  | RRschedule => rewrite_load_base_offsets sm chunk addr lsv
  | _ => None
  end.

Lemma rewrite_load_correct
   (ctx : iblock_common_context) (RRULES: rrules_set) sm chunk addr sargs rew
   (RW: rewrite_load RRULES sm chunk addr sargs = Some rew):
   sval_equiv ctx rew (fSload sm NOTRAP chunk addr sargs).
Proof.
  destruct RRULES; simpl in RW; try congruence.
  - (*Case RRschedule*)
    apply rewrite_load_base_offsets_correct.
    exact RW.
Qed.
