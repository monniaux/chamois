Require Import Coqlib.
Require Import BTL.
Require Import BTL_XP_Monad.

Definition expanse (pc0: RTL.node) (ib: iblock_info): K (positive -> iblock_info) :=
  ret (fun _ => ib).
