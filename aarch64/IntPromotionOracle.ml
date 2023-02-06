(** Oracle to promote integers into long (RISC-V only) *)

open BTL_Invariants
open Registers

let int_promotion_oracle (btl : BTL.code) (entry : RTL.node) (params : reg list)
  : BTL.code * gluemap =
  failwith "not implemented"
