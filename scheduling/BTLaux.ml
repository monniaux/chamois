open Registers

type inst_info = { mutable inumb : int; mutable pcond : bool option }

type block_info = {
  mutable bnumb : int;
  mutable visited : bool;
  mutable output_regs : Regset.t;
}
