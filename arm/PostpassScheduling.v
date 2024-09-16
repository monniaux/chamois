Require Import Errors AST.
Require Import Asmblock.

Local Open Scope error_monad_scope.

Definition transf_function (f: function) : res function :=
  OK f.

Definition transf_fundef (f: fundef) : res fundef :=
  transf_partial_fundef transf_function f.

Definition transf_program (p: program) : res program :=
  transform_partial_program transf_fundef p.
