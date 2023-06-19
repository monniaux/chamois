Require Import Coqlib Wfsimpl Maps Errors Integers Values.
Require Import AST Linking Globalenvs.
Require Import Op Registers RTL.
Require Compopts.

Definition canary_needed (f : function) : bool :=
  zle 0 f.(fn_stacksize) &&
  Compopts.stack_protector tt &&
      (Compopts.stack_protector_all tt ||
         zlt 0 f.(fn_stacksize)).

Definition canary_size (f : function) :=
  if canary_needed f
  then if Archi.canary64 then 8 else 4
  else 0.

Definition transf_function (f : function) : function :=
  {| fn_sig := f.(fn_sig);
     fn_params := f.(fn_params);
     fn_code := f.(fn_code);
     fn_stacksize := f.(fn_stacksize) + (canary_size f);
     fn_entrypoint := f.(fn_entrypoint) |}.

Definition transf_fundef (fd: fundef) : fundef :=
  transf_fundef transf_function fd.

Definition transf_program (p: program) : program :=
  transform_program transf_fundef p.
