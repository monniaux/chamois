Require Import Coqlib.

Local Open Scope Z_scope.

Inductive memcpy_typ: Set.

Definition Z_to_memcpy_typ (n: Z): option memcpy_typ := None.
