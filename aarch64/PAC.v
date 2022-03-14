Require Import Values.
Require Import AST.

(** Pointer authentication *)
Axiom pointer_auth_encode :
  forall (ptr modifier : val), val.
Axiom pointer_auth_decode :
  forall (ptr modifier : val), val.
Axiom pointer_auth_idem:
  forall ptr modifier,
    (pointer_auth_decode (pointer_auth_encode ptr modifier) modifier) =
      ptr.    
Axiom pointer_auth_encode_undef :
  forall (ptr modifier : val),
    pointer_auth_encode ptr modifier = Vundef ->
    ptr = Vundef \/ modifier = Vundef.
Axiom pointer_auth_Tptr :
  forall (ptr modifier : val),
    Val.has_type ptr Tptr -> Val.has_type modifier Tptr ->
    Val.has_type (pointer_auth_encode ptr modifier) Tptr.
