Require Import Values.

(** Pointer authentication *)
Inductive pointer_auth_key := KEY_A | KEY_B.
Axiom pointer_auth_encode :
  forall (ptr modifier : val) (key : pointer_auth_key), val.
Axiom pointer_auth_decode :
  forall (ptr modifier : val) (key : pointer_auth_key), val.
Axiom pointer_auth_idem:
  forall ptr modifier key,
    (pointer_auth_decode (pointer_auth_encode ptr modifier key) modifier key) =
      ptr.    
Axiom pointer_auth_encode_undef :
  forall (ptr modifier : val) (key : pointer_auth_key),
    pointer_auth_encode ptr modifier key = Vundef ->
    ptr = Vundef \/ modifier = Vundef.
