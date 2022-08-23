open ValueDomain
open Printf

let print_ident oc id =
  output_string oc (Camlcoq.extern_atom id);;

let print_aptr oc ap =
  match ap with
  | Pbot -> output_string oc "$bot"
  | Gl(id, ofs) ->
     fprintf oc "%a[%Ld]" print_ident id (Camlcoq.camlint64_of_ptrofs ofs)
  | Glo(id) ->
     fprintf oc "%a[?]" print_ident id
  | Glob ->
     output_string oc "$glob"
  | Stk(ofs) ->
     fprintf oc "$stack[%Ld]" (Camlcoq.camlint64_of_ptrofs ofs)
  | Stack ->
     output_string oc "$stack"
  | Nonstack ->
     output_string oc "$nonstack"
  | Ptop ->
     output_string oc "$top";;

let print_aval oc av =
  match av with
  | Vbot -> output_string oc "$bot"
  | I x -> fprintf oc "I%ld" (Camlcoq.camlint_of_coqint x)
  | L x -> fprintf oc "L%Ld" (Camlcoq.camlint64_of_coqint x)
  | F x -> fprintf oc "F%f" (Camlcoq.camlfloat_of_coqfloat x)
  | FS x -> fprintf oc "FS%f" (Camlcoq.camlfloat_of_coqfloat32 x)
  | Ptr p -> fprintf oc "Ptr(%a)" print_aptr p
  | Ifptr p -> fprintf oc "Ifptr(%a)" print_aptr p
  | Uns(p, n) -> fprintf oc "Uns(%a, %d)" print_aptr p (Camlcoq.Z.to_int n)
  | Sgn(p, n) -> fprintf oc "Sgn(%a, %d)" print_aptr p (Camlcoq.Z.to_int n)

(*
type aval =
| Vbot
| I of Int.int
| Uns of aptr * coq_Z
| Sgn of aptr * coq_Z
| L of Int64.int
| F of float
| FS of float32
| Ptr of aptr
| Ifptr of aptr
 *)
