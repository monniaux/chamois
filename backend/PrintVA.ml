open ValueDomain
open Printf

let print_ident oc id =
  output_string oc (Camlcoq.extern_atom id)

let print_aptr oc ap =
  match ap with
  | Pbot -> output_string oc "bot"
  | Gl(id, ofs) ->
     fprintf "%a[%Ld]" print_ident id (Camlcoq.camlint64_of_ptrofs ofs)

(*
type aptr =
| Pbot
| Gl of ident * Ptrofs.int
| Glo of ident
| Glob
| Stk of Ptrofs.int
| Stack
| Nonstack
| Ptop
 *)
