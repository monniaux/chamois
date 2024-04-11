(* TODO: write comments *)

type mentions_element = Def | Arg | Live;;

val reference_counting : (BTL.iblock * Registers.Regset.t) array -> BTL.iblock option -> Registers.Regset.t -> 
                         RTLtyping.regenv ->
                         ((Registers.reg, int * int) Hashtbl.t * (Registers.reg * mentions_element) list array);;

val apply_schedule : BTL.iblock array -> BTL.iblock option -> int array -> BTL.iblock;;

val flatten_blk_basics : BTL.iblock_info -> BTL.iblock array * BTL.iblock option;;
