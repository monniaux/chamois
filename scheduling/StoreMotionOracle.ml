open AST
open Op
open RTL
open! BTL
open BTLtypes
open BTL_Invariants
open Maps
open Registers
open Camlcoq
open BTLcommonaux
open PrintAST
open PrintOp
open PrintBTL
open Printf

(* maximum number of simultaneous candidates (i.e. size of the memory invariant) *)
let max_simult_cand = 16

type address = {
  a_chunk: memory_chunk;
  a_addr:  addressing;
  a_args:  reg list;
  a_aval:  ValueDomain.aval option;
}

let print_address pp a =
  fprintf pp "%s[%a%a]"
    (name_of_chunk a.a_chunk) (print_addressing reg) (a.a_addr, a.a_args)
    print_aaddr a.a_aval

type cand = {
  c_addr : address;
  c_aux  : reg;
}

let cand_eq c0 c1 = c0.c_addr = c1.c_addr

let store_cand c =
  let a = c.c_addr in
  Bstore (a.a_chunk, a.a_addr, a.a_args, c.c_aux, { (def_iinfo ()) with addr_aval = a.a_aval })

let store_list_before : cand list -> iblock -> iblock =
  List.fold_right (fun c ib -> Bseq (store_cand c, ib))

module St : sig
  type t
  type stores = cand list
  
  val empty : t
  
  val push : cand -> t -> stores * t
  
  (* Invalidate the candidates satisfying [sp], returns a list
     of store to be executed and the new state. *)
  val smash : (cand -> bool) -> t -> stores * t
  val smash_reg : reg -> t -> stores * t
  val smash_all : t -> stores * t
  
  type join_res =
    | Jdiff  of t
    | Jmerge of cand list
  val join : t -> t -> join_res

  val meminv : t -> BTL_Invariants.imem

  val print : out_channel -> t -> unit

end = struct
  (* list of delayed stores, from the latest to the oldest *)
  type t = cand list
  
  type stores = cand list

  let empty : t = []

  let rec remove_addr (a : address) = function
    | [] -> []
    | {c_addr; _} :: cs when c_addr = a -> cs
    | c :: cs -> c :: remove_addr a cs


  let rec split_at n (l : 'a list) : 'a list * 'a list =
    if n <= 0
    then ([], l)
    else match l with
         | [] -> [], []
         | x :: xs -> let xs0, xs1 = split_at (n-1) xs in
                      x :: xs0, xs1

  let limit_size (cs : t) : cand list * t =
    let cs0, cs1 = split_at max_simult_cand cs in
    List.rev cs1, cs0

  let push (c : cand) (cs : t) : cand list * t =
    limit_size (c :: remove_addr c.c_addr cs)

  let rec smash (sp : cand -> bool) : t -> cand list * t =
    function
    | [] -> [], []
    | (c :: _) as cs when sp c -> List.rev cs, []
    | c :: cs -> let (es, cs') = smash sp cs in
                 es, c :: cs'

  let smash_reg (r : reg) =
    smash (fun c -> List.exists (P.(=) r) c.c_addr.a_args)

  let smash_all (cs : t) : cand list * t =
    List.rev cs, []

  type join_res =
    | Jdiff  of t
    | Jmerge of cand list

  let join : t -> t -> join_res =
    let rec aux (pre : cand list) cs0 cs1 =
      match cs0, cs1 with
      | cs0, [] -> Jmerge (List.rev cs0)
      | c0 :: cs0, c1 :: cs1 when cand_eq c0 c1 ->
          aux (c1 :: pre) cs0 cs1
      | _, _ -> Jdiff (List.rev pre)
    in aux []

  let meminv : t -> BTL_Invariants.imem =
    List.rev_map (fun c ->
      let a = c.c_addr in
      Coq_mk_istore (a.a_chunk, a.a_addr, a.a_args,
        { store_num   = P.of_int 1 (* placeholder *);
          store_aaddr = a.a_aval }, c.c_aux))

  let print pp cs =
    print_list ~sep:(fun pp -> fprintf pp " ") (fun pp c -> fprintf pp "%d" (P.to_int c.c_aux))
      pp (List.rev cs)
end

let final_succ : BTL.final -> exit list = function
  | Bgoto s | Bcall (_, _, _, _, s) | Bbuiltin (_, _, _, s) -> [s]
  | Bjumptable (_, ls) -> ls
  | Btailcall _ | Breturn _ -> []

let final_smash : BTL.final -> bool = function
  | Bgoto _ | Bjumptable _ -> false
  | Bcall _ | Btailcall  _ | Bbuiltin _ | Breturn _ -> true

type ibtr1 = unit -> iblock
type ibtr0 = St.t option * ibtr1

type analyse_node = {
  mutable an_fwd : St.t  option;
  mutable an_tr1 : ibtr1 option;
}

type analyze_result = {
  aux_tbl : (address, reg) Hashtbl.t;
  an_nds  : analyse_node PTree.t;
}

(* Assumptions on the structure of the BTL code:
   - The successor blocks of a Bjumptable only have one predecessor
   - At least a branch of Bcond always leave the iblock
   - If the BTL code is composed of basic blocks with synthetic nodes
     (in which case the above conditions are satisfied), the target program will
     also satisfy this property.
 *)

let transfer (btl : BTL.coq_function) : BTL.code * BTL_Invariants.gluemap * analyze_result =
  let res = {
    aux_tbl = Hashtbl.create 32;
    an_nds  = PTree.map (fun _ _ -> {an_fwd = None; an_tr1 = None}) btl.fn_code;
  }
  in let get_an (n : node) = Option.get (PTree.get n res.an_nds)
  in let cand_of =
    let next_aux = ref (btl_max_reg btl.fn_code btl.fn_params + 1) in
    fun (a : address) : cand ->
    match Hashtbl.find_opt res.aux_tbl a with
    | Some aux -> {c_addr = a; c_aux = aux}
    | None -> let naux = !next_aux in
              next_aux := naux + 1;
              let aux  = P.of_int naux in
              Hashtbl.add res.aux_tbl a aux;
              {c_addr = a; c_aux = aux}
  in
  let wl : node list ref = ref [] in
  let add_state (nid : node) (s : St.t) : unit =
    let n = get_an nid in
    let set_state s' =
      n.an_fwd <- Some s';
      n.an_tr1 <- None;
      wl := nid :: !wl
    in
    match n.an_fwd with
    | None -> set_state s
    | Some s1 ->
        match St.join s s1 with
        | St.Jmerge str -> ()
        | St.Jdiff s' -> set_state s'
  in let state_merge (n : node) (s : St.t) =
    let n  = get_an n in
    let s1 = Option.get n.an_fwd in
    match St.join s s1 with
    | St.Jmerge str -> str
    | _ -> failwith "Jdiff"
  in
  let rec transfer_iblock (ib : iblock) (s : St.t) : ibtr0 =
    match ib with
    | BF (fin, _) ->
        let str, s' = if final_smash fin then St.smash_all s else ([], s) in
        let succ = final_succ fin in
        List.iter (fun n -> add_state n s') (final_succ fin);
        None,
        fun () ->
        let str' = match succ with
          | []   -> []
          | [n]  -> state_merge n s'
          | succ -> List.iter (fun n -> assert (state_merge n s' = [])) succ; []
        in
        store_list_before (str @ str') ib
    | Bnop _ ->
        Some s, fun () -> ib
    | Bop (_, _, dst, _) ->
        let str, s' = St.smash_reg dst s in
        Some s', fun () ->
        store_list_before str ib
    | Bload _ ->
        let (str, s') = St.smash_all s in
        Some s', fun () ->
        store_list_before str ib
    | Bstore (chk, addr, args, src, iinfo) ->
        let c = cand_of {
          a_chunk = chk;
          a_addr  = addr;
          a_args  = args;
          a_aval  = iinfo.addr_aval;
        } in
        let str, s' = St.push c s in
        Some s', fun () ->
        store_list_before str (Bop (Omove, [src], c.c_aux, def_iinfo ()))
  | Bseq (ib1, ib2) ->
      let s1, k1 = transfer_iblock ib1 s in
      begin match s1 with
      | None    -> None, fun () -> Bseq (k1 (), ib2)
      | Some s1 -> let s2, k2 = transfer_iblock ib2 s1 in
                   s2, fun () -> Bseq (k1 (), k2 ())
      end
  | Bcond (cond, args, ib1, ib2, iinfo) ->
      let s1, k1 = transfer_iblock ib1 s in
      let s2, k2 = transfer_iblock ib2 s in
      let s' = match s1, s2 with
        | None, s' | s', None -> s'
        | Some _, Some _ -> failwith "BTL Bcond shape"
      in s', fun () -> Bcond (cond, args, k1 (), k2 (), iinfo)
  in
  (* forward analysis *)
  add_state btl.fn_entrypoint St.empty;
  begin let rec iter () =
    match !wl with
    | [] -> ()
    | n :: wl' ->
        wl := wl';
        let an = get_an n in
        match an.an_tr1 with
        | Some _ -> iter () (* already updated *)
        | None ->
            an.an_tr1 <- Some (fun _ -> failwith "TMP");
            let s, k =
              transfer_iblock
                 (Option.get (PTree.get n btl.fn_code)).entry
                 (Option.get an.an_fwd)
            in assert (s = None);
            if an.an_tr1 <> None then an.an_tr1 <- Some k;
            iter ()
  in iter () end;
  (* apply the code transformation *)
  let trg = PTree.map (fun n ib ->
      let an = get_an n in
      let tr = Option.get an.an_tr1 in (* TODO: handle unreachable blocks *)
      { ib with entry = tr () }
    ) btl.fn_code
  in
  (* compute the liveness gluemap and the memory invariants *)
  let gm = PTree.map (fun n ib ->
      let an = get_an n in
      {
        history = csi_empty;
        glue    = {
          aseq    = [];
          outputs = ib.binfo.input_regs;
        };
        meminv  = St.meminv (Option.get an.an_fwd);
      }
    ) btl.fn_code
  in
  trg, gm, res

let print_analysis pp ((btl, an) : BTL.code * analyze_result) =
  PrintGV.(
    graph pp
      (fun pp (ibnum, ib) -> node pp ibnum (fun pp () ->
        node_text pp (fun pp ->
          let an = Option.get (PTree.get ibnum an.an_nds) in
          begin match an.an_fwd with
          | Some s -> fprintf pp "<tr><td>[%a]</td></tr>\n" St.print s
          | None   -> fprintf pp "<tr><td>NONE</td></tr>\n"
          end;
          fprintf pp "<hr/>\n"
        ) (ibnum, ib)))
      (fun pp ->
        fprintf pp "key [ label=<\n";
        let ks = List.map (fun (a, r) -> a, P.to_int r) (List.of_seq (Hashtbl.to_seq an.aux_tbl)) in
        let ks = List.sort (fun (_, r0) (_, r1) -> Int.compare r0 r1) ks in
        List.iter (fun (a, r) ->
          fprintf pp "%d: %a<br align=\"left\"/>\n"
            r print_address a)
          ks;
        fprintf pp "> ]\n")
  ) btl
