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

let print_stats_opt = false
let write_stats_opt = false

type address = {
  a_chunk: memory_chunk;
  a_addr:  addressing;
  a_args:  reg list;
  a_aval:  ValueDomain.aval option;
}

let mk_address a_chunk a_addr a_args a_aval = { a_chunk; a_addr; a_args; a_aval }

let address_disjoint a0 a1 =
  match a0.a_aval, a1.a_aval with
  | Some av0, Some av1 ->
      ValueDomain.vdisjoint av0 (Memdata.size_chunk a0.a_chunk)
                            av1 (Memdata.size_chunk a1.a_chunk)
  | _ -> false

let print_address pp a =
  fprintf pp "%s[%a%a]"
    (name_of_chunk a.a_chunk) (print_addressing reg) (a.a_addr, a.a_args)
    print_aaddr a.a_aval

type cand = {
  c_addr : address;
  c_aux  : reg;
}

let cand_eq c0 c1 = c0.c_addr = c1.c_addr

let cand_dep_reg (r : reg) (c : cand) =
  List.exists (P.(=) r) c.c_addr.a_args

let store_cand c =
  let a = c.c_addr in
  Bstore (a.a_chunk, a.a_addr, a.a_args, c.c_aux, { (def_iinfo ()) with addr_aval = a.a_aval })

let store_list_before : cand list -> iblock -> iblock =
  List.fold_right (fun c ib -> Bseq (store_cand c, ib))

type ('a, 'b) join_res =
  | Jdiff  of 'a
  | Jmerge of 'b

module St : sig
  (* [t] represents an ordered set of delayed stores *)
  type t
  (* [s] represents an upward-closed subset of a [t]
     (i.e. such that any if a candidate [a] is in [s], any candidate [b] ordered after [a] is also in [s]) *)
  type s
  type stores = cand list
  
  val empty : t
  val empty_subset : t(*0*) -> s(*of 0*)

  val subset : t(*0*) -> s(*of 0*) -> t

  (* Transfer functions *)
  (* Their signatures are of the form:
        (s0 : t) -> {s1 : t & (s s1 -> s s0 * trg_info)}
     where the first arrow is the transfer function for the forward analysis and the second arrow
     is the transfer function for the backward analysis. *)

  (* Transfer function for a store: add a candidate after all the elements already present in the set.
     The first boolean indicates if it overrides a previous store (for statistics).
     The [stores] need to be added before the instruction.
     The second boolean is true if the store must be changed into a move. *)
  val push : cand -> t(*0*) -> t(*1*) * bool * (s(*of 1*) -> s(*of 0*) * stores * bool)
  
  (* Invalidate the candidates satisfying [sp]. *)
  type smash_t = t(*0*) -> t(*1*) * (s(*of 1*) -> s(*of 0*))
  val smash : (cand -> bool) -> smash_t
  val smash_reg : reg -> smash_t
  val smash_all : smash_t

  (* [t_join s0 s1] computes the intersection of [s0] and [s1]. Returns [Jmerge] if the result is [s1]. *)
  val t_join : t(*0*) -> t(*1*) -> (t(*1*), (s(*of 1*) -> s(*of 0*))) join_res

  (* [s_join s sb0 sb1] computes the union of [sb0] and [sb1]. Returns [Jmerge] if the result is [sb1]. *)
  val s_join : t(*0*) -> s(*of 0*) -> s(*of 0*) -> (s(*of 0*), stores) join_res

  val meminv : t -> BTL_Invariants.imem

  val print : out_channel -> t -> unit
  val print_subset : out_channel -> s -> unit

end = struct
  (* list of delayed stores, from the latest to the oldest *)
  type t = cand list
  (* An upward closed subset is a prefix of the list. We represent it by its length. *)
  type s = int
  
  type stores = cand list

  let empty : t = []
  let empty_subset (_ : t) : s = 0
  
  let rec split_at n (l : 'a list) : 'a list * 'a list =
    if n <= 0
    then ([], l)
    else match l with
         | [] -> [], []
         | x :: xs -> let xs0, xs1 = split_at (n-1) xs in
                      x :: xs0, xs1

  (* l[n0, n1[ *)
  let slice n0 n1 (l : 'a list) : 'a list =
    fst (split_at (n1 - n0) (snd (split_at n0 l)))
  
  let subset (l : t) (n : s) = fst (split_at n l)

  let remove_addr (a : address) (cs0 : t(*0*)) : t(*1*) * bool * (s(*of 1*) -> s(*of 0*) * stores) =
    let rec aux (cs : t) : t * int =
      match cs with
      | [] -> [], 0
      | {c_addr; _} :: cs when c_addr = a -> cs, 1
      | c :: cs -> let cs', n = aux cs in
                   c :: cs', if n > 0 then n + 1 else 0
    in
    let cs1, n = aux cs0 in
    cs1, (n > 0),
    fun n1 -> if n = 0 then n1, []
              else if n1 < n then n, List.rev (slice n1 (n-1) cs0)
              else n1 + 1, []

  let limit_size (cs : t(*0*)) : t(*1*) * (s(*of 1*) -> s(*of 0*)) =
    let cs0, cs1 = split_at max_simult_cand cs in
    cs0, fun n1 -> n1

  let push0 (c : cand) (cs0 : t(*0*)) : t(*1*) * (s(*of 1*) -> s(*of 0*) * bool) =
    c :: cs0, fun n1 -> if n1 = 0 then (0, false) else (n1 - 1, true)

  let push (c : cand) (cs0 : t) : t * bool * (s -> s * stores * bool) =
    let cs1, ov, f0 = remove_addr c.c_addr cs0  in
    let cs2, f1 = push0 c cs1                   in
    let cs3, f2 = limit_size cs2                in
    cs3, ov, fun n3 -> let n1, usd = f1 (f2 n3) in
                       let n0, str = f0 n1      in
                       (n0, str, usd)

  type smash_t = t(*0*) -> t(*1*) * (s(*of 1*) -> s(*of 0*))

  let smash (sp : cand -> bool) (cs0 : t) : t * (s -> s) =
    let rec aux (cs : t) : t =
      match cs with
      | []      -> []
      | c :: _  when sp c -> []
      | c :: cs -> let cs' = aux cs in c :: cs'
    in aux cs0, fun n1 -> n1

  let smash_reg (r : reg) : smash_t =
    smash (cand_dep_reg r)

  let smash_all : smash_t = fun _ ->
    [], (fun n1 -> assert (n1 = 0); 0)

  let t_join : t(*0*) -> t(*1*) -> (t, (s -> s)) join_res =
    let rec aux (pre : cand list) (cs0 : t) (cs1 : t) =
      match cs0, cs1 with
      | cs0, [] -> Jmerge (fun n1 -> n1)
      | c0 :: cs0, c1 :: cs1 when cand_eq c0 c1 ->
          aux (c1 :: pre) cs0 cs1
      | _, _ -> Jdiff (List.rev pre)
    in aux []

  let s_join (cs : t) (n0 : s) (n1 : s) : (s, stores) join_res =
    if n0 > n1 then Jdiff n0
    else Jmerge (List.rev (slice n0 n1 cs))

  let meminv : t -> BTL_Invariants.imem =
    List.rev_map (fun c ->
      let a = c.c_addr in
      Coq_mk_istore (a.a_chunk, a.a_addr, a.a_args,
        { store_num   = P.of_int 1 (* placeholder *);
          store_aaddr = a.a_aval }, c.c_aux))

  let print pp cs =
    print_list ~sep:(fun pp -> fprintf pp " ") (fun pp c -> fprintf pp "%d" (P.to_int c.c_aux))
      pp (List.rev cs)
  let print_subset pp n =
    fprintf pp "%d" n
end

let final_succ : BTL.final -> exit list = function
  | Bgoto s | Bcall (_, _, _, _, s) | Bbuiltin (_, _, _, s) -> [s]
  | Bjumptable (_, ls) -> ls
  | Btailcall _ | Breturn _ -> []

let final_smash : BTL.final -> bool = function
  | Bgoto _ | Bjumptable _ -> false
  | Bcall _ | Btailcall  _ | Bbuiltin _ | Breturn _ -> true

type analyze_stats = {
  mutable nb_stores   : int;
  mutable nb_override : int;
  mutable nb_moved    : int;
}

let init_stats () = { nb_stores = 0; nb_override = 0; nb_moved = 0 }
let print_stats pp st = fprintf pp "S:%d O:%d M:%d" st.nb_stores st.nb_override st.nb_moved
let write_stats pp st = fprintf pp "%d;%d;%d\n" st.nb_stores st.nb_override st.nb_moved

type ('a, 'b) bblock_exit =
  | BBcont of 'a
  | BBfin  of 'b

type  btr3 = unit -> St.t * iblock
type  btr2 = St.s -> btr3
type  btr1 = unit -> St.t * btr2
type  btr0 = St.t -> btr1
type ibtr3 = unit -> iblock
type ibtr2 = St.s -> St.s * ibtr3
type ibtr1 = unit -> ibtr2
type ibtr0 = St.t -> (St.t, St.t) bblock_exit * ibtr1

type analyse_node = {
  (* forward analysis: 'delayable' *)
  mutable an_fwd : St.t option; (* at the entry of the iblocks *)
  mutable an_tr1 : btr1 option;
  mutable an_fwd_exit : St.t option; (* at the exit  of the iblocks *)
  (* backward analysis: 'used' at the end of the iblocks *)
  mutable an_tr2 : btr2;
  mutable an_bwd : St.s option;
  (* generation of the target program and invariants *)
  mutable an_tr3 : btr3 option;
}

type analyze_result = {
  aux_tbl : (address, reg) Hashtbl.t;
  an_nds  : analyse_node PTree.t;
  stats   : analyze_stats;
}

(* The BTL code must be composed of basic blocks with synthetic nodes. *)
let transfer (btl : BTL.coq_function) : BTL.code * BTL_Invariants.gluemap * analyze_result =
  BTL_SyntheticNodes.compute_surrounding_blocks btl.fn_code btl.fn_entrypoint;
  let res = {
    aux_tbl = Hashtbl.create 32;
    an_nds  = PTree.map (fun _ _ -> {
                an_fwd = None;
                an_tr1 = None;
                an_fwd_exit = None;
                an_tr2 = (fun _ -> failwith "placeholder");
                an_bwd = None;
                an_tr3 = None;
              }) btl.fn_code;
    stats   = init_stats ();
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
  let rec iter (f : node -> unit) : unit =
    match !wl with
    | [] -> ()
    | n :: wl' -> wl := wl'; f n; iter f
  in
  let set_an_fwd (nid : node) (s : St.t) : unit =
    let n = get_an nid in
    n.an_fwd <- Some s;
    n.an_tr1 <- None;
    wl := nid :: !wl
  in let join_an_fwd (nid : node) (s : St.t) : (St.t * (St.s -> St.s)) option =
    match (get_an nid).an_fwd with
    | None    -> set_an_fwd nid s; None
    | Some s1 ->
        match St.t_join s s1 with
        | Jmerge f  -> Some (s1, f)
        | Jdiff s1' -> set_an_fwd nid s1'; None
  in
  let set_an_bwd (nid : node) (sb : St.s) : unit =
    let n = get_an nid in
    n.an_bwd <- Some sb;
    n.an_tr3 <- None;
    wl := nid :: !wl
  in let join_an_bwd (nid : node) (s : St.t) (sb : St.s) : (St.t * St.stores) option =
    let sb1 = Option.get (get_an nid).an_bwd in
    match St.s_join s sb sb1 with
    | Jmerge str  -> Some (St.subset s sb1, str)
    | Jdiff  sb1' -> set_an_bwd nid sb1'; None
  in
  let transfer_block : iblock_info -> btr0 =
  begin
    let transfer_join_out (out : node list) (s : St.t) : unit -> St.t * (St.s -> St.s) =
      match out with
      | []  -> fun () -> (s, fun sb -> sb)
      | [n] -> let f () = join_an_fwd n s in
               let _ = f () in
               fun () -> Option.get (f ())
      | out -> List.iter (fun n -> set_an_fwd n s) out;
               fun () -> (s, fun sb -> sb)
    in
    let transfer_join_in (inp : node list) (s : St.t) (sb : St.s) : unit -> St.t * St.stores =
      match inp with
      | []  -> assert (s = St.empty);
               fun () -> St.empty, []
      | [n] -> let f () = join_an_bwd n s sb in
               let _ = f () in
               fun () -> Option.get (f ())
      | inp -> List.iter (fun n -> set_an_bwd n sb) inp;
               fun () -> St.subset s sb, []
    in
    let rec transfer_iblock (ib : iblock) : ibtr0 =
      let transfer_final (sb_f : St.s -> St.s) : ibtr0 =
        fun s -> BBfin s, fun () sb1 -> (sb_f sb1, fun () -> ib)
      in
      fun s ->
      match ib with
      | BF (fin, _) when final_smash fin ->
          let s1, sb_f = St.smash_all s in
          transfer_final sb_f s1
      | BF (fin, _) ->
          transfer_final (fun sb -> sb) s
      | Bseq (Bcond (_, _, Bnop _, BF (Bgoto out0, _), _), BF (Bgoto out1, _))
      | Bseq (Bcond (_, _, BF (Bgoto out0, _), Bnop _, _), BF (Bgoto out1, _)) ->
          transfer_final (fun sb -> sb) s
      | Bnop _ ->
          BBcont s, fun () sb -> (sb, fun () -> ib)
      | Bop (_, _, dst, _) ->
          let s1, sb_f = St.smash_reg dst s in
          BBcont s1, fun () sb1 -> (sb_f sb1, fun () -> ib)
      | Bload (_, chk, addr, args, dst, iinfo) ->
          let a = mk_address chk addr args iinfo.addr_aval in
          let s1, sb_f = St.smash (fun c -> cand_dep_reg dst c || not (address_disjoint a c.c_addr)) s in
          BBcont s1, fun () sb1 -> (sb_f sb1, fun () -> ib)
      | Bstore (chk, addr, args, src, iinfo) ->
          let c = cand_of (mk_address chk addr args iinfo.addr_aval) in
          let s1, ov, sb_f = St.push c s in
          BBcont s1,
          fun () ->
          res.stats.nb_stores <- res.stats.nb_stores + 1;
          if ov then res.stats.nb_override <- res.stats.nb_override + 1;
          fun sb1 ->
          let (sb0, str, usd) = sb_f sb1 in
          (sb0, fun () ->
           store_list_before str (
             if usd
             then (res.stats.nb_moved <- res.stats.nb_moved + 1;
                   Bop (Omove, [src], c.c_aux, def_iinfo ()))
             else ib))
      | Bseq (ib1, ib2) ->
          let s1, k1 = transfer_iblock ib1 s in
          let s1 = match s1 with
                   | BBcont s1 -> s1
                   | BBfin  _  -> failwith "BTL basic block shape" in
          let s2, k2 = transfer_iblock ib2 s1 in
          s2, fun () ->
          let k1 = k1 () in let k2 = k2 () in
          fun sb2 ->
          let sb1, k2 = k2 sb2 in
          let sb0, k1 = k1 sb1 in
          (sb0, fun () -> Bseq (k1 (), k2 ()))
      | _ -> failwith "BTL basic block shape"
    in
    fun ib s0 ->
      let s1, k = transfer_iblock ib.entry s0 in
      let s1 = match s1 with
               | BBfin s1 -> s1
               | BBcont _ -> failwith "BTL basic clock shape" in
      let tr_out = transfer_join_out ib.binfo.successors s1 in
    fun () ->
      let k = k () in
      let s2, tr_out = tr_out () in
      (s2,
    fun sb2 ->
      let sb1 = tr_out sb2 in
      let sb0, k = k sb1 in
      let k0 = transfer_join_in ib.binfo.predecessors s0 sb0 in
    fun () ->
      let s0, str0 = k0 () in
      s0, store_list_before str0 (k ()))
  end (* transfer_block *)
  in
  (* Forward analysis *)
  set_an_fwd btl.fn_entrypoint St.empty;
  iter begin fun n ->
    let an = get_an n in
    match an.an_tr1 with
    | Some _ -> () (* already updated *)
    | None ->
        an.an_tr1 <- Some (fun _ -> failwith "placeholder");
        let k = transfer_block (Option.get (PTree.get n btl.fn_code))
                               (Option.get an.an_fwd)
        in if an.an_tr1 <> None then an.an_tr1 <- Some k
  end;
  (* Computation of the transfer functions for the backward analysis *)
  wl := List.map (fun (nid, an) ->
        (* An unreachable block would trigger an error here. *)
        let (s_exit, tr2) = Option.get an.an_tr1 () in
        an.an_fwd_exit <- Some s_exit;
        an.an_tr2      <- tr2;
        an.an_bwd      <- Some (St.empty_subset s_exit);
        nid)
      (PTree.elements res.an_nds);
  (* Backward analysis *)
  iter begin fun n ->
    let an = get_an n in
    match an.an_tr3 with
    | Some _ -> () (* already updated *)
    | None ->
        an.an_tr3 <- Some (fun _ -> failwith "placeholder");
        let k = an.an_tr2 (Option.get an.an_bwd)
        in if an.an_tr3 <> None then an.an_tr3 <- Some k
  end;
  (* Computation of the target code, liveness gluemap and memory invariants *)
  let trg_gm = PTree.map (fun n ib ->
      let an = get_an n in
      let s, trg = Option.get an.an_tr3 () in
      { ib with entry = trg },
      {
        history = csi_empty;
        glue    = {
          aseq    = [];
          outputs = ib.binfo.input_regs;
        };
        meminv  = St.meminv s;
      }
    ) btl.fn_code
  in
  if print_stats_opt then Printf.eprintf "Stats: %a\n" print_stats res.stats;
  if write_stats_opt
  then begin
    let out = open_out_gen [ Open_append; Open_creat; Open_text ] 0o666 "./store_motion_stats.csv" in
    write_stats out res.stats;
    close_out out
  end;
  BTL_SyntheticNodes.eliminate_synthetic_nodes (PTree.map (fun _ -> fst) trg_gm),
  PTree.map (fun _ -> snd) trg_gm, res

let print_analysis pp ((btl, an) : BTL.coq_function * analyze_result) =
  PrintGV.(
    graph pp
      (fun pp (ibnum, ib) -> node pp ibnum (fun pp () ->
        let an = Option.get (PTree.get ibnum an.an_nds) in
        node_text pp (fun pp ->
          begin match an.an_fwd with
          | Some s -> fprintf pp "<tr><td>[%a]</td></tr>\n" St.print s
          | None   -> fprintf pp "<tr><td>NONE</td></tr>\n"
          end;
          fprintf pp "<hr/>\n"
        ) (fun pp ->
          fprintf pp "<hr/>\n";
          match an.an_fwd_exit, an.an_bwd with
          | Some s, Some sb -> fprintf pp "<tr><td>[%a]</td></tr>\n" St.print (St.subset s sb)
          | _ -> fprintf pp "<tr><td>NONE</td></tr>\n"
        ) (ibnum, ib)))
      (fun pp ->
        fprintf pp "key [ label=<\n<VERBATIM>\n";
        let ks = List.map (fun (a, r) -> a, P.to_int r) (List.of_seq (Hashtbl.to_seq an.aux_tbl)) in
        let ks = List.sort (fun (_, r0) (_, r1) -> Int.compare r0 r1) ks in
        List.iter (fun (a, r) -> fprintf pp "%d: %a\n" r print_address a) ks;
        fprintf pp "</VERBATIM>\n> ]\n")
  ) btl
