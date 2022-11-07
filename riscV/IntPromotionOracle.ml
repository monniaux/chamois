open Maps
open Datatypes
open BTL_Invariants
open Registers
open BTL
open BTLtypes
open BTLcommonaux
open IntPromotionCommon
open IntPromotion
open Printf
open Camlcoq

type pnode =
  | Nparam  of reg
  | Nblock  of RTL.node * reg
  | Ninstr  of int
  | Nnoprom of int

let print_pnode pp = function
  | Nparam r      -> fprintf pp "Nparam %d" (P.to_int r)
  | Nblock (b, r) -> fprintf pp "Nblock %d:%d" (P.to_int b) (P.to_int r)
  | Ninstr  i     -> fprintf pp "Ninstr %d"  i
  | Nnoprom i     -> fprintf pp "Nnoprom %d" i

type promotion =
  | PRable
  | PRwant
  | PRconvertible
  | PRimpossible

let print_promotion pp = function
  | PRable        -> fprintf pp "PRable"
  | PRwant        -> fprintf pp "PRwant"
  | PRconvertible -> fprintf pp "PRconvertible"
  | PRimpossible  -> fprintf pp "PRimpossible"

type edgek =
  | Ejoin
  | Esrc

let print_edgek pp = function
  | Ejoin -> fprintf pp "Ejoin"
  | Esrc  -> fprintf pp "Esrc"

let print_edge_dir pp (ek, dir) =
  fprintf pp "%a%c" print_edgek ek (if dir then '>' else '<')

let promotion_rank p =
  match p with
  | PRable -> 0 | PRwant -> 1 | PRconvertible -> 2 | PRimpossible -> 3

let promotion_join (p0 : promotion) (p1 : promotion) : promotion =
  if promotion_rank p0 >= promotion_rank p1 then p0 else p1

(* Transfer the promotion status of from a node of status [p0] to a node of status [p1] across an edge of kind [ek].
   For termination, the result must be > p1. *)
let promotion_join_edge (ek : edgek) (dir : bool) (p0 : promotion) (p1 : promotion) : promotion option =
  match ek, dir, p0, p1 with
  | _, false, _, PRconvertible -> None
  | Esrc, true,  PRconvertible, _ -> None
        (* If an instruction has a convertible register as source, we keep its promotion status
           since we allow ourselves to insert a cast to promote it. *)
  | _, _, _, _ -> if promotion_rank p0 > promotion_rank p1
                  then Some p0 else None

let is_promoted (p : promotion) = p = PRwant

module PromotionGraph : sig
  type t
  val make      : unit -> t
  val add_node  : t -> pnode -> promotion -> unit
  val add_edge  : t -> edgek -> pnode -> pnode -> unit
  val add_state : t -> pnode -> promotion -> unit
  val propagate : t -> unit
  val get_state : t -> pnode -> promotion
  val print     : out_channel -> t -> unit
end = struct

  type gnode = {
    mutable nd_state : promotion;
    mutable nd_edges : (edgek * bool * pnode) list;
    mutable nd_done  : bool;
  }

  type t = (pnode, gnode) Hashtbl.t

  let make () = Hashtbl.create 64

  let add_node (g : t) (n : pnode) (p : promotion) =
      assert (Hashtbl.find_opt g n = None);
    Hashtbl.add g n {nd_state = p; nd_edges = []; nd_done = false}

  let add_edge1 g ek dir n0 n1 =
    let nd0 = Hashtbl.find g n0 in
    nd0.nd_edges <- (ek, dir, n1) :: nd0.nd_edges

  let add_edge (g : t) (ek : edgek) (n0 : pnode) (n1 : pnode) =
    add_edge1 g ek true  n0 n1;
    add_edge1 g ek false n1 n0

  let add_state (g : t) (n : pnode) (p : promotion) =
    let nd = Hashtbl.find g n in
    nd.nd_state <- promotion_join nd.nd_state p

  let propagate (g : t) =
    let rec aux (wl : gnode list) =
      match wl with
      | [] -> ()
      | nd :: wl ->
         if nd.nd_done then aux wl
         else begin
           nd.nd_done <- true;
           aux (List.fold_left (fun wl (ek, dir, n') ->
             let nd' = Hashtbl.find g n' in
             match promotion_join_edge ek dir nd.nd_state nd'.nd_state with
             | None    -> wl
             | Some p' -> nd'.nd_done  <- false;
                          nd'.nd_state <- p';
                          nd' :: wl
             ) wl nd.nd_edges)
         end
    in
    aux (Hashtbl.fold (fun _ nd wl -> nd.nd_done <- false; nd :: wl) g [])

  let get_state (g : t) (n : pnode) =
    (Hashtbl.find g n).nd_state
  
  let print (pp : out_channel) : t -> unit =
    Hashtbl.iter (fun n nd ->
      fprintf pp "%a [%a] :" print_pnode n print_promotion nd.nd_state;
      List.iter (fun (ek, dir, n') -> fprintf pp " %a%a;" print_edge_dir (ek, dir) print_pnode n') nd.nd_edges;
      fprintf pp "\n")

end

(** Step 1 : building the promotion graph *)

let instr_all_deps : BTL.iblock -> reg list * reg list =
  function
  | Bop (_, args, dst, _) | Bload (_, _, _, args, dst, _) -> (args, [dst])
  | Bstore (_, _, args, src, _) -> (src :: args, [])
  | Bnop _ | Bseq _ -> ([], [])
  | Bcond (_, args, _, _, _) -> (args, [])
  | BF (fin, _) ->
      match fin with
      | Bgoto _ -> ([], [])
      | Breturn res ->
           ((match res with None -> [] | Some res -> [res]), [])
      | Bcall (_, fn, args, dst, _) ->
           ((match fn with Coq_inl r -> r :: args | Coq_inr _ -> args), [dst])
      | Btailcall (_, fn, args) ->
           ((match fn with Coq_inl r -> r :: args | Coq_inr _ -> args), [])
      | Bbuiltin (_, args, dst, _) ->
           (AST.params_of_builtin_args args, AST.params_of_builtin_res dst)
      | Bjumptable (arg, _) -> ([arg], [])

let op_want_prom = function
  | Op.Ocast32signed | Op.Ocast32unsigned -> true
  | _ -> false

let build_graph (btl : BTL.code) (entry : RTL.node) (params : reg list) : PromotionGraph.t =
begin

let g : PromotionGraph.t = PromotionGraph.make () in

let init_iblock_graph (ibnum : RTL.node) (ib : BTL.iblock_info) : pnode PTree.t =
  Regset.fold
    (fun r rs ->
       let n = Nblock (ibnum, r) in
       PromotionGraph.add_node g n PRable;
       PTree.set r n rs)
    ib.binfo.input_regs PTree.empty
in
let join_iblock_entry (ibnum : RTL.node) (rs : pnode PTree.t) : unit =
  let ib = match PTree.get ibnum btl with
           | None -> failwith "unknow iblock"
           | Some ib -> ib in
  Regset.fold
    (fun r () ->
       let n1 = Nblock (ibnum, r) in
       match PTree.get r rs with
       | Some n0 -> PromotionGraph.add_edge  g Ejoin n0 n1
       | None    -> PromotionGraph.add_state g n1 PRimpossible
                    (* The program (syntactically) uses a register that is not defined in this path,
                       we could maybe prove that it still can be promoted ? *)
    ) ib.binfo.input_regs ()
in
let make_instr_node (src_regs : pnode PTree.t) (dst_regs : pnode PTree.t)
                    (n : pnode) (p : promotion) (src : reg list) (dst : reg list)
  : pnode PTree.t =
  PromotionGraph.add_node g n p;
  List.iter (fun r ->
    let n0 = PTree.get r src_regs in
    match n0 with
    | None    -> failwith "get src, should be live"
    | Some n0 -> PromotionGraph.add_edge g Esrc n0 n) src;
  List.fold_left (fun regs r -> PTree.set r n regs) dst_regs dst
in
let make_noprom_node regs instr = make_instr_node regs regs (Nnoprom instr) PRimpossible
in
let rec build_iblock_graph (regs : pnode PTree.t) (ib : BTL.iblock) : pnode PTree.t option =
  match ib with
  | BF (_, iinfo) ->
      let (src, dst) = instr_all_deps ib in
      let regs = make_noprom_node regs iinfo.iinfo_ghost.inumb src dst in
      List.iter (fun ibnum -> join_iblock_entry ibnum regs) (successors_instr_btl ib);
      None
  | Bnop _ -> Some regs
  | Bop (op, args, dst, iinfo) ->
      let instr = iinfo.iinfo_ghost.inumb in
      if is_promotable iinfo.inst_promotion
      then let (pargs, pres) = match promote_op op with
                               | OpProm (_, pargs, pres) -> (pargs, pres)
                               | OpNoProm -> failwith "bad inst_promotable annotation" in
           let argsb = List.combine args pargs in
           let resb  = [dst, pres] in
           let partition = List.partition_map Either.(fun (r, b) -> if b then Left r else Right r) in
           let args_p, args_n = partition argsb in
           let res_p,  res_n  = partition resb  in
           let regs1 = make_instr_node regs regs (Ninstr instr)
                         (if op_want_prom op then PRwant else PRable) args_p res_p in
           Some (make_instr_node regs regs1 (Nnoprom instr) PRimpossible args_n res_n)
      else Some (make_noprom_node regs instr args [dst])
  | Bload (_, _, _, _, _, iinfo) | Bstore (_, _, _, _, iinfo) ->
      let (src, dst) = instr_all_deps ib in
      Some (make_noprom_node regs iinfo.iinfo_ghost.inumb src dst)
  | Bseq (ib0, ib1) ->
      begin match build_iblock_graph regs ib0 with
      | Some regs1 -> build_iblock_graph regs1 ib1
      | None -> None (* ib1 is unreachable *)
      end
  | Bcond (cond, args, ib0, ib1, iinfo) ->
      let _(*=regs*) =
        if is_promotable iinfo.inst_promotion
        then make_instr_node regs regs (Ninstr iinfo.iinfo_ghost.inumb) PRable args []
        else make_noprom_node regs iinfo.iinfo_ghost.inumb args []
      in
      match build_iblock_graph regs ib0, build_iblock_graph regs ib1 with
      | None, regs | regs, None -> regs
      | Some _, Some _ -> failwith "BTL Bcond shape"
in
  (* initialisation *)
  let ib_regs = List.map (fun (ibnum, ib) -> (ib.entry, init_iblock_graph ibnum ib)) (PTree.elements btl) in
  (* parameters *)
  let param_regs = List.fold_left (fun regs r ->
      let n = Nparam r in
      (* This will fail if a register is used twice as parameter. *)
      PromotionGraph.add_node g n PRconvertible;
      PTree.set r n regs) PTree.empty params
  in join_iblock_entry entry param_regs;
  (* iblocks *)
  List.iter (fun (ib, regs) -> let _ = build_iblock_graph regs ib in ()) ib_regs;
  g
end (* build_graph *)

(** Step 2 : building the target program *)

let btl_max_reg (btl : BTL.code) (params : reg list) : int =
  let ret = ref 0 in
  let acc (r : reg) = ret := max !ret (P.to_int r) in
  let rec iter_iblock (ib : iblock) =
    let src, dst = instr_all_deps ib in
    List.iter acc src; List.iter acc dst;
    match ib with 
    | Bseq (ib0, ib1) | Bcond (_, _, ib0, ib1, _) ->
        iter_iblock ib0; iter_iblock ib1
    | _ -> ()
  in
  List.iter acc params;
  PTree.fold (fun () _ ib -> iter_iblock ib.entry) btl ();
  !ret

let promote_btl (g : PromotionGraph.t) (btl : BTL.code) (params : reg list) : BTL.code * gluemap =
begin
(* Since for each register, we keep its original value xor its promoted value,
   it seems that we could always reuse the same register in the target program.
   However, this generates programs that are rejected by the type-checker when a register is promoted
   only in a fragment of the program.
   Instead, we use fresh registers [prom_reg] to store the promoted values. *)
let reg_shift = btl_max_reg btl params in
let prom_reg (r : reg) : reg = P.of_int (P.to_int r + reg_shift) in
let opcast r = Bop (Op.Ocast32unsigned, [r], prom_reg r, def_iinfo ()) in

let init_iblock_regs (ibnum : RTL.node) (ib : BTL.iblock_info) : bool PTree.t * invariants =
  let regs, inv = Regset.fold
    (fun r (regs, inv) ->
       let n  = Nblock (ibnum, r) in
       let b  = is_promoted (PromotionGraph.get_state g n) in
       (PTree.set r b regs,
         { aseq    = if b then (prom_reg r, Iop (Rop Op.Ocast32unsigned, [BTL_Invariants.input r])) :: inv.aseq
                     else inv.aseq;
           outputs = Regset.add (if b then prom_reg r else r) inv.outputs }))
    ib.binfo.input_regs (PTree.empty, {aseq = []; outputs = Regset.empty})
  in (regs, {history = csi_empty; glue = inv})
in
let rec promote_iblock (regs : bool PTree.t) (ib : BTL.iblock) : (bool PTree.t option * BTL.iblock) =
  match ib with
  | BF _ -> (None, ib)
  | Bnop _ | Bload _ -> (Some regs, ib)
  | Bop (op, args, dst, iinfo) ->
      let n = Ninstr iinfo.iinfo_ghost.inumb in
      if is_promotable iinfo.inst_promotion && is_promoted (PromotionGraph.get_state g n)
      then
        let (op', pargs, pres) = match promote_op op with
                                 | OpProm (op', pargs, pres) -> (op', pargs, pres)
                                 | OpNoProm -> failwith "bad inst_promotable annotation" in
        let argsb = List.combine args pargs in
        let (args', casts) = List.fold_right (fun (r, b) (args', casts) ->
                 if not b
                 then (r :: args', casts)
                 else if Option.get (PTree.get r regs)
                 then (prom_reg r :: args', casts)
                 else (prom_reg r :: args', r :: casts))
               argsb ([], []) in
        (Some (PTree.set dst pres regs),
         List.fold_right (fun r rhs -> Bseq (opcast r, rhs))
                         casts (Bop (op', args', (if pres then prom_reg dst else dst),
                                     set_inst_promotion (IPromoted (Coq_inl op)) iinfo)))
      else
        (Some (PTree.set dst false regs),
         Bop (op, args, dst, set_inst_promotion IPromNone iinfo))
  | Bstore (_, _, _, dst, _) ->
      (Some (PTree.set dst false regs), ib)
  | Bseq (ib0, ib1) ->
      begin match promote_iblock regs ib0 with
      | (Some regs1, ib0') -> let (regs2, ib1') = promote_iblock regs1 ib1 in
                              (regs2, Bseq (ib0', ib1'))
      | (None, ib0') -> (None, Bseq (ib0', ib1))
      end
  | Bcond (cond, args, ib0, ib1, iinfo) ->
      let regs0', ib0' = promote_iblock regs ib0 in
      let regs1', ib1' = promote_iblock regs ib1 in
      let regs' = match regs0', regs1' with
                  | None, regs | regs, None -> regs
                  | Some _, Some _ -> failwith "BTL Bcond shape"
      in
      let n = Ninstr iinfo.iinfo_ghost.inumb in
      (regs',
       if is_promotable iinfo.inst_promotion && is_promoted (PromotionGraph.get_state g n)
       then
         let cond' = match promote_condition cond with
                     | Some cond' -> cond'
                     | None -> failwith "bad inst_promotable annotation" in
         let (args', casts) = List.fold_right (fun r (args', casts) ->
                  if Option.get (PTree.get r regs)
                  then (prom_reg r :: args', casts)
                  else (prom_reg r :: args', r :: casts))
                args ([], []) in
         List.fold_right (fun r rhs -> Bseq (opcast r, rhs))
                         casts (Bcond (cond', args', ib0', ib1',
                                       set_inst_promotion (IPromoted (Coq_inr cond)) iinfo))
       else
         Bcond (cond, args, ib0', ib1', set_inst_promotion IPromNone iinfo))
in
  let res = PTree.map (fun ibnum ib ->
                let (regs, inv) = init_iblock_regs ibnum ib in
                let (_, ib') = promote_iblock regs ib.entry in
                ({ib with entry = flatten_iblock ib'}, inv))
              btl
  in (PTree.map (fun _ -> fst) res, PTree.map (fun _ -> snd) res)
end (* promote_btl *)

let int_promotion_oracle (btl : BTL.code) (entry : RTL.node) (params : reg list)
  : BTL.code * gluemap =
  let need_dce = BTL_Liveness.update_liveness_btl btl in
  let btl = if need_dce then BTL_Liveness.btl_simple_dead_code_elimination btl else btl in
  BTL_Renumber.recompute_inumbs btl entry;
  let g = build_graph btl entry params in
  PromotionGraph.propagate g;
  let (btl', gm) = promote_btl g btl params in
  (btl', gm)
