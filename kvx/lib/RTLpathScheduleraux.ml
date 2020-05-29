open RTLpath
open RTL
open Maps
open RTLpathLivegenaux
open Registers
open Camlcoq

type superblock = {
  instructions: instruction array;
  (* each predicted Pcb has its attached liveins *)
  (* This is indexed by the array index (not the pc value) *)
  liveins: Regset.t PTree.t;
}

let print_instructions insts =
  if (!debug_flag) then begin
    dprintf "[ "; List.iter (PrintRTL.print_instruction stdout) insts; dprintf "]"
  end

let print_superblock sb = 
  let insts = sb.instructions in
  let li = sb.liveins in
  begin
    dprintf "{ instructions = "; print_instructions (List.map (fun i -> (0, i)) @@ Array.to_list insts); dprintf "\n";
    dprintf "  liveins = "; print_ptree_regset li; dprintf "}"
  end

let print_superblocks lsb =
  let rec f = function
    | [] -> ()
    | sb :: lsb -> (print_superblock sb; dprintf ",\n"; f lsb)
  in begin
    dprintf "Superblocks: [\n";
    f lsb;
    dprintf "]"
  end

let get_superblocks code entry pm =
  let visited = ref (PTree.map (fun n i -> false) code) in
  let rec get_superblocks_rec pc =
    let liveins = ref (PTree.empty) in
    let rec follow pc n (index: int) =
      let inst = get_some @@ PTree.get pc code in
      if (n == 0) then ([inst], successors_inst inst)
      else 
        begin
          (match (non_predicted_successors inst) with
          | [pcout] -> 
              let live = (get_some @@ PTree.get pcout pm).input_regs in
              liveins := PTree.set (P.of_int index) live !liveins
          | [] -> ()
          | _ -> failwith "Having more than one non_predicted_successor is not handled");
          match (predicted_successor inst) with
            | None -> failwith "Incorrect path"
            | Some succ ->
                let (insts, nexts) = follow succ (n-1) (index+1) in
                (inst :: insts, nexts)
        end
    in if (get_some @@ PTree.get pc !visited) then []
    else begin
      visited := PTree.set pc true !visited;
      let n = (get_some @@ PTree.get pc pm).psize in
      let (insts, nexts) = follow pc (Camlcoq.Nat.to_int n) 0 in
      let superblock = { instructions = Array.of_list insts; liveins = !liveins } in
      superblock :: (List.concat @@ List.map get_superblocks_rec nexts)
    end
  in get_superblocks_rec entry

let scheduler f =
  let code = f.fn_RTL.fn_code in
  let id_ptree = PTree.map (fun n i -> n) code in
  let entry = f.fn_RTL.fn_entrypoint in
  let pm = f.fn_path in
  let lsb = get_superblocks code entry pm in
  begin
    debug_flag := true;
    print_superblocks lsb;
    debug_flag := false;
    (code, id_ptree)
  end
