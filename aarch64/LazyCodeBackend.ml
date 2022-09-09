open LazyCodeCore

let is_constant_op op = false

let is_injuring_op op args cargs = false

let is_sr_candidate_op op args dst sr_pattern = false

let is_immediate_sr_op = function _ -> false

let get_const_from_reg r =
  failwith "get_const_from_reg: SR NYS"


let extract_ckey_const = function
  | _ -> failwith "extract_ckey_const: unsupported ckey"

let extract_ckey_args_sr = function
  | _ -> failwith "extract_ckey_args_sr: SR NYS"

let match_injuring_op op args dst r = None

let sr_update_op l = failwith "sr_update_op: SR NYS"

let rec build_inst_from_csr lvaux ckey it =
  failwith "build_inst_from_csr: SR NYS"

let rec build_ival_list_from_csr input lvaux ckey it =
  failwith "build_inst_from_csr: SR NYS"
