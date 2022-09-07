open LazyCodeCore

let is_constant_op op = false

let is_injuring_op op args cargs = false

let is_sr_candidate_op op args dst sr_pattern = false

let is_immediate_sr_op = function _ -> false

let get_const_from_reg r =
  failwith "get_const_from_reg: SR NYS"


let extract_ckey_const = function
  | _ -> failwith "extract_ckey_const: unsupported ckey"

let extract_ckey_args = function
  | CCM (CMop (_, _, args))
  | CCM (CMload (_, _, _, args)) ->
      args
  | _ -> failwith "extract_ckey_args: SR NYS"

let match_injuring_op op args dst r = None

let sr_update_op l = failwith "sr_update_op: SR NYS"
