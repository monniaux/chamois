module Array_operation = struct
  let max_in ?(copy=fun (v:'a) -> v) (dest:'a array) (src1:'a array) (src2:'a array) (cmp:'a array -> 'a array -> int) = 
    match cmp src1 src2 with
    | v when v > 0 -> Array.iteri (fun i v -> dest.(i) <- copy v) src1
    | v when v < 0 -> Array.iteri (fun i v -> dest.(i) <- copy v) src2
    | _ -> () 
  let copy_in ?(copy=fun (v:'a) -> v) (dest: 'a array) (src: 'a array) = Array.iteri (fun i v -> dest.(i) <- copy v) src
end

module Adv_string_conversion = struct
  let string_of_array_adv ?(sep="; ") ?(empty="") (a:'a array) (to_string:'a -> string) : string = 
    let str = (Array.fold_left (fun acc e -> acc^sep^(to_string e)) "" a) in
    let sep_size = (String.length sep) in
    if Array.length a = 0 then empty else
    String.sub str sep_size (String.length str - sep_size)
  
  let string_of_int_array ?(sep="; ") ?(empty="") (a:int array) :string = string_of_array_adv ~sep ~empty a (string_of_int)
  
  let string_of_bool_array ?(sep="; ") ?(empty="") (a:bool array) :string = string_of_array_adv ~sep ~empty a (string_of_bool)
  
  let string_of_list_adv ?(sep="; ") ?(empty="") (a:'a list) (to_string:'a -> string) : string = 
    let str = (List.fold_left (fun acc e -> acc^sep^(to_string e)) "" a) in
    let sep_size = (String.length sep) in
    if List.length a = 0 then empty else
    String.sub str sep_size (String.length str - sep_size)
  
  let string_of_seq_adv ?(sep="; ") ?(empty="") (a:'a Seq.t) (to_string:'a -> string) : string = 
    let str = (Seq.fold_left (fun acc e -> acc^sep^(to_string e)) "" a) in
    let sep_size = (String.length sep) in
    if Seq.is_empty a then empty else
    String.sub str sep_size (String.length str - sep_size)
  
  let string_of_option (to_string: 'a -> string) (o:'a Option.t) = match o with None -> "None" | Some s -> "Some "^(to_string s)
end

module Log = struct
  let log_level = ref 0
  let string_indent (i:int) :string = String.make (i*1) '_' 
  let p lvl f = if !log_level>=lvl then f () else ()
  let p_indent level lvl = (if !log_level>=lvl then Printf.printf "%s" (string_indent level));p lvl

  let has_enter = ref false
  let once f = if !has_enter then () else (has_enter := true;f ())
end

module Test = struct
  let out_channel = ref stdout

let eq_array (test_name) (arr1) (arr2) =
  Printf.fprintf stdout "test %s (array equality)..." test_name;
  let res = Array.length arr1 = Array.length arr2 && Array.for_all2 (=) arr1 arr2 in
  (match res with
  | true -> Printf.fprintf stdout "ok\n"
  | false -> Printf.fprintf stdout "fail !\n";Printf.fprintf stdout "[%s] <> [%s]\n" (Adv_string_conversion.string_of_int_array arr1) (Adv_string_conversion.string_of_int_array arr2)
  );
  res

let eq_int (test_name) (v1) (v2) =
  Printf.fprintf stdout "test %s (int equality)..." test_name;
  let res = (=) v1 v2 in
  (match res with
  | true -> Printf.fprintf stdout "ok\n"
  | false -> Printf.fprintf stdout "fail !\n";Printf.fprintf stdout "%d <> %d\n" v1 v2
  );
  res

let eq (test_name:string) (v1:'a) (v2:'a) (eq:'a -> 'a -> bool) (to_string:'a -> string) =
  Printf.fprintf stdout "test %s (int equality)..." test_name;
  let res = eq v1 v2 in
  (match res with
  | true -> Printf.fprintf stdout "ok\n"
  | false -> Printf.fprintf stdout "fail !\n";Printf.fprintf stdout "%s <> %s\n" (to_string v1) (to_string v2)
  );
  res
end