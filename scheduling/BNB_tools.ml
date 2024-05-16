module Strategy = struct
  type t = bool array -> int list
  let _random_order (a:int array) = Array.map (fun _ -> Random.int 1000) a

  let _reverse_order = Array.map (fun x -> -x)

  let from_order order = 
     fun filter -> 
        List.sort (fun a b -> order.(b) - order.(a)) @@
        List.filter (fun i -> filter.(i)) @@ 
        List.init (Array.length filter) (fun i -> i)

  let _switch2 (s:t) = (fun ba -> 
     match s ba with
     |e1::e2::tl -> e2::e1::tl
     |v -> v
  ) 
end

module Interupter = struct
  type t = int -> unit
  type bnb_interuption = |TimeOut |TooDeep
  exception BnB_Interupt of bnb_interuption

  let empty = fun _ -> ()
  let time (max_time:float) : t = 
    let start = Sys.time () in
    (fun _ -> 
        if Sys.time () > (start +. max_time) then
          raise @@ BnB_Interupt TimeOut
        else 
          ()
    )
  let deapth (max_deapth:int) = (fun deapth -> if deapth > max_deapth then raise @@ BnB_Interupt TooDeep)
  let add (it1:t) (it2:t) = (fun l -> it1 l;it2 l)
end

