(** A naive model that we trust. Can be used both with QCheck (following Jan's
    paper) and Monolith *)

let uncurry f (a, b) = f a b
let second f (a, b) = (a, f b)
let secondi f (i, x) = (i, f i x)
let secondi_opt f (i, x) = Option.map (fun x -> (i, x)) @@ f i x

(** Unsigned integer comparison. *)
let compare_keys k0 k1 = Int.compare (k0 - min_int) (k1 - min_int)

let cmp_keys a b = compare_keys (fst a) (fst b)
let keys m = List.(sort_uniq compare_keys @@ map fst m)

type 'a t = (int * 'a) list

let is_empty = function [] -> true | _ -> false
let size = List.length
let mem = List.mem_assoc
let find = List.assoc
let findk k m = (k, List.assoc k m)

let add i a m =
  (* guarantee uniqueness of keys *)
  if List.mem_assoc i m then
    List.map (fun ((i', _) as old) -> if i' = i then (i, a) else old) m
  else List.merge cmp_keys m [ (i, a) ]

let remove = List.remove_assoc

let insert_merge f i a m =
  match List.assoc_opt i m with
  | None -> add i a m
  | Some old -> add i (f i a old) m

let change f i b m =
  match f i b (List.assoc_opt i m) with
  | None -> remove i m
  | Some a -> add i a m

let fold f t acc = List.fold_left (fun acc (k, v) -> f k v acc) acc t
let iter f t = List.iter (fun (k, v) -> f k v) t
let map f = List.map (second f)
let mapi f = List.map (secondi f)
let filter f = List.filter (uncurry f)
let filter_map f = List.filter_map (secondi_opt f)

let partition f m =
  (List.filter (uncurry f) m, List.filter (fun (k, v) -> not (f k v)) m)

let mapq f m = List.filter_map (secondi_opt f) m

let nonidempotent_union f m0 m1 =
  let k0 = keys m0 and k1 = keys m1 in
  let keys = List.sort_uniq compare_keys @@ List.append k0 k1 in
  let aux i =
    ( i,
      match (List.assoc_opt i m0, List.assoc_opt i m1) with
      | Some x, Some y -> f i x y
      | Some x, None -> x
      | None, Some y -> y
      | None, None -> assert false )
  in
  List.map aux keys

let idempotent_inter_filter f m0 m1 =
  let aux (i, x) =
    match List.assoc_opt i m1 with
    | Some y when x == y -> Some (i, x)
    | Some y -> Option.map (fun r -> (i, r)) (f i x y)
    | None -> None
  in
  List.filter_map aux m0

let idempotent_inter f m0 m1 =
  idempotent_inter_filter (fun i x y -> Some (f i x y)) m0 m1

let interq f m0 m1 =
  List.filter_map (fun (k, v0) ->
    match List.assoc_opt k m1 with
    | Some v1 -> Option.map (fun v -> (k, v)) (f k v0 v1)
    | None -> None
  ) m0

let diffq f m0 m1 =
  List.filter_map (fun (k, v0) ->
    match List.assoc_opt k m1 with
    | Some v1 -> Option.map (fun v -> (k, v)) (f k v0 v1)
    | None -> Some (k, v0)
  ) m0

let subset f m0 m1 =
  List.for_all (fun (k, v0) ->
    match List.assoc_opt k m1 with
    | Some v1 -> f k v0 v1
    | None -> false
  ) m0

let equal_values cmp m0 m1 =
  List.length m0 = List.length m1 &&
  List.for_all2 (fun (k0, v0) (k1, v1) -> k0 = k1 && cmp v0 v1) m0 m1

let iterk f m0 m1 =
  List.iter (fun (k, v0) ->
    match List.assoc_opt k m1 with
    | Some v1 -> f k v0 v1
    | None -> ()
  ) m0

let slow_merge f m0 m1 =
  let k0 = keys m0 and k1 = keys m1 in
  let keys = List.sort_uniq compare_keys @@ List.append k0 k1 in
  let aux i =
    let o0 = List.assoc_opt i m0 and o1 = List.assoc_opt i m1 in
    Option.map (fun x -> (i, x)) @@ f i o0 o1
  in
  List.filter_map aux keys
