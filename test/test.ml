let tree = Symbolic.tree
let two = Symbolic.two
let protect call = try Ok (call ()) with e -> Result.error e

open QCheck
module O = Observable

module M = Mergemap.Make (Int)

let rec interpret = function
  | Symbolic.Empty -> M.empty
  | Singleton (i, a) -> M.add i a M.empty
  | Add (i, a, m) -> M.add i a @@ interpret m
  | Remove (i, m) -> M.remove i @@ interpret m
  | Union (f, m0, m1) ->
      M.union f (interpret m0) (interpret m1)
  | Inter (f, m0, m1) ->
      M.inter f (interpret m0) (interpret m1)
  | Merge (f, m0, m1) ->
      M.merge f (interpret m0) (interpret m1)

let abstract t =
  let aux i a acc = (i, a) :: acc in
  List.sort Model.cmp_keys @@ M.fold aux t []

let key_and_tree =
  let open QCheck.Gen in
  let open Symbolic in
  let gen =
    let* t = tree.gen in
    match Model.keys @@ abstract @@ interpret t with
    | [] -> pair key (return t)
    | keys -> oneof [ pair key (return t); pair (oneof_list keys) (return t) ]
  in
  let print (k, tree) = Int.to_string k ^ ", " ^ print tree in
  QCheck.make ~print gen

let print_model = QCheck.Print.(list (pair int char))
let print_exn = Printexc.to_string
let count = 1000

(** Make a QCheck test that fails if the two values returned by [f] are not
    equal. Compared to using [Test.make], this prints the two unequal values
    when the test fails. [f] returns [(output, model)] where [output] is the
    output of the function being tested and [model] is the output expected by
    the model. [print_model] prints [output] and [model]. *)
let mk ?(count = count) ?(test_fun = ( = )) name arbitrary print_model f =
  Test.make ~name ~count arbitrary @@ fun input ->
  let r0, r1 = f input in
  if not (test_fun r0 r1) then
    Test.fail_reportf "Output:\n%s\n\nModel:\n%s" (print_model r0)
      (print_model r1);
  true

(* Test functions similar to [map] or [filter]. *)
let make_map_test name fun_arb fun_apply map_f model_f =
  mk name (pair fun_arb tree) print_model (fun (f, t) ->
      let f = fun_apply f and t = interpret t in
      (abstract (map_f f t), model_f f (abstract t)))

(* Test set operations. *)
let make_setop_test name fun_arb fun_apply op model_op =
  mk name (pair fun_arb two) print_model (fun (f, (t0, t1)) ->
      let f = fun_apply f and t0 = interpret t0 and t1 = interpret t1 in
      (abstract (op f t0 t1), model_op f (abstract t0) (abstract t1)))

(* Test functions that look like [find] and raise an exception. *)
let make_find_exn_test name print f0 f1 =
  mk name key_and_tree
    Print.(result print print_exn)
    (fun (key, t) ->
      let t = interpret t in
      (protect (fun () -> f0 key t), protect (fun () -> f1 key (abstract t))))

(* Arbitrary named functions. *)

let union_fun =
  oneof_list ~print:fst
    [
      ("fst", fun _ a _ -> a);
      ("snd", fun _ _ b -> b);
      ("const", fun _ _ _ -> 'z');
    ]

let inter_fun =
  oneof_list ~print:fst
    [
      ("fst", fun _ a _ -> a);
      ("snd", fun _ _ b -> b);
    ]

let interq_fun =
  oneof_list ~print:fst
    [
      ("-> Some a", fun _ a _ -> Some a);
      ("-> Some b", fun _ _ b -> Some b);
      ("-> None", fun _ _ _ -> None);
    ]

let diffq_fun =
  oneof_list ~print:fst
    [
      ("left", fun _ a _ -> Some a);
      ("-> None", fun _ _ _ -> None);
    ]

let subset_fun =
  oneof_list ~print:fst
    [
      ("(=)", fun _ a b -> a = b);
      ("-> true", fun _ _ _ -> true);
      ("-> false", fun _ _ _ -> false);
    ]

let insert_fun =
  oneof_list ~print:fst
    [
      ("new", fun _ a _ -> a);
      ("old", fun _ _ b -> b);
      ("const", fun _ _ _ -> 'z');
    ]

let change_fun =
  oneof_list ~print:fst
    [
      ("set", fun _ b _ -> Some b);
      ("remove", fun _ _ _ -> None);
      ("keep_or_set", fun _ b old -> match old with Some _ -> old | None -> Some b);
    ]

let mapi_fun =
  oneof_list ~print:fst [ ("Fun.id", fun _ v -> v); ("const", fun _ _ -> '0') ]

let tests =
  [
    mk "is_empty" tree Print.bool (fun t ->
        let t = interpret t in
        (M.is_empty t, Model.is_empty (abstract t)));
    mk "size" tree Print.int (fun t ->
        let t = interpret t in
        (M.size t, Model.size (abstract t)));
    mk "mem" key_and_tree Print.bool (fun (i, t) ->
        let t = interpret t in
        (M.mem i t, Model.mem i (abstract t)));
    make_find_exn_test "find" Print.char M.find Model.find;
    make_find_exn_test "findk"
      Print.(pair int char)
      M.findk Model.findk;
    mk "add" (pair char key_and_tree) print_model (fun (c, (i, t)) ->
        let t = interpret t in
        (abstract (M.add i c t), Model.add i c (abstract t)));
    mk "remove" key_and_tree print_model (fun (i, t) ->
        let t = interpret t in
        (abstract (M.remove i t), Model.remove i (abstract t)));
    mk "insert"
      (quad insert_fun nat_small char tree)
      print_model
      (fun ((_, f), i, c, t) ->
        let t = interpret t in
        (abstract (M.insert f i c t), Model.insert_merge f i c (abstract t)));
    mk "change"
      (quad change_fun nat_small char tree)
      print_model
      (fun ((_, f), i, c, t) ->
        let t = interpret t in
        (abstract (M.change f i c t), Model.change f i c (abstract t)));
    make_map_test "filter" (fun2 O.int O.char bool) Fn.apply M.filter
      Model.filter;
    mk "partition"
      (pair (fun2 O.int O.char bool) tree)
      Print.(pair print_model print_model)
      (fun (p, t) ->
        let p = Fn.apply p and t = interpret t in
        let a, b = M.partition p t in
        let ma, mb = Model.partition p (abstract t) in
        ((abstract a, abstract b), (ma, mb)));
    make_map_test "map" (fun1 O.char char) Fn.apply M.map Model.map;
    make_map_test "mapi" mapi_fun snd M.mapi Model.mapi;
    make_map_test "mapf"
      (fun2 O.int O.char (option char))
      Fn.apply M.mapf Model.filter_map;
    make_map_test "mapq"
      (fun2 O.int O.char (option char))
      Fn.apply M.mapq Model.mapq;
    mk "iter" tree print_model (fun t ->
        let t = interpret t in
        let r0 = ref [] and r1 = ref [] in
        M.iter (fun k v -> r0 := (k, v) :: !r0) t;
        Model.iter (fun k v -> r1 := (k, v) :: !r1) (abstract t);
        (List.sort Model.cmp_keys !r0, List.sort Model.cmp_keys !r1));
    mk "fold (cumulative)" (pair tree int) Print.int (fun (t, acc) ->
        let f _i v acc = Char.code v + acc in
        let t = interpret t in
        (M.fold f t acc, Model.fold f (abstract t) acc));
    make_setop_test "union" union_fun snd M.union Model.nonidempotent_union;
    make_setop_test "inter" inter_fun snd M.inter Model.idempotent_inter;
    make_setop_test "interq" interq_fun snd M.interq Model.interq;
    make_setop_test "diffq" diffq_fun snd M.diffq Model.diffq;
    mk "subset" (pair subset_fun two) Print.bool (fun ((_, f), (t0, t1)) ->
        let t0 = interpret t0 and t1 = interpret t1 in
        (M.subset f t0 t1, Model.subset f (abstract t0) (abstract t1)));
    mk "equal" two Print.bool (fun (t0, t1) ->
        let t0 = interpret t0 and t1 = interpret t1 in
        ( M.equal ( = ) t0 t1,
          Model.equal_values ( = ) (abstract t0) (abstract t1) ));
    mk "iterk" two
      Print.(list (tup3 int char char))
      (fun (t0, t1) ->
        let t0 = interpret t0 and t1 = interpret t1 in
        let r0 = ref [] and r1 = ref [] in
        M.iterk (fun k a b -> r0 := (k, a, b) :: !r0) t0 t1;
        Model.iterk (fun k a b -> r1 := (k, a, b) :: !r1) (abstract t0) (abstract t1);
        let cmp (k0,_,_) (k1,_,_) = Model.compare_keys k0 k1 in
        (List.sort cmp !r0, List.sort cmp !r1));
    make_setop_test "merge"
      (fun3 O.int O.(option char) O.(option char) (option char))
      Fn.apply M.merge Model.slow_merge;
  ]

let _ = QCheck_runner.run_tests ~verbose:true tests
