(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Variables only ever assigned, not kept.  See [dead_stores.mli]. *)

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t
type phase = Cpp_ir.Lowered.phase

module Map = Cpp_ir.Map
open Local_facts

(* Whether [e] is a call, which a statement may evaluate for its effect
   alone, or an event an event family's constructor performs. *)
let a_call (e : expr) =
  match e with
  | Call _ | Method_call _ | Erased_call _ | Tolerant_call _ -> true
  | Entity ((ConstructRef _ as r), _, _) | Foreign (_, {custom = ConstructRef _ as r; _}) ->
    Base.Mapping_plan.is_event_constructor r
  | _ -> false

(* The variable [s] declares as a local, by a declaration. *)
let local_declaration (s : stmt) =
  match s with
  | Bind_variable (x, (Declare _ | Declare_deduced _), _) | Declare (x, _, _) | Declare_value_initialized (x, _) -> Some x
  | _ -> None

(* [ss] with each local that more than one declaration names, and nothing
   else binds (no parameter, lambda parameter, match binding, ...), named
   apart per declaration, in the scope of that declaration; and the names
   given, each with the name it stands for. *)
let distinct params (ss : stmt list) : (Names.Id.t * Names.Id.t) list * stmt list =
  let all = Hashtbl.create 16 and local = Hashtbl.create 16 in
  let count t x = Hashtbl.replace t x (1 + Stdlib.Option.value (Hashtbl.find_opt t x) ~default:0) in
  Cpp_ir.Variables.iter_declarations (count all) ss;
  let rec v : phase Cpp_ir.Children.visitor =
    { expr = (fun e -> Cpp_ir.Children.expr v e);
      stmt = (fun s -> Option.iter (count local) (local_declaration s); Cpp_ir.Children.stmt v s);
      type_ = ignore }
  in
  List.iter v.stmt ss;
  let apart x =
    (not (List.mem_assoc x params))
    && match Hashtbl.find_opt local x with Some n -> n > 1 && Hashtbl.find_opt all x = Some n | None -> false
  in
  if not (Hashtbl.fold (fun x _ any -> any || apart x) local false) then ([], ss)
  else
    let back = ref [] in
    (* A name no C++ name is, never printed: each is given back. *)
    let fresh x =
      let y = Names.Id.of_string_soft (Printf.sprintf "%s'%d" (Names.Id.to_string x) (List.length !back)) in
      back := (y, x) :: !back;
      y
    in
    (* Inner declarations first, and later ones before earlier ones: what
       still reads [x] in the scope of a declaration of [x] is then its. *)
    let rec stmts ss =
      List.fold_right
        (fun s rest ->
          let s = Map.stmt (m ()) s in
          match local_declaration s with
          | Some x when apart x ->
            let y = fresh x in
            let s : stmt =
              match s with
              | Bind_variable (_, b, e) -> Bind_variable (y, b, e)
              | Declare (_, t, b) -> Declare (y, t, b)
              | Declare_value_initialized (_, t) -> Declare_value_initialized (y, t)
              | s -> s
            in
            s :: Local_closures.rename_ids (fun z -> if Names.Id.equal z x then y else z) rest
          | _ -> s :: rest )
        ss []
    and m () = Map.make ~stmts ~expr:(fun e -> Map.expr (m ()) e) ~stmt:(fun s -> Map.stmt (m ()) s) ~type_:Fun.id () in
    let ss = stmts ss in
    (!back, ss)

(* Dead stores dropped: see [dead_stores.mli]. *)
let decl (d : decl) : decl =
  let fx = Effects.of_decl d in
  let by_value (t : ty) = match t with Reference _ -> false | _ -> true in
  let body params (ss : stmt list) =
    (* Each name declared, with whether it is declared once, by value. *)
    let decls = Hashtbl.create 16 in
    let declare x t =
      Hashtbl.replace decls x (match Hashtbl.find_opt decls x with Some _ -> false | None -> by_value t)
    in
    List.iter (fun (x, t) -> declare x t) params;
    let reads = Hashtbl.create 16 in
    (* The variable a store being read assigns, where the store would be
       dropped whole: what it reads of itself, [x = x + 1], is no read of
       [x]. *)
    let self = ref None in
    let rec v : phase Cpp_ir.Children.visitor = {expr = (fun e -> fe e); stmt = (fun s -> fs s); type_ = ignore}
    and fe (e : expr) =
      match e with
      | Local x -> if !self <> Some x then Hashtbl.replace reads x ()
      | Lambda l ->
        List.iter (fun (t, x) -> Option.iter (fun x -> declare x t) x) l.params;
        Cpp_ir.Children.expr v e
      | _ -> Cpp_ir.Children.expr v e
    and fs (s : stmt) =
      match (store s, s) with
      | Some (x, e), _ ->
        let saved = !self in
        (* Only a store dropped whole reads nothing: one whose value is kept
           as a statement still reads what it reads. *)
        if Effects.effect_free fx e then self := Some x;
        fe e;
        self := saved
      | None, Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), init) ->
        declare x t;
        fe init
      | None, (Declare (x, t, _) | Declare_value_initialized (x, t)) -> declare x t
      | None, s ->
        List.iter (fun x -> Hashtbl.replace decls x false) (bound_otherwise s);
        Cpp_ir.Children.stmt v s
    in
    List.iter fs ss;
    let unread x = Hashtbl.find_opt decls x = Some true && not (Hashtbl.mem reads x) in
    (* An unread variable some store or initialiser of which computes what
       cannot be dropped or kept as a statement stays. *)
    let kept = Hashtbl.create 4 in
    let removable (e : expr) = Effects.effect_free fx e || a_call e in
    let rec note (s : stmt) =
      ( match (store s, s) with
      | Some (x, e), _ when unread x && not (removable e) -> Hashtbl.replace kept x ()
      | None, Bind_variable (x, (Declare _ | Declare_deduced _), init) when unread x && not (removable init) -> Hashtbl.replace kept x ()
      | _ -> () );
      Cpp_ir.Children.stmt nv s
    and nv : phase Cpp_ir.Children.visitor = {expr = (fun e -> Cpp_ir.Children.expr nv e); stmt = note; type_ = ignore} in
    List.iter note ss;
    let dead x = unread x && not (Hashtbl.mem kept x) in
    (* A store to, or the declaration of, a dead variable: gone, its value
       evaluated where it may have an effect; [None] where that cannot be
       said, which keeps every statement as it is. *)
    let blocked = ref false in
    let changed = ref false in
    let rec removed (e : expr) : stmt list option =
      if Effects.effect_free fx e then Some [] else if a_call e then Some [Expression (Map.expr (rw ()) e)] else None
    and rs (s : stmt) : stmt list =
      match (store s, s) with
      | Some (x, e), _ when dead x -> (
        match removed e with Some r -> changed := true; r | None -> blocked := true; [s] )
      | None, Bind_variable (x, (Declare _ | Declare_deduced _), init) when dead x -> (
        match removed init with Some r -> changed := true; r | None -> blocked := true; [s] )
      | None, (Declare (x, _, _) | Declare_value_initialized (x, _)) when dead x -> changed := true; []
      | _ -> [Map.stmt (rw ()) s]
    and stmts ss = List.concat_map rs ss
    and rw () =
      Map.make ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> match rs s with [s'] -> s' | ss -> Block ss)
        ~type_:Fun.id ()
    in
    if Hashtbl.fold (fun x _ any -> any || dead x) decls false then
      let ss' = stmts ss in
      if !blocked || not !changed then None else Some ss'
    else None
  in
  (* Dropping one store may leave what it read unread: again, while a
     store is dropped (a chain of temporaries through a loop's variables
     can take more than a few rounds). *)
  let rec rounds params ss n =
    match body params ss with Some ss' when n > 0 -> rounds params ss' (n - 1) | Some ss' -> ss' | None -> ss
  in
  (* A variable is its declaration, not its name: one declared more than
     once is first given a name per declaration, so each is dropped or kept
     on its own, and then its name back. *)
  let fixpoint params ss n =
    match distinct params ss with
    | [], _ -> rounds params ss n
    | back, ss -> Local_closures.rename_ids (fun y -> Stdlib.Option.value (List.assoc_opt y back) ~default:y) (rounds params ss n)
  in
  (* A variable's initialiser computed by a lambda is that lambda's body. *)
  let rec initialiser (e : expr) : expr =
    match e with
    | Lambda l ->
      let params = List.filter_map (fun (t, x) -> Option.map (fun x -> (x, t)) x) l.params in
      Lambda {l with body = fixpoint params l.body 64}
    | e -> Map.expr (Map.make ~expr:initialiser ~stmt:Fun.id ~type_:Fun.id ()) e
  in
  let rec variables (d : decl) : decl =
    match d with
    | Variable v -> Variable {v with init = initialiser v.init}
    | Template (ps, c, d) -> Template (ps, c, variables d)
    | Namespace (w, ds) -> Namespace (w, List.map variables ds)
    | d -> d
  in
  variables (Cpp_ir.Decl.map_bodies (fun s ss -> fixpoint s.params ss 64) d)

