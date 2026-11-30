(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Mapped identities held in a local.  See [local_storage.mli]. *)

open Names
module Plan = Base.Mapping_plan
module Op = Base.Mapping_operation

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type ty = Cpp_ir.Lowered.Type.t

(* The mapped head, its plan at the type arguments, the type of the local
   and the view template of a local holding a value of the declared type
   [t], where its mapping there declares [LocalStorage]. *)
let local_form (t : ty) =
  match Structured_operation.mapped_type t with
  | Some (g, tys) ->
    let plan = Plan.at (Plan.find g) tys in
    Option.map (fun (l : Plan.local) -> (g, plan, Plan.instantiate l.local_type tys, l.local_view)) plan.local
  | None -> None

(* The initialiser of a local holding the fresh identity [init] creates,
   and the arguments [init] evaluates, where [init] is a call of an
   operation declaring how ({!Structured_operation.lower_local}). *)
let local_initialiser plan (init : expr) =
  let initialised r tys args =
    if Base.Table.is_mapped_operation r && Base.Table.inline_custom_arity r = Some (List.length args) then
      Option.map (fun e -> (e, args)) (Structured_operation.lower_local r ~plan ~types:tys ~values:args)
    else None
  in
  match init with
  | Call (_, Entity (r, tys, Some {inline = Some _; _}), args) -> initialised r tys args
  (* An operation taking no argument is named, not called. *)
  | Entity (r, tys, Some {inline = Some _; _}) -> initialised r tys []
  | _ -> None

(* Whether the conversion [custom] takes a view of a value of [g]: the
   mapping's own conversion, or an operation's for an argument of [g]. *)
let converts_view_of g custom =
  GlobRef.CanOrd.equal custom g
  || Base.Table.is_mapped_operation custom
     && List.exists
          (fun (a : Op.argument) ->
            match a.view with Some c -> GlobRef.CanOrd.equal c.mapped g | None -> false)
          (Op.find custom).arguments

(** Whether a lambda runs only where it is written, inside the scope that
    made it, borrowing that scope: what it uses of the scope is used there,
    so a local it names outlives it. *)
let borrows_scope (l : Cpp_ir.Lowered.phase Cpp_ir.Expr.Lambda.t) =
  match l.capture with
  | Runs_in_place | Written (By_reference | Nothing) -> true
  | Stored | Written (By_copy _) -> false

(* Whether every occurrence of [x] in [ss] is the operand of a view
   conversion of [g], outside every lambda that may outlive its scope
   ({!borrows_scope}). *)
let only_viewed g x (ss : stmt list) =
  let ok = ref true in
  let in_lambda = ref false in
  let rec fe (e : expr) : expr =
    match e with
    | Local y when Id.equal x y ->
      ok := false;
      e
    | Foreign (Call, {custom; values = [Local y]; _}) when Id.equal x y ->
      if !in_lambda || not (converts_view_of g custom) then ok := false;
      e
    | Lambda l ->
      let saved = !in_lambda in
      in_lambda := saved || not (borrows_scope l);
      let e = Cpp_ir.Map.expr (rw ()) e in
      in_lambda := saved;
      e
    | _ -> Cpp_ir.Map.expr (rw ()) e
  and fs (s : stmt) : stmt = Cpp_ir.Map.stmt (rw ()) s
  and rw () = Cpp_ir.Map.make ~expr:fe ~stmt:fs ~type_:Fun.id () in
  List.iter (fun s -> ignore (fs s)) ss;
  !ok

let pieces text : Cpp_ir.Foreign.piece list =
  List.map
    (function
      | Cpp_ir.Foreign_template.Text s -> Cpp_ir.Foreign.Text s
      | Arg i -> Value i
      | _ -> CErrors.anomaly (Pp.str "Local_storage: a hole other than %value in a local view."))
    (Cpp_ir.Foreign_template.term_template text)

let replace_value text =
  let b = Buffer.create (String.length text) in
  let n = String.length text in
  let rec go i =
    if i >= n then ()
    else if i + 6 <= n && String.sub text i 6 = "%value" then (
      Buffer.add_string b "%a0";
      go (i + 6) )
    else (
      Buffer.add_char b text.[i];
      go (i + 1) )
  in
  go 0;
  Buffer.contents b

(* [ss] with each view conversion of [x] the local view [view] of [g]. *)
let respell g x view (ss : stmt list) =
  let text = replace_value view in
  let rec fe (e : expr) : expr =
    match e with
    | Foreign (Call, {values = [Local y]; _}) when Id.equal x y ->
      Foreign (Call, {custom = g; types = []; values = [Local y]; yields = None; pieces = pieces text})
    | _ -> Cpp_ir.Map.expr (rw ()) e
  and fs (s : stmt) : stmt = Cpp_ir.Map.stmt (rw ()) s
  and rw () = Cpp_ir.Map.make ~expr:fe ~stmt:fs ~type_:Fun.id () in
  List.map fs ss

(** Under [CRANE_CHECK_IR], the local [x] {!stmts} made of a value of [g]
    is only ever lent to a call, for the call: every occurrence of [x] in
    [ss] is the operand of its local view, which is an argument of a call
    (or of an operation's statement block), outside every lambda that may
    outlive its scope ({!borrows_scope}).  A view a callee takes is
    borrow-only, so nothing the call returns or keeps holds it; the local
    outlives every use. *)
let check_lent g x (ss : stmt list) =
  let bad = ref [] in
  let report what = bad := what :: !bad in
  let lent (e : expr) = match e with Foreign (Call, {custom; values = [Local y]; _}) -> Id.equal x y && GlobRef.CanOrd.equal custom g | _ -> false in
  let escaping = ref false in
  let rec fe (e : expr) : unit =
    match e with
    | Local y when Id.equal x y -> report "used other than through its view"
    | Call (_, f, args) ->
      fe f;
      List.iter (fun a -> if lent a then (if !escaping then report "lent under a lambda that may outlive it") else fe a) args
    | Foreign (Call, {values = [Local y]; _}) when Id.equal x y -> report "viewed other than as a call's argument"
    | Lambda l ->
      let saved = !escaping in
      escaping := saved || not (borrows_scope l);
      Cpp_ir.Children.expr v e;
      escaping := saved
    | _ -> Cpp_ir.Children.expr v e
  and fs (s : stmt) : unit =
    match s with
    | Foreign_block fb ->
      List.iter (fun a -> if lent a then (if !escaping then report "lent under a lambda that may outlive it") else fe a) fb.values
    | _ -> Cpp_ir.Children.stmt v s
  and v : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr = fe; stmt = fs; type_ = ignore} in
  List.iter fs ss;
  List.iter
    (fun what ->
      Base.Probe.violation "local storage"
        Pp.(str "the local " ++ Id.print x ++ str " of " ++ Printer.pr_global g ++ str " is " ++ str what ++ str "."))
    (List.sort_uniq compare !bad)

let traced = Option.has_some (Sys.getenv_opt "CRANE_TRACE_LOCAL_STORAGE")

(** The position of the argument a mapped operation [r] only writes
    through: an effectful operation returning a value, whose argument at
    that position is used to [Write], and none of whose facts reads,
    retains or releases what that argument holds, or does anything outside
    the program.  Such a call stores into the identity and nothing else
    observes it, unless something else reads the identity. *)
let blind_write_position r =
  if not (Base.Table.is_mapped_operation r) then None
  else
    let op = Op.find r in
    let names_arg (a : Op.argument) : Base.Mapping_descriptor.operation_fact -> bool = function
      | Reads_component p | Invalidates_views p -> String.equal p.path_argument a.name
      | Retains_argument (x, p) -> String.equal x a.name || String.equal p.path_argument a.name
      | Releases_identity x -> String.equal x a.name
      | External_effect _ -> true
      | Writes_component _ | Invalidates_element_borrows _ -> false
    in
    match (op.purity, op.result) with
    | Effectful, Return_value -> (
      match List.filter (fun (a : Op.argument) -> a.use = Write) op.arguments with
      | [a] when not (List.exists (names_arg a) op.facts) -> Some a.position
      | _ -> None )
    | _ -> None

(* Whether [s] is a call of an operation that only writes, through the
   argument {!blind_write_position} names, a view of [x], its other
   arguments {!Effects.effect_free}. *)
let blind_write_to fx x (s : stmt) =
  match s with
  | Expression (Call (_, Entity (r, _, Some {inline = Some _; _}), args)) -> (
    match blind_write_position r with
    | Some pos -> (
      match List.nth_opt args pos with
      | Some (Foreign (Call, {values = [Local y]; _})) when Id.equal x y ->
        List.for_all (Effects.effect_free fx) (List.filteri (fun i _ -> i <> pos) args)
      | _ -> false )
    | None -> false )
  | _ -> false

(** [ss] without the blind writes to [x] ({!blind_write_to}), where [x] is
    a local identity that nothing else in [ss] uses: such a local is only
    ever set, so it and every store into it are dead.  [None] where
    something else uses [x]. *)
let without_blind_writes fx x (ss : stmt list) =
  let rec drop (s : stmt) : stmt list =
    if blind_write_to fx x s then []
    else
      match s with
      | Block b -> [Block (List.concat_map drop b)]
      | While (c, b) -> [While (c, List.concat_map drop b)]
      | If i -> [If {i with then_ = List.concat_map drop i.then_; else_ = List.concat_map drop i.else_}]
      | Match (scrut, branches, default) ->
        let branches =
          List.map (fun (b : _ Cpp_ir.Stmt.Match.branch) -> {b with body = List.concat_map drop b.body}) branches
        in
        [Match (scrut, branches, Option.map (List.concat_map drop) default)]
      | s -> [s]
  in
  let ss' = List.concat_map drop ss in
  if Cpp_ir.Variables.mem x (Cpp_ir.Variables.free_in_body ss') then None else Some ss'

(* [ss] with each local identity only viewed held in a local, in a body of
   the declaration [fx] was made of. *)
let rec stmts fx (ss : stmt list) : stmt list =
  match ss with
  | [] -> []
  | (Bind_variable (x, Declare (t, b), init) as s) :: rest -> (
    let rest = stmts fx rest in
    match Option.bind (local_form t) (fun (g, plan, local, view) -> Option.map (fun i -> (g, local, view, i)) (local_initialiser plan init)) with
    | Some (g, local, view, (value, args)) when only_viewed g x rest -> (
      if traced then Printf.eprintf "local storage: %s\n%!" (Id.to_string x);
      match without_blind_writes fx x rest with
      | Some rest ->
        List.filter_map (fun a -> if Effects.effect_free fx a then None else Some (Expression a : stmt)) args @ rest
      | None ->
        let rest = respell g x view rest in
        if Base.Probe.checking () then check_lent g x rest;
        Bind_variable (x, Declare (local, b), value) :: rest )
    | _ -> fs fx s :: rest )
  | s :: rest ->
    let s = fs fx s in
    s :: stmts fx rest

and fs fx (s : stmt) : stmt = Cpp_ir.Map.stmt (rw fx) s
and fe fx (e : expr) : expr = Cpp_ir.Map.expr (rw fx) e
and rw fx = Cpp_ir.Map.make ~stmts:(stmts fx) ~expr:(fe fx) ~stmt:(fs fx) ~type_:Fun.id ()

let transform_decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let fx = Effects.of_decl d in
  Cpp_ir.Decl.map_bodies (fun _ body -> stmts fx body) d
