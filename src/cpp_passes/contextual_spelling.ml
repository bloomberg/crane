(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What a context states needs no spelling of its own.  See
    [contextual_spelling.mli]. *)

open Names
module It = Cpp_ir.Integer_type

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t

(* [ty] without the [const] a declaration may add, which converting to it
   ignores. *)
let rec unqualified (ty : ty) : ty = match ty with Const t -> unqualified t | t -> t

let same (a : ty) (b : ty) = try unqualified a = unqualified b with Invalid_argument _ -> false

(* A literal with a bare spelling: its own type, and the literal spelled
   bare.  A numeral whose mapping offers one ({!Cpp_ir.Grammar.Numeral.t}),
   at its typed mapping's canonical type; an integer of a [<cstdint>] type
   spelled with its macro, which a structured mapping folded to, whose
   value is an [int]; either as the whole of a structured mapping's
   body. *)
let rec contextual (e : expr) : (ty * expr) option =
  match e with
  | Mapped_operation (r, e) -> Option.map (fun (t, b) -> (t, (Mapped_operation (r, b) : expr))) (contextual e)
  | Numeral (r, ({bare = Some b; _} as n)) when Base.Mapping_plan.is_type_head r ->
    Some (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find r) [], Numeral (r, {n with text = b; bare = None}))
  | Literal (Integer (((I64 | U64) as t), v)) when It.fits I32 v -> Some (External (It.spelling t, []), Literal (Integer (I32, v)))
  | _ -> None

(* [e] spelled bare where it is a literal of type [ty] with a bare spelling. *)
let bare_at ty (e : expr) : expr = match contextual e with Some (t, b) when same t ty -> b | _ -> e

(* [e] spelled bare where it is a literal with a bare spelling. *)
let bare (e : expr) : expr = match contextual e with Some (_, b) -> b | None -> e

(* What is in scope: the type each local is declared at, the return type a
   [return] converts to, where it is stated, and the unit, whose plans state
   the parameter types of the functions it calls. *)
type scope = {
  locals : ty Id.Map.t;
  returns : ty option;
  unit : Unit_plan.Context.t;
}

let declare scope x ty = {scope with locals = Id.Map.add x ty scope.locals}
let hide scope x = {scope with locals = Id.Map.remove x scope.locals}

(* Whether [f] is the C++ function of a saturating operator. *)
let saturating f = List.exists (fun o -> String.equal f (Base.Mapping_term.saturating_callee o)) [Add_sat; Sub_sat; Mul_sat]

(* Whether a numeral of [r] is of type [ty]. *)
let literal_type r ty =
  Base.Mapping_plan.is_type_head r && same (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find r) []) ty

(* The type the value of [e] has, where it is known and [e] is not a literal
   with a bare spelling: a local's declared type, an arithmetic operator's on
   operands of that type (one of them may be such a literal), a shift's left
   operand's, a conversion's target, a call's stated result. *)
let rec value_type scope (e : expr) : ty option =
  match e with
  | Local x -> Id.Map.find_opt x scope.locals
  | Mapped_operation (_, e) -> value_type scope e
  | Binary ((Add | Subtract | Multiply | Divide | Modulo | Bit_and | Bit_or | Bit_xor), a, b) -> (
    let literal_of t e = match contextual e with Some (t', _) -> same t t' | None -> false in
    match (value_type scope a, value_type scope b) with
    | Some t, Some t' when same t t' -> Some t
    | Some t, None when literal_of t b -> Some t
    | None, Some t when literal_of t a -> Some t
    | _ -> None )
  | Binary ((Shift_left | Shift_right), a, _) -> value_type scope a
  | Integer_conversion (_, ty, _) -> Some ty
  | Call ({yields = Typed ty; _}, _, _) -> Some ty
  | Named_call (f, [ty], [_; _]) when saturating f -> Some ty
  | Named_call (f, [], [a; b]) when saturating f -> (
    match (value_type scope a, value_type scope b) with Some t, Some t' when same t t' -> Some t | _ -> None )
  | _ -> None

(* Whether an operand evidently has the type [ty]: a value of it, or a
   literal of it however it is spelled. *)
and evidently scope ty (e : expr) =
  match (value_type scope e, contextual e) with
  | Some t, _ -> same t ty
  | None, Some (t, _) -> same t ty
  | None, None -> ( match e with Numeral (r, _) | Mapped_operation (_, Numeral (r, _)) -> literal_type r ty | _ -> false )

(* [v] converted to a variable, a parameter or a return of type [ty]. *)
let converted_to ty v = bare_at ty v

(* The type a reference refers to; any other type. *)
let dereferenced (ty : ty) : ty = match ty with Reference (_, t) -> t | t -> t

(* A parameter's declared type as C++ spells it: a typed-mapped type its
   canonical type ({!Structured_operation.mapped_type}). *)
let spelled (ty : ty) : ty =
  match Structured_operation.mapped_type ty with
  | Some (g, tys) -> Base.Mapping_plan.cpp_type (Base.Mapping_plan.find g) tys
  | None -> ty

let local_type scope x = Id.Map.find_opt x scope.locals

(* Each context is decided on the operands as they were, not as this pass
   rewrote them: a bare literal no longer says what type it stands in. *)
let rec expr scope (e : expr) : expr =
  let sub = expr scope in
  match e with
  | Lambda l ->
    let inner =
      List.fold_left
        (fun s (ty, x) -> match x with Some x -> declare s x ty | None -> s)
        {scope with returns = l.return_type}
        l.params
    in
    Lambda (Cpp_ir.Map.lambda (rw inner) l)
  | Index (o, i) -> Index (sub o, bare (sub i))
  (* The raw pointer a counted pointer holds is its [get()]: every counted
     pointer a unit writes has one. *)
  | Call (_, Runtime Cpp_ir.Crane_rt.Raw, [Local x])
    when (match Option.map dereferenced (local_type scope x) with
          | Some (Shared_pointer _ | Const (Shared_pointer _)) -> true
          | _ -> false) ->
    Access_call (Dot, Local x, Id.of_string "get", [])
  | Foreign (use, fr) ->
    let fr = Cpp_ir.Map.foreign (rw scope) fr in
    let subscripts = Cpp_ir.Foreign.subscripts fr.pieces in
    Foreign (use, {fr with values = List.mapi (fun i v -> if List.mem i subscripts then bare v else v) fr.values})
  | Call (sg, (Entity (r, _, _) as f), args) when not (Base.Table.is_custom r) -> (
    let params =
      Option.bind (Core_plan.Callable_abi.lookup scope.unit.callables r) Core_plan.Callable_abi.signature
    in
    match params with
    | Some {params; _} when List.length params = List.length args ->
      Call (sg, f, List.map2 (fun p a -> converted_to (spelled (dereferenced p)) (sub a)) params args)
    | _ -> Cpp_ir.Map.expr (rw scope) e )
  | Binary (((Shift_left | Shift_right) as o), a, b) -> Binary (o, sub a, bare (sub b))
  | Binary (Assign, (Local x as l), v) -> (
    match local_type scope x with Some ty -> Binary (Assign, l, converted_to ty (sub v)) | None -> Binary (Assign, l, sub v) )
  | Binary
      ( ((Add | Subtract | Multiply | Divide | Modulo | Bit_and | Bit_or | Bit_xor | Less | Less_equal | Greater
         | Greater_equal | Equal | Not_equal) as o),
        a,
        b ) ->
    let a, b = operands scope a b in
    Binary (o, a, b)
  | Conditional (c, a, b) ->
    let a, b = operands scope a b in
    Conditional (sub c, a, b)
  | Named_call (f, [ty], [a; b]) when saturating f ->
    Named_call (f, (if evidently scope ty a && evidently scope ty b then [] else [ty]), [sub a; sub b])
  | _ -> Cpp_ir.Map.expr (rw scope) e

(* [a] and [b] rewritten, one of them spelled bare where it is a literal of
   the type the other, not such a literal, has. *)
and operands scope a b =
  let typed t e = match value_type scope e with Some t' -> same t t' | None -> false in
  match (contextual a, contextual b) with
  | Some (t, a'), None when typed t b -> (a', expr scope b)
  | None, Some (t, b') when typed t a -> (expr scope a, b')
  | _ -> (expr scope a, expr scope b)

and stmt scope (s : stmt) : stmt =
  match s with
  | Bind_variable (x, (Declare (ty, _) as b), v) | Bind_variable (x, (Declare_static ty as b), v) ->
    Bind_variable (x, b, converted_to ty (expr scope v))
  | Bind_variable (x, Existing, v) -> (
    let v = expr scope v in
    match local_type scope x with
    | Some ty -> Bind_variable (x, Existing, converted_to ty v)
    | None -> Bind_variable (x, Existing, v) )
  | Assign ((Local x as l), v) -> (
    let v = expr scope v in
    match local_type scope x with Some ty -> Assign (l, converted_to ty v) | None -> Assign (l, v) )
  | Return (Some v) -> (
    let v = expr scope v in
    match scope.returns with Some ty -> Return (Some (converted_to ty v)) | None -> Return (Some v) )
  | Match (scrutinee, branches, default) ->
    let branch (b : _ Cpp_ir.Stmt.Match.branch) =
      let inner =
        List.fold_left
          (fun s (f : _ Cpp_ir.Stmt.Match.field_binding) -> declare s f.name f.type_)
          (match b.var with Some x -> hide scope x | None -> scope)
          b.field_bindings
      in
      {b with extra_conditions = List.map (expr inner) b.extra_conditions; body = stmts inner b.body}
    in
    Match ({scrutinee with expr = expr scope scrutinee.expr}, List.map branch branches, Option.map (stmts scope) default)
  | Custom_match m ->
    let branch (b : _ Cpp_ir.Stmt.Custom_match.branch) =
      let inner = List.fold_left (fun s (p : _ Cpp_ir.Stmt.Custom_match.param) -> declare s p.name p.type_) scope b.params in
      {b with body = stmts inner b.body}
    in
    Custom_match {m with scrutinee = expr scope m.scrutinee; branches = List.map branch m.branches}
  | If_declaration i ->
    If_declaration
      {i with init = expr scope i.init; then_ = stmts (declare scope i.name i.type_) i.then_; else_ = stmts scope i.else_}
  | For_range (x, e, b) -> For_range (x, expr scope e, stmts (hide scope x) b)
  | While_declaration w ->
    let inner = declare scope w.name w.type_ in
    While_declaration {w with init = expr scope w.init; body = stmts inner w.body}
  | s -> Cpp_ir.Map.stmt (rw scope) s

(* A statement's declaration is in scope for the statements after it. *)
and stmts scope (ss : stmt list) : stmt list =
  match ss with
  | [] -> []
  | s :: rest ->
    let s' = stmt scope s in
    let scope =
      match s with
      | Bind_variable (x, (Declare (ty, _) | Declare_static ty), _) | Declare (x, ty, _) | Declare_value_initialized (x, ty)
        ->
        declare scope x ty
      | _ -> List.fold_left hide scope (Cpp_ir.Variables.declared_here s)
    in
    s' :: stmts scope rest

and rw scope = Cpp_ir.Map.make ~stmts:(stmts scope) ~expr:(expr scope) ~stmt:(stmt scope) ~type_:Fun.id ()

let transform_decl unit (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
  let empty = {locals = Id.Map.empty; returns = None; unit} in
  let d =
    Cpp_ir.Decl.map_bodies
      (fun (sg : _ Cpp_ir.Decl.signature) body ->
        stmts (List.fold_left (fun s (x, ty) -> declare s x ty) {empty with returns = Some sg.return_type} sg.params) body )
      d
  in
  (* A global variable's initialiser. *)
  let rec decl (d : Cpp_ir.Lowered.Decl.t) : Cpp_ir.Lowered.Decl.t =
    match d with
    | Variable v -> Variable {v with init = converted_to v.type_ (expr empty v.init)}
    | Template (ps, c, inner) -> Template (ps, c, decl inner)
    | Namespace (w, ds) -> Namespace (w, List.map decl ds)
    | d -> d
  in
  decl d
