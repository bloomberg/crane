(** Erasure decisions, and the passes that finish a declaration after the
    seam.

    A value that crosses into a [std::any] has to be read back out at the shape
    it was written in, and how to do that is not always knowable when the cast
    is built: a pair whose components were boxed one at a time is physically a
    [pair<any, any>] however concrete its type says it is, and a cast whose
    target is an associated type of a type-class instance cannot be resolved
    until C++ instantiates the instance.  [crane_any_cast] in
    [theories/cpp/crane_fn.h] handles both by deferring to [if constexpr].

    Translation builds boxes and casts ({!converting_ctor},
    {!unbox}); which caster a cast is written with is decided once, after the
    seam, over CppIR ({!resolve_casts}), so the printer only spells out what
    the program already says.

    This module is also the single home for the question "is this type spelled
    [std::any]" ({!is_any_shaped}). *)

open Names

(** {2 Axiom types}

    A Rocq axiom has no computational content, so its type extracts to
    [std::any].  The classification is global to a session — the registry is
    populated from each unit's declarations before anything about the unit
    is planned ({!Emit.Files.prepare_structure}) and read here: a function whose
    type mentions one is never [constexpr], since it may call a throwing
    axiom stub ({!decide_constexpr}). *)

let axiom_type_refs : unit Core.Ref.User.Tbl.t = Core.Ref.User.Tbl.create 16

(** Register a GlobRef as an axiom type. *)
let register_axiom_type (r : GlobRef.t) = Core.Ref.User.Tbl.replace axiom_type_refs r ()

(** Whether a GlobRef has been registered as an axiom type. *)
let is_axiom_type_ref (r : GlobRef.t) = Core.Ref.User.Tbl.mem axiom_type_refs r

(** {2 The boxedness oracle} *)

open Cpp_ir.Grammar

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t
type phase = Cpp_ir.Lowered.phase

module Map = Cpp_ir.Map
module Types = Cpp_ir.Types

(** Names introduced by [using X = std::any;].  Populated as declarations are
    walked, in the order they are emitted, so an alias is visible exactly where
    C++ would see it. *)
let any_type_aliases : Id.Set.t ref = Unit_plan.Cpp_state.owned_ref Id.Set.empty

(** The member aliases the struct being walked declares.  A type-level
    declaration whose body erased -- a higher-kinded class field [memM] among
    them -- is spelled through its file-scope alias, [using memM = std::any];
    inside an instance struct the same name is that struct's own alias
    ([natMMP::memM<A> = A]) and says nothing about a box. *)
let member_aliases : Id.Set.t ref = ref Id.Set.empty

let alias_name = function
  | GlobRef.ConstRef c -> Some (Label.to_id (Constant.label c))
  | _ -> None

(** [is_any_shaped ty] — [ty] is spelled [std::any] in the generated code,
    whether directly, through a type modifier, through an alias introduced by a
    [using] declaration, or because it is an axiom type. *)
let rec is_any_shaped : type p. p Cpp_ir.Type.t -> bool = function
  | Any | Erased _ | Obligation Opaque_type -> true
  | Const inner | Reference (_, inner) | In_namespace (_, inner) -> is_any_shaped inner
  | Named (id, []) -> Id.Set.mem id !any_type_aliases
  | Entity_application (g, _, _)
    when Base.Table.is_erased_type_const g
         && ( match alias_name g with
            | Some id -> not (Id.Set.mem id !member_aliases)
            | None -> false ) ->
    true
  | Entity_application (GlobRef.ConstRef c, _, _) ->
    is_axiom_type_ref (GlobRef.ConstRef c)
    || ( try
           let t = Base.Table.find_type (GlobRef.ConstRef c) in
           t = Core.Type.Unknown || t = Core.Type.Axiom
         with Not_found -> false )
  | _ -> false

(** Each unresolved type variable in [ty] spelled [std::any], so that a cast
    target has a C++ spelling. *)
let resolve_tvars_to_any (ty : ty) = Types.map (function Variable (Index (_, None)) -> Any | t -> t) ty

(** Each leaf of [ty] erased, the containers it is made of kept: the cast
    target of an erased container field. *)
let rec erase_type_to_any : ty -> ty = function
  | Entity_application (g, args, ns) when args <> [] -> Entity_application (g, List.map erase_type_to_any args, ns)
  | In_namespace (ns_g, inner) -> In_namespace (ns_g, erase_type_to_any inner)
  | _ -> Any

(** [erased_list_shape ty] -- see [cpp_erasure.mli]. *)
let erased_list_shape (ty : ty) =
  let rec go : ty -> (GlobRef.t * ty) option = function
    | In_namespace (ns_g, t) -> (
      match go t with Some (g, t') -> Some (g, In_namespace (ns_g, t')) | None -> None )
    | Entity_application (g, [elem], _) when Base.Type_util.is_list_global g && not (Types.prints_as_any elem) ->
      Some (g, Entity_application (g, [Any], []))
    | _ -> None
  in
  go ty

(** The instance parameter a type is qualified under, if any. *)
let rec instance_dependent : ty -> (Id.t * GlobRef.t) option = function
  | Member (base, _) | Apply (base, _) -> instance_dependent base
  | Instance (id, class_ref) -> Some (id, class_ref)
  | _ -> None

(** [needs_deep_recovery ty] — recovering a [ty] from a box needs the tolerant
    caster rather than a plain [std::any_cast].  A pair with a concrete
    component may have had its components boxed one at a time, so the box holds
    [pair<any, any>] and each component has to be recovered in turn.  An
    all-erased pair is stored as itself and needs no such walk. *)
let needs_deep_recovery : ty -> bool = function
  | Entity_application (g, ([_; _] as args), _) ->
    Base.Type_util.is_prod_global g && List.exists (fun a -> not (is_any_shaped a)) args
  | _ -> false

(** [boxed_whole_readable ty] — [ty] is a callable that may have been boxed
    whole ([crane_erase_fn]'s curried [crane::fn<crane::obj(crane::obj)>]),
    which the tolerant caster reads at [ty]'s signature: any signature with
    an argument but the boxed convention's own. *)
let boxed_whole_readable : ty -> bool = function
  | Function ((_ :: _ as dom), cod) -> not (is_any_shaped cod && List.for_all is_any_shaped dom)
  | _ -> false

(** [tolerant ty] — a cast to [ty] cannot be resolved now and must defer to
    [crane_any_cast].  A bare type variable is one: instantiated at
    [std::any] -- [trigger]'s answer type under an erased interpretation --
    a plain [std::any_cast<std::any>] looks for a box inside the box. *)
let tolerant (ty : ty) =
  instance_dependent ty <> None || needs_deep_recovery ty
  || match ty with Variable _ -> true | _ -> boxed_whole_readable ty

(** [is_method n] -- [n] is rendered as a member function: one the registry
    found in its up-front scan, which every candidate a render collects is
    ({!Core_plan.Method_registry.planned_candidate}). *)
let is_method (n : GlobRef.t) : bool = Unit_plan.Cpp_state.is_registered_method n <> None

(** [returns_a_box e] -- [e] is a call whose result is declared [std::any], so
    reading it at a concrete type needs a cast.  Method results are the only
    boxed-return positions the registry tracks; an application through the
    erased convention counts too, since that convention hands back a box. *)
let returns_a_box : expr -> bool = function
  | Access_call (Arrow, Entity (n, _, _), _, _) -> Unit_plan.Cpp_state.method_returns_any n
  | Call (_, Entity (n, _, _), _) when is_method n -> Unit_plan.Cpp_state.method_returns_any n
  | Call (_, Project (_, n, _), _) -> Unit_plan.Cpp_state.method_returns_any n
  | Erased_call _ -> true
  | _ -> false

(** [castable_to ty] -- [ty] names something [any_cast] can ask for.  A type
    variable or an unresolved type does not. *)
let rec castable_to : ty -> bool = function
  | Variable _ -> false
  | Obligation _ | Any | Auto -> false
  | Const inner -> castable_to inner
  | Entity_application (GlobRef.ConstRef _, _, _) -> false
  | _ -> true

(** {2 Rewriting} *)

(** The rewrite applying [expr], [stmt] and [type_] to each child. *)
let rewriter ?stmts ~expr ~stmt ~type_ () : phase Map.t = Map.make ?stmts ~expr ~stmt ~type_ ()

let same_type (t : ty) = t

(** A call of [f] on [args], with nothing known of its signature. *)
let call (f : expr) (args : expr list) : expr =
  Call ({yields = Deduced Unannotated; params = Unknown; constructs = None; occurrence = None}, f, args)

let lambda_needs_capture = Cpp_ir.Variables.lambda_needs_capture

(** Whether [e] holds a lambda that captures, read off the captures as
    written down ({!decide_captures}). *)
let rec expr_contains_capturing_lambda (e : expr) : bool =
  match e with
  | Lambda {capture = Written Nothing; body; _} -> List.exists stmt_contains_capturing_lambda body
  | Lambda {capture = Written (By_reference | By_copy _); _} -> true
  | Lambda {capture = Runs_in_place | Stored; _} ->
    invalid_arg "Erasure.expr_contains_capturing_lambda: a capture not written down"
  | _ ->
    let exception Found in
    ( try
        Cpp_ir.Subterms.expr
          ~expr:(fun e' -> if expr_contains_capturing_lambda e' then raise Found)
          ~stmts:(fun stmts -> if List.exists stmt_contains_capturing_lambda stmts then raise Found)
          e;
        false
      with Found -> true )

and stmt_contains_capturing_lambda (s : stmt) : bool =
  let exception Found in
  try
    Cpp_ir.Subterms.stmt
      ~expr:(fun e -> if expr_contains_capturing_lambda e then raise Found)
      ~stmts:(fun stmts -> if List.exists stmt_contains_capturing_lambda stmts then raise Found)
      s;
    false
  with Found -> true

(** {2 Casts} *)

(** The printable phase of a declaration: a lowered declaration whose every
    type has the representation it is written with.  {!materialise} is its
    only producer. *)
type settled = decl

(** Record any [std::any] alias a declaration introduces, so that later casts
    in the same emission order can see it. *)
let note_alias id ty = if is_any_shaped ty then any_type_aliases := Id.Set.add id !any_type_aliases

(** [applies_erased_callee e] -- [e] applies a callable that was recovered
    from a box, so its result is a box too however concrete the position it
    lands in is. *)
let applies_erased_callee : expr -> bool = function Erased_call _ -> true | _ -> false

(** [boxed_var boxed e] -- [e] reads a binder that is declared [std::any]. *)
let rec boxed_var boxed : expr -> bool = function
  | Local id -> Id.Set.mem id boxed
  | Move e -> boxed_var boxed e
  | _ -> false

(** [converting_ctor ty args] -- see [cpp_erasure.mli]. *)
let converting_ctor (ty : ty) (args : expr list) : expr =
  match args with
  | [inner] when Types.prints_as_any ty ->
    (* Boxing a box is two sites each believing they owned the boundary; the
       inner value would then be unreachable, because the consumer casts once.
       Re-box what was inside instead. *)
    let inner = match inner with Box (_, x) -> x | x -> x in
    Box (ty, inner)
  | _ -> Converting_construct (ty, args)

(** [empty_box] -- see [cpp_erasure.mli]. *)
let empty_box : expr = converting_ctor Any []

(** [unbox ty e] -- see [cpp_erasure.mli]. *)
let unbox (ty : ty) (e : expr) : expr =
  match e with
  (* [any_cast] to an erased type does not unwrap the box: it asks whether the
     box holds a *further* box, and throws when it does not. *)
  | _ when Types.prints_as_any ty -> e
  (* A cast applied straight to a box built here is dead work. *)
  | Box (_, inner) -> inner
  (* Nor is a closure built here a box: [std::any_cast] would wrap it in a
     [std::any] holding the closure type and throw -- a definitional
     instance [:= @id lit], eta-expanded, read back at [Endo<lit>]. *)
  | Lambda _ -> e
  | _ -> Any_cast (ty, e)

(** [unbox_tolerant ty e] -- see [cpp_erasure.mli]. *)
let unbox_tolerant (ty : ty) (e : expr) : expr =
  match e with Box (_, inner) -> inner | Lambda _ -> e | _ -> Tolerant_any_cast (ty, e)

(* [boxed] is the set of binders in scope whose declared type is [std::any].
   It is threaded through the walk so that a binder is boxed exactly where
   C++ would see its declaration.  [resolve_stmt]'s [ret] is the enclosing
   lambda's declared return type, or [None] outside one. *)
let rec resolve_expr boxed (e : expr) : expr =
  match e with
  | Any_cast (ty, inner) ->
    let inner = resolve_expr boxed inner in
    if is_any_shaped ty then
      (* Casting a box to [std::any] is the identity, not a cast: [any_cast]
         would look for a further [std::any] stored inside and throw. *)
      inner
    else if tolerant ty then Tolerant_any_cast (ty, inner)
    else Any_cast (ty, inner)
  | Lambda l ->
    let boxed =
      List.fold_left
        (fun acc (ty, id_opt) -> match id_opt with Some id when is_any_shaped ty -> Id.Set.add id acc | _ -> acc)
        boxed l.params
    in
    Lambda {l with body = List.map (resolve_stmt ~ret:l.return_type boxed) l.body}
  | _ ->
    Map.expr
      (rewriter ~expr:(resolve_expr boxed) ~stmt:(resolve_stmt ~ret:None boxed) ~type_:same_type ())
      e

and resolve_stmt ?(ret = None) boxed (s : stmt) : stmt =
  (match s with Local_type_alias (id, ty) -> note_alias id ty | _ -> ());
  match s with
  (* A lambda that returns one of its own boxed parameters has to unbox it to
     reach the declared return type -- [std::function<uint64_t(std::any)>]
     does not compile otherwise.  Only a bare parameter: an any-returning call
     in the same position is already correctly typed in loopified bodies, and
     casting it would silently change the value (regression:
     tests/regression/loopify_variant_self_assign and friends). *)
  | Return (Some e)
    when (match ret with Some t -> castable_to t | None -> false) && (boxed_var boxed e || applies_erased_callee e) ->
    let t = resolve_tvars_to_any (Option.get ret) in
    Return (Some (resolve_expr boxed (Any_cast (t, e))))
  | Custom_match m ->
    let branches =
      List.map
        (fun (b : phase Custom_match.branch) ->
          let boxed =
            List.fold_left
              (fun acc (p : phase Custom_match.param) -> if is_any_shaped p.type_ then Id.Set.add p.name acc else acc)
              boxed b.params
          in
          {b with body = List.map (resolve_stmt ~ret boxed) b.body} )
        m.branches
    in
    Custom_match {m with scrutinee = resolve_expr boxed m.scrutinee; branches}
  | _ -> Map.stmt (rewriter ~expr:(resolve_expr boxed) ~stmt:(resolve_stmt ~ret boxed) ~type_:same_type ()) s

let resolve_expr = resolve_expr Id.Set.empty
let resolve_stmt = resolve_stmt ~ret:None Id.Set.empty
let resolving = rewriter ~expr:resolve_expr ~stmt:resolve_stmt ~type_:same_type ()

let rec resolve_field ((f, vis, tag) as field : phase Field.member) : phase Field.member =
  match f with
  | Nested_type_alias ([], id, ty) ->
    note_alias id ty;
    field
  | Nested_struct (id, fields) -> (Nested_struct (id, List.map resolve_field fields), vis, tag)
  | _ -> Map.member resolving field

let rec resolve_casts (d : settled) : settled =
  match d with
  (* Spelled out rather than left to [Map.decl] only where the alias registry
     has to see a field, or where the recursion must be into [resolve_casts]
     itself so that it does. *)
  | Template (tps, constr, inner) ->
    let inner = resolve_casts inner in
    Template (tps, Option.map resolve_expr constr, inner)
  | Namespace (r, decls) -> Namespace (r, List.map resolve_casts decls)
  | Struct s ->
    let declared =
      List.fold_left
        (fun acc ((f, _, _) : phase Field.member) ->
          match f with Nested_type_alias (_, id, _) -> Id.Set.add id acc | _ -> acc )
        Id.Set.empty s.fields
    in
    let saved = !member_aliases in
    member_aliases := Id.Set.union declared saved;
    let fields =
      Fun.protect ~finally:(fun () -> member_aliases := saved) (fun () -> List.map resolve_field s.fields)
    in
    Struct {s with fields}
  (* A constant initialised from a boxed call has to unbox to reach its own
     declared type; saying it in the program means the cast goes through the
     normalisation above like every other one. *)
  | Variable ({type_ = ty; init = e; _} as a) when returns_a_box e && castable_to ty ->
    Variable {a with init = resolve_expr (unbox (resolve_tvars_to_any ty) e)}
  | _ -> Map.decl resolving d

(** {2 Reading boxed values}

    A value in a [std::any] is read back at a known type by an explicit
    {!Cpp_ir.Grammar.Expr.Unbox}.  Which binders hold boxes is read off their
    declared types -- a parameter, lambda parameter, match binding or
    custom-match branch parameter typed [std::any] -- and a custom pair match
    on a boxed scrutinee says that its branch parameters are boxed too,
    holding values of their declared types.  Reads are then made explicit
    where the context expects a concrete type: a custom template's argument
    or scrutinee, and every use of a branch parameter that holds a known type
    in a box. *)

type reads = {
  boxed : Id.Set.t;  (** binders holding a [std::any] *)
  stored : ty Id.Map.t;
      (** binders holding a value of this type in a box: read at it on every
          use *)
}

let no_reads = {boxed = Id.Set.empty; stored = Id.Map.empty}

let with_boxed_params r params =
  { r with
    boxed = List.fold_left (fun acc (id, ty) -> if is_any_shaped ty then Id.Set.add id acc else acc) r.boxed params }

let rec is_boxed_binder r : expr -> bool = function
  | Local id -> Id.Set.mem id r.boxed && not (Id.Map.mem id r.stored)
  | Move e -> is_boxed_binder r e
  | _ -> false

(* [read_as r original e expected] -- [e], the rewritten [original], read at
   [expected] where [original] is a box and [expected] is concrete. *)
let read_as r original (e : expr) expected : expr =
  if (returns_a_box original || is_boxed_binder r original) && castable_to expected then
    Unbox (To (resolve_tvars_to_any expected), e)
  else e

(* A use of a binder holding a value of type [ty] in a box. *)
let read_stored id (ty : ty) : expr =
  let resolved = resolve_tvars_to_any ty in
  match erased_list_shape resolved with
  | Some (g, flat) ->
    (* A custom list's erased shape is a deque of bare boxes; a converting
       read would re-box it.  Another list converts from its flat form. *)
    if Base.Table.is_custom g then Unbox (To flat, Local id) else Unbox (List (resolved, flat), Local id)
  | None -> (
    match ty with
    | Member _ | Entity_application (GlobRef.ConstRef _, _, _) -> Unbox (Or_keep ty, Local id)
    | _ -> Unbox (To resolved, Local id) )

let rec reads_expr r (e : expr) : expr =
  let ex = reads_expr r in
  match e with
  | Local id when Id.Map.mem id r.stored -> read_stored id (Id.Map.find id r.stored)
  (* The cast already names the type; the binder is read bare inside it. *)
  | Any_cast (_, Local id) when Id.Map.mem id r.stored -> e
  | Lambda l ->
    let r' = with_boxed_params r (List.filter_map (fun (ty, id) -> Option.map (fun id -> (id, ty)) id) l.params) in
    Map.expr (reads r') e
  | Call (res, (Entity (_, _, Some {inline = Some {form = Templated; _}; _}) as f), args) ->
    let expected = match res.params with Types ts -> ts | Unknown -> [] in
    let arg i a = match List.nth_opt expected i with Some exp -> read_as r a (ex a) exp | None -> ex a in
    let args = List.mapi arg args in
    Call (res, ex f, args)
  | _ -> Map.expr (reads r) e

and reads_stmt r (s : stmt) : stmt =
  let ex = reads_expr r and st = reads_stmt r in
  match s with
  | Match (scrut, branches, default) ->
    let branch (b : phase Match.branch) =
      let r' =
        with_boxed_params r (List.map (fun (fb : phase Match.field_binding) -> (fb.name, fb.type_)) b.field_bindings) in
      {b with body = List.map (reads_stmt r') b.body}
    in
    let default = Option.map (List.map st) default in
    let branches = List.map branch branches in
    Match ({scrut with expr = ex scrut.expr}, branches, default)
  | Custom_match m -> reads_custom_match r m
  | _ -> Map.stmt (reads r) s

and reads r = rewriter ~expr:(reads_expr r) ~stmt:(reads_stmt r) ~type_:same_type ()

(* A custom match.  A pair match on a boxed scrutinee reads the pair at
   [pair<any, any>] -- what a boxed pair holds -- so its type arguments are
   [std::any] and its branch parameters are boxes. *)
and reads_custom_match r (m : phase Custom_match.t) : stmt =
  let typ = m.return_type and scrut = m.scrutinee in
  let tokens = Cpp_ir.Foreign_template.match_template m.template in
  let prod_of : ty -> GlobRef.t option = function
    | Entity_application (g, _, _) when Base.Type_util.is_prod_global g -> Some g
    | _ -> None
  in
  let erased_pair g : ty = Entity_application (g, [Any; Any], []) in
  let scrut_boxed = match scrut with Local id -> Id.Set.mem id r.boxed | _ -> false in
  let known_prod =
    match scrut with
    | Any_cast (ty, _) when prod_of ty <> None -> prod_of ty
    | _ -> (
      match typ with Entity_application (g, _ :: _, _) when Base.Type_util.is_prod_global g -> Some g | _ -> prod_of typ )
  in
  let preset =
    match scrut with
    | Any_cast (ty, _) -> prod_of ty <> None
    | Local _ when scrut_boxed -> (
      match typ with Entity_application (g, _ :: _, _) -> Base.Type_util.is_prod_global g | _ -> false )
    | _ -> false
  in
  let has_scrut = List.mem Cpp_ir.Foreign_template.Scrut tokens in
  let effective, at_scrut =
    match (scrut, typ) with
    | Local _, Entity_application (g, _ :: _, _) when scrut_boxed && Base.Type_util.is_prod_global g ->
      (erased_pair g, true)
    | Local _, _ when scrut_boxed ->
      if Base.Type_util.is_prod_global m.inductive then
        ((match known_prod with Some g -> erased_pair g | None -> typ), true)
      else (typ, false)
    | Any_cast (ty, _), _ when prod_of ty <> None -> (erased_pair (Option.get (prod_of ty)), true)
    | _ -> (typ, false)
  in
  let overridden = preset || (has_scrut && at_scrut) in
  (* The type arguments a template spells before its scrutinee are read
     before the override is known, unless it was known from the start. *)
  let ty_arg_before_scrut =
    let rec go = function
      | [] -> false
      | Cpp_ir.Foreign_template.Scrut :: _ -> false
      | (Cpp_ir.Foreign_template.Ty_arg _ | Cpp_ir.Foreign_template.Elem _) :: _ -> true
      | _ :: rest -> go rest
    in
    go tokens
  in
  let type_args =
    if overridden && (preset || not ty_arg_before_scrut) then List.map (fun _ : ty -> Any) m.type_args
    else m.type_args
  in
  let scrut' = if has_scrut then read_as r scrut (reads_expr r scrut) effective else scrut in
  let scrut_is_cast_pair =
    match scrut with Any_cast (Entity_application (g, _, _), _) -> Base.Type_util.is_prod_global g | _ -> false
  in
  let branch (b : phase Custom_match.branch) : phase Custom_match.branch =
    let r' = with_boxed_params r (List.map (fun (p : phase Custom_match.param) -> (p.name, p.type_)) b.params) in
    let r' =
      if overridden || scrut_is_cast_pair then
        List.fold_left
          (fun r' ({name = id; type_ = ty; _} : phase Custom_match.param) ->
            let is_pair = match ty with Entity_application (g, _ :: _, _) -> Base.Type_util.is_prod_global g | _ -> false in
            if is_any_shaped ty || is_pair then {r' with boxed = Id.Set.add id r'.boxed}
            else
              let erased : ty =
                match ty with
                | Entity_application (g, args, ns) when args <> [] ->
                  Entity_application (g, List.map erase_type_to_any args, ns)
                | In_namespace (g, inner) -> In_namespace (g, erase_type_to_any inner)
                | t -> t
              in
              {r' with stored = Id.Map.add id erased r'.stored} )
          r' b.params
      else r'
    in
    {b with body = List.map (reads_stmt r') b.body}
  in
  Custom_match {m with scrutinee = scrut'; type_args; branches = List.map branch m.branches}

let reads_method r (m : phase Method.t) =
  let r' = with_boxed_params {r with boxed = Id.Set.empty} m.params in
  {m with body = List.map (reads_stmt r') m.body}

let rec reads_decl (d : settled) : settled =
  match d with
  | Template (tps, c, inner) -> Template (tps, c, reads_decl inner)
  | Namespace (r, ds) -> Namespace (r, List.map reads_decl ds)
  | Function ({shape = Definition (params, body); _} as f) ->
    let r = with_boxed_params no_reads params in
    Function {f with shape = Definition (params, List.map (reads_stmt r) body)}
  | _ -> (
    let rec field ((f, vis, tag) : phase Field.member) : phase Field.member =
      let f : phase Field.t =
        match f with
        | Method m -> Method (reads_method no_reads m)
        | Out_of_line_declaration (Method m) -> Out_of_line_declaration (Method (reads_method no_reads m))
        | Nested_struct (id, fs) -> Nested_struct (id, List.map field fs)
        | f -> f
      in
      (f, vis, tag)
    in
    match d with
    | Struct s -> Struct {s with fields = List.map field s.fields}
    | Merged_struct_members s -> Merged_struct_members {s with fields = List.map field s.fields}
    | Member_definition ({member = Method m; _} as md) ->
      Member_definition {md with member = Method (reads_method no_reads m)}
    | d -> Map.decl (reads no_reads) d )

let lower_boxed_reads (d : settled) : settled = reads_decl d

(** {2 Supplying template arguments} *)

(* [tys] extended with [std::any] for each argument past its end that a
   template parsed into [tokens] names. *)
let supplied tokens (tys : ty list) =
  let missing = Cpp_ir.Foreign_template.type_arity tokens - List.length tys in
  if missing > 0 then tys @ List.init missing (fun _ : ty -> Any) else tys

(* A mapped type takes its arguments as the printer reads them: a mapping
   that does not say where they go takes those it is given
   ({!Cpp_ir.Foreign_template.custom_template_with_args}).  A type constructor named
   unapplied is left as it is: the printer names it by the arguments it has,
   positionally. *)
let rec supply_type_args (t : ty) : ty =
  Types.rewrite
    (fun (t : ty) ->
      match t with
      | Type_constructor _ -> Some t
      | Entity_application (r, tys, args) when Base.Table.to_inline r -> (
        match Base.Table.find_custom_opt r with
        | Some s ->
          let tokens =
            Cpp_ir.Foreign_template.term_template (Cpp_ir.Foreign_template.custom_template_with_args s (List.length tys)) in
          Some (Entity_application (r, supplied tokens (List.map supply_type_args tys), args))
        | None -> None )
      | _ -> None )
    t

(* [%ret] spells the type a call yields: only a template applied as a call
   has one, and only where translation recorded it.  Refused here, before
   anything is printed, wherever it has none. *)
let names_ret text = List.mem Cpp_ir.Foreign_template.Ret (Cpp_ir.Foreign_template.term_template text)

let refuse_ret r why =
  CErrors.user_err Pp.(str "Crane: the mapping " ++ GlobRef.print r ++ str " names %ret" ++ str why)

let in_block = " in a block template."

let check_ret : expr -> unit = function
  | Call (res, Entity (r, _, Some {inline = Some tmpl; _}), _) when names_ret tmpl.text -> (
    match (tmpl.form, res.yields) with
    | Templated, Typed _ -> ()
    | Templated, _ -> refuse_ret r ", but the type its call yields is not known here."
    | (Block | Bare_callee), _ -> refuse_ret r in_block )
  | Entity (r, _, Some {inline = Some {form = Block; text; _}; _}) when names_ret text -> refuse_ret r in_block
  | _ -> ()

(** The text of a custom match's template, as its scrutinee is held. *)
let custom_match_text (m : phase Custom_match.t) =
  match m.hold with
  | Owned when Cpp_ir.Foreign_template.structured_binding m.template <> None -> Cpp_ir.Foreign_template.bound_by_value m.template
  | Owned | Borrowed -> m.template

let supply_template_args (d : settled) : settled =
  let rec fe (e : expr) : expr =
    check_ret e;
    match e with
    | Entity (r, tys, (Some {inline = Some tmpl; _} as ci)) ->
      Entity (r, supplied (Cpp_ir.Foreign_template.term_template tmpl.text) (List.map supply_type_args tys), ci)
    | e -> Map.expr (rw ()) e
  and fs (s : stmt) : stmt =
    match Map.stmt (rw ()) s with
    | Foreign_block b ->
      if names_ret b.template then refuse_ret b.custom in_block;
      Foreign_block {b with type_args = supplied (Cpp_ir.Foreign_template.term_template b.template) b.type_args}
    | Custom_match c ->
      let tokens = Cpp_ir.Foreign_template.match_template (custom_match_text c) in
      Custom_match {c with type_args = supplied tokens c.type_args}
    | s -> s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:supply_type_args () in
  Map.decl (rw ()) d

(** {2 Instantiating mappings} *)

(** Whether [ty] recurses through a container with a [BoxedComponent]
    wrapper. *)
let rec recurses_boxed : ty -> bool = function
  | Entity_application (r, args, _) | Foreign {custom = r; types = args; _} ->
    Base.Table.is_boxed_recursive_ind r || List.exists recurses_boxed args
  | In_namespace (_, t) -> recurses_boxed t
  | _ -> false

(* The inductive whose mapping a constructor's text belongs to, where a
   [BoxedComponent] box is declared. *)
let container_of = function GlobRef.ConstructRef (ind, _) -> GlobRef.IndRef ind | r -> r

let wrapper_pieces wrapper : Cpp_ir.Foreign.wrapper_piece list =
  List.map
    (function
      | Cpp_ir.Foreign_template.Text s -> Cpp_ir.Foreign.Wrapper_text s
      | Ty_arg 0 | Elem 0 -> Wrapper_element
      | Ty_arg i -> Wrapper_text (Printf.sprintf "%%t%d" i)
      | Elem i -> Wrapper_text (Printf.sprintf "%%elem%d" i)
      | _ -> CErrors.anomaly (Pp.str "wrapper_pieces: a wrapper is a type template") )
    (Cpp_ir.Foreign_template.type_template wrapper)

let foreign_pieces ~element tokens : Cpp_ir.Foreign.piece list =
  List.map
    (function
      | Cpp_ir.Foreign_template.Text s -> Cpp_ir.Foreign.Text s
      | Ty_arg i -> Type_argument i
      | Elem i -> Element (i, element i)
      | Arg i -> Value i
      | Ret -> Yields
      | Result -> Result
      | Scrut | Ty | Body _ | Br_var _ | Br_var_ty _ ->
        CErrors.anomaly (Pp.str "foreign_pieces: a match template's hole in a type or term template") )
    tokens

(* The wrapper the element hole [i] of [r]'s text, applied at [tys], is
   written inside: where it holds an element recursing through the container. *)
let boxed_by ~boxing r (tys : ty list) i =
  if boxing && recurses_boxed (Option.default (Any : ty) (List.nth_opt tys i)) then
    Base.Table.find_boxed_wrapper_opt (container_of r)
  else None

let is_templated : phase Cpp_ir.Foreign.custom option -> bool = function
  | Some {inline = Some {form = Templated; _}; _} -> true
  | _ -> false

(** The form an inline mapping's text is written in. *)
let form_of_text s = (Cpp_ir.Foreign.template_of_text s).form

let rec instantiated_type ~boxing (t : ty) : ty =
  Types.rewrite
    (fun (t : ty) ->
      match t with
      (* A constructor removed from the output ([Crane Extract Skip], or a
         skipped module's) is the identity on what it is applied to: its
         argument is the whole of what there is to write. *)
      | Apply (Entity_application (r, _, _), [arg]) when Base.Type_util.ref_has_no_cpp_name r ->
        Some (instantiated_type ~boxing arg)
      (* A typed-mapped type constructor ([itree E] as a monad's carrier)
         is its type at the carrier's sentinel in each missing argument,
         which a synthesised template abstracts ({!Emit.Leaf_plan}). *)
      (* A typed-mapped type constructor ([itree E] as a monad's carrier)
         is its type at the carrier's sentinel in its last argument, which
         a synthesised template abstracts, as a mapping's text is
         ({!Emit.Leaf_plan.ctor_alias_at}). *)
      | Type_constructor (Entity_application (r, (_ :: _ as tys), _)) when Base.Mapping_plan.is_type_head r ->
        let plan = Base.Mapping_plan.find r in
        Base.Mapping_plan.note_instantiated r;
        let tys = List.map (instantiated_type ~boxing) tys in
        let tys = tys @ List.init (max 0 (plan.type_arity - List.length tys)) (fun _ : ty -> Any) in
        let last = List.length tys - 1 in
        let tys = List.mapi (fun i (t : ty) : ty -> if i = last then Carrier_parameter else t) tys in
        Some (Type_constructor (Base.Mapping_plan.cpp_type plan tys))
      (* A typed-mapped type is built from its compiled plan, structured:
         never text ({!Base.Mapping_plan.cpp_type}). *)
      | (Entity_application (r, tys, _) | In_namespace (_, Entity_application (r, tys, _)))
        when Base.Mapping_plan.is_type_head r ->
        Base.Mapping_plan.note_instantiated r;
        let plan = Base.Mapping_plan.find r in
        (* An element recursing through the container is boxed, as the
           element hole of a constructor's text is ({!boxed_by}). *)
        let boxed i = boxing && recurses_boxed (Option.default (Any : ty) (List.nth_opt tys i)) in
        Some (Base.Mapping_plan.cpp_type ~boxed plan (List.map (instantiated_type ~boxing) tys))
      (* Written through the inductive's own head. *)
      | In_namespace ((GlobRef.IndRef _ as r), Entity_application (r', tys, args)) when Base.Common.globref_equal r r' ->
        let args = List.map (instantiated_expr ~boxing) args in
        Some (In_namespace (r, Entity_application (r', List.map (instantiated_type ~boxing) tys, args)))
      | Entity_application (r, tys, args) -> (
        match Base.Table.inline_custom_text r with
        (* An empty text is a global removed from the output, written as
           its arguments alone ({!Base.Type_util.ref_has_no_cpp_name}). *)
        | Some s when s <> "" ->
          let tokens =
            Cpp_ir.Foreign_template.term_template (Cpp_ir.Foreign_template.custom_template_with_args s (List.length tys)) in
          Some (Foreign (instantiated_foreign ~boxing r tokens tys args None))
        | Some _ | None ->
          let args = List.map (instantiated_expr ~boxing) args in
          Some (Entity_application (r, List.map (instantiated_type ~boxing) tys, args)) )
      | Type_of e -> Some (Type_of (instantiated_expr ~boxing e))
      | _ -> None )
    t

(* Each element hole is decided on the argument the use supplies, before
   that argument is itself instantiated. *)
and instantiated_foreign ~boxing r tokens tys values yields : phase Cpp_ir.Foreign.t =
  let element i = Option.map wrapper_pieces (boxed_by ~boxing r tys i) in
  let pieces = foreign_pieces ~element tokens in
  let yields = Option.map (instantiated_type ~boxing) yields in
  let values = List.map (instantiated_expr ~boxing) values in
  let types = List.map (instantiated_type ~boxing) tys in
  {custom = r; types; values; yields; pieces}

(* A [%result] block's statements, each element hole decided on the
   argument the use supplies. *)
and instantiated_block ~boxing r text tys values yields : phase Cpp_ir.Foreign.t =
  let element i = Option.map wrapper_pieces (boxed_by ~boxing r tys i) in
  let pieces =
    List.concat_map
      (fun stmt -> foreign_pieces ~element stmt @ [Cpp_ir.Foreign.Statement_end])
      (Cpp_ir.Foreign_template.block_statements text)
  in
  let yields = Option.map (instantiated_type ~boxing) yields in
  let values = List.map (instantiated_expr ~boxing) values in
  let types = List.map (instantiated_type ~boxing) tys in
  {custom = r; types; values; yields; pieces}

(* A text with no hole, applied to the type arguments [tys]: [text<t0, t1>]. *)
and bare_callee ~boxing r text tys : phase Cpp_ir.Foreign.t =
  let applied : Cpp_ir.Foreign.piece list =
    match tys with
    | [] -> []
    | _ ->
      [Cpp_ir.Foreign.Text "<"]
      @ List.concat (List.mapi (fun i _ -> (if i > 0 then [Cpp_ir.Foreign.Text ", "] else []) @ [Type_argument i]) tys)
      @ [Cpp_ir.Foreign.Text ">"]
  in
  let pieces = Cpp_ir.Foreign.Text text :: applied in
  {custom = r; types = List.map (instantiated_type ~boxing) tys; values = []; yields = None; pieces}

and instantiated_expr ~boxing (e : expr) : expr =
  match e with
  (* An operation with a structured body is lowered from it, given exactly
     its arguments. *)
  | Call (res, Entity (n, tys, Some {inline = Some _; _}), args)
    when Base.Table.is_mapped_operation n
         && Base.Table.inline_custom_arity n = Some (List.length args)
         && Structured_operation.structured n ->
    let yields = match res.yields with Typed t -> Some (instantiated_type ~boxing t) | _ -> None in
    let values = List.map (instantiated_expr ~boxing) args in
    Structured_operation.lower n ~instantiate:(instantiated_expr ~boxing) ~types:(List.map (instantiated_type ~boxing) tys) ~yields ~values
  | Entity (n, tys, Some {inline = Some _; custom_yields})
    when Base.Table.is_mapped_operation n
         && Base.Table.inline_custom_arity n = Some 0
         && Structured_operation.structured n ->
    let yields = Option.map (instantiated_type ~boxing) custom_yields in
    Structured_operation.lower n ~instantiate:(instantiated_expr ~boxing) ~types:(List.map (instantiated_type ~boxing) tys) ~yields ~values:[]
  | Call (res, Entity (n, tys, Some {inline = Some ({form = Templated; _} as tmpl); _}), args) ->
    let tokens = Cpp_ir.Foreign_template.term_template tmpl.text in
    (* An argument past the last one the text names is not its own: the
       call's result is applied to it. *)
    let named =
      if Base.Table.is_mapped_operation n then Option.get (Base.Table.inline_custom_arity n)
      else List.fold_left (fun n -> function Cpp_ir.Foreign_template.Arg i -> max n (i + 1) | _ -> n) 0 tokens
    in
    let yields = match res.yields with Typed t -> Some t | _ -> None in
    Foreign (Call, instantiated_foreign ~boxing n tokens tys (CList.firstn (min named (List.length args)) args) yields)
  | Entity (x, tys, Some {inline = Some {form = Block; text; _}; custom_yields}) ->
    value_block (instantiated_block ~boxing x text tys [] custom_yields)
  (* Every argument of a block's call is its own, spliced or not. *)
  | Call (res, Entity (n, tys, Some {inline = Some {form = Block; text; _}; _}), args) ->
    let yields = match res.yields with Typed t -> Some t | _ -> None in
    value_block (instantiated_block ~boxing n text tys args yields)
  (* A text that places nothing is a callee: the call stays a call, of the
     text applied to the type arguments, and its arguments are written as a
     call's, not spliced. *)
  | Call (res, Entity (n, tys, Some {inline = Some {form = Bare_callee; text; _}; _}), args) ->
    Map.expr (instantiating ~boxing) (Call (res, Foreign (Constant, bare_callee ~boxing n text tys), args))
  | Entity (x, tys, (Some {inline = Some tmpl; _} as ci)) when is_templated ci ->
    Foreign (Constant, instantiated_foreign ~boxing x (Cpp_ir.Foreign_template.type_template tmpl.text) tys [] None)
  (* Not applied, a callee is its text as it stands. *)
  | Entity (x, _, Some {inline = Some {form = Bare_callee; text; _}; _}) ->
    Foreign (Constant, bare_callee ~boxing x text [])
  (* Spelled as a value, a mapped qualifier is its text as written, given
     no arguments it does not place itself. *)
  | Type_member (Entity_application (r, tys, []), id) when Base.Table.inline_custom_text r <> None -> (
    match Base.Table.inline_custom_text r with
    | Some s when form_of_text s = Templated ->
      Type_member (Foreign (instantiated_foreign ~boxing r (Cpp_ir.Foreign_template.type_template s) tys [] None), id)
    | Some s when form_of_text s = Bare_callee -> Type_member (Foreign (bare_callee ~boxing r s []), id)
    | Some _ | None -> Type_member (Entity_application (r, List.map (instantiated_type ~boxing) tys, []), id) )
  (* For a callee generic over the element, whose declaration never boxes
     it. *)
  | Container_cast (t, e', suppress) ->
    let e' = instantiated_expr ~boxing e' in
    Container_cast (instantiated_type ~boxing:(boxing && not suppress) t, e', suppress)
  | e -> Map.expr (instantiating ~boxing) e

(* A block used as a value runs where it is written: the lambda it is
   written as captures by reference the locals its arguments read, which
   are spliced into its body, or nothing. *)
and value_block (fr : phase Cpp_ir.Foreign.t) : expr =
  let reads_locals = fst (lambda_needs_capture [] (List.map (fun a : stmt -> Expression a) fr.values)) in
  Foreign (Block_value (if reads_locals then By_reference else Nothing), fr)

and instantiated_stmt ~boxing (s : stmt) : stmt =
  match s with
  (* The variable the block assigns is declared in front of it. *)
  | Foreign_block b ->
    let value : expr =
      Foreign (Statements, instantiated_block ~boxing b.custom b.template b.type_args b.values (Some b.result_type)) in
    Cpp_ir.Typed.bind ?binder:(b.binder) (b.result) (instantiated_type ~boxing b.result_type) (value)
  | s -> Map.stmt (instantiating ~boxing) s

and instantiating ~boxing =
  rewriter ~expr:(instantiated_expr ~boxing) ~stmt:(instantiated_stmt ~boxing) ~type_:(instantiated_type ~boxing) ()

(* A match template's pieces, on the scrutinee [scrut] it is written with. *)
let match_pieces (m : phase Custom_match.t) scrut : Custom_match.piece list =
  List.map
    (function
      | Cpp_ir.Foreign_template.Text s -> Custom_match.Text s
      | Scrut -> Scrutinee {parenthesised = Cpp_ir.Written.written_with_leading_pointer_operator scrut}
      | Ty -> Matched_type
      | Ty_arg i -> Type_argument i
      | Body i -> Branch i
      | Br_var (i, j) -> Binder (i, j)
      | Br_var_ty (i, j) -> Binder_type (i, j)
      | Elem _ | Arg _ | Ret | Result ->
        CErrors.anomaly (Pp.str "match_pieces: a term template's hole in a match template") )
    (Cpp_ir.Foreign_template.match_template (custom_match_text m))

let type_pieces r text (tys : ty list) =
  let tokens = Cpp_ir.Foreign_template.type_template (Cpp_ir.Foreign_template.custom_template_with_args text (List.length tys)) in
  foreign_pieces ~element:(fun i -> Option.map wrapper_pieces (boxed_by ~boxing:true r tys i)) tokens

(** A custom match whose template is a chain of conditionals on its
    scrutinee, binding nothing ({!Cpp_ir.Foreign_template.conditional_chain}),
    as the conditionals: [if] statements, each test the mapping's text on the
    scrutinee.  Its branches are then statements like any other, and an
    [else] holding one more test continues the chain. *)
let conditional_match (m : phase Custom_match.t) : stmt option =
  if List.exists (fun (b : phase Custom_match.branch) -> b.params <> []) m.branches then None
  else
    match Cpp_ir.Foreign_template.conditional_chain (custom_match_text m) with
    | None -> None
    | Some (tests, final) -> (
      let body i = Option.map (fun (b : phase Custom_match.branch) -> b.body) (List.nth_opt m.branches i) in
      let condition test : expr =
        let pieces =
          List.map
            (function
              | Cpp_ir.Foreign_template.Text t -> Cpp_ir.Foreign.Text t
              | _ -> Cpp_ir.Foreign.Value 0)
            test
        in
        Foreign (Call, {custom = m.inductive; types = []; values = [m.scrutinee]; yields = None; pieces})
      in
      let rec chain = function
        | [] -> ( match final with None -> Some [] | Some k -> body k )
        | (test, i) :: rest -> (
          match (body i, chain rest) with
          | Some then_, Some else_ -> Some [If {condition = condition test; then_; else_}]
          | _ -> None )
      in
      match chain tests with Some [s] -> Some s | _ -> None )

(* A custom match is instantiated on its instantiated scrutinee: the one
   that is written.  Its children are instantiated first, the scrutinee
   included: a scrutinee computed by a local function or an invoked lambda
   holds custom matches of its own. *)
let instantiate_foreign (d : settled) : settled =
  let boxing = true in
  let rec fs (s : stmt) : stmt =
    match Map.stmt (rw ()) (instantiated_stmt ~boxing s) with
    | Custom_match m -> (
      match conditional_match m with
      | Some s -> s
      | None -> Custom_match {m with pieces = Instantiated (match_pieces m m.scrutinee)} )
    | s -> s
  and fe e = Map.expr (rw ()) e
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) (Map.decl (instantiating ~boxing) d)

(** A value bound to a variable only to be taken apart by the structured
    binding that follows -- [std::pair<A, B> x_ = a[i]; const auto &[p, k] =
    x_;] -- is taken apart where it is computed: [auto [p, k] = a[i];].  The
    binding holds the value by value ([auto], not [const auto &]), as the
    variable did, so it does not alias what the value was read from.  Only
    where nothing else reads the variable, and it was declared by value. *)
let bind_scrutinees_in_place (d : settled) : settled =
  let rec stmts (ss : stmt list) : stmt list =
    match ss with
    | Bind_variable (x, Declare (t, _), init) :: Custom_match m :: rest
      when (match t with Reference _ -> false | _ -> true)
           && (match m.scrutinee with Local y | Move (Local y) -> Id.equal x y | _ -> false)
           && Cpp_ir.Foreign_template.structured_binding m.template <> None
           && not
                (Cpp_ir.Variables.mem x
                   (Cpp_ir.Variables.free_in_body
                      (List.concat_map (fun (b : phase Custom_match.branch) -> b.body) m.branches @ rest))) ->
      stmts (Custom_match {m with scrutinee = init; hold = Owned} :: rest)
    | s :: rest -> Map.stmt (rw ()) s :: stmts rest
    | [] -> []
  and rw () = rewriter ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> Map.stmt (rw ()) s) ~type_:same_type () in
  Map.decl (rw ()) d

(** Scalar replacement: a local's address dereferenced, [*&x], is [x].  A
    mapped identity {!Local_storage} keeps in a local is reached through its
    view, the local's address [&x]; an operation reading or writing through
    the view -- [*%arg(ref)], [*%arg(ref) = %arg(a)] -- dereferences it.
    Written together they are the local itself, read or assigned.  Only a
    dereference that opens the mapping's text, or stands alone, is dropped:
    a [*] after other text could be a product. *)
let drop_local_derefs (d : settled) : settled =
  let address_of (e : expr) =
    match e with
    | Foreign (Call, {pieces = [Text "&"; Value 0]; values = [Local x]; _}) -> Some x
    | _ -> None
  in
  let simplify (f : _ Cpp_ir.Foreign.t) : _ Cpp_ir.Foreign.t =
    let values = Array.of_list f.values in
    let rec go first (ps : Cpp_ir.Foreign.piece list) : Cpp_ir.Foreign.piece list =
      match ps with
      | Text "*" :: (Value i as v) :: rest when first && i < Array.length values -> (
        match address_of values.(i) with
        | Some x ->
          values.(i) <- Local x;
          v :: go false rest
        | None -> Text "*" :: v :: go false rest )
      | p :: rest -> p :: go false rest
      | [] -> []
    in
    let pieces = go true f.pieces in
    {f with pieces; values = Array.to_list values}
  in
  let rec fe (e : expr) : expr =
    match Map.expr (rw ()) e with
    | Foreign (use, f) -> (
      (* A read through the view that is the local alone is the local. *)
      match simplify f with
      | {pieces = [Value 0]; values = [v]; _} when f.pieces <> [Value 0] -> v
      | f -> Foreign (use, f) )
    | e -> e
  and fs s : stmt =
    match (Map.stmt (rw ()) s : stmt) with
    (* A custom match's scrutinee written with its pointer operator was
       parenthesised; the local the dereference became is not. *)
    | Custom_match ({pieces = Instantiated ps; scrutinee; _} as m) ->
      let parenthesised = Cpp_ir.Written.written_with_leading_pointer_operator scrutinee in
      let ps = List.map (function Custom_match.Scrutinee _ -> Custom_match.Scrutinee {parenthesised} | p -> p) ps in
      Custom_match {m with pieces = Instantiated ps}
    | s -> s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(* What [s] itself binds other than by a declaration -- by reference, or at
   a type not said there: a structured binding's names, a range loop's
   variable, a match's bindings. *)
let bound_otherwise (s : stmt) : Id.t list =
  match s with
  | Structured_binding (xs, _) -> xs
  | For_range (x, _, _) | If_declaration {name = x; _} -> [x]
  | Match (_, branches, _) ->
    List.concat_map
      (fun (b : phase Match.branch) ->
        (match b.var with Some x -> [x] | None -> [])
        @ List.map (fun (f : phase Match.field_binding) -> f.name) b.field_bindings)
      branches
  | Custom_match m ->
    List.concat_map
      (fun (b : phase Custom_match.branch) -> List.map (fun (p : phase Custom_match.param) -> p.name) b.params)
      m.branches
  | _ -> []

(* The variable a statement assigns, and the value: [x = e;] in any of its
   forms, or a mapping's store [%a0 = %a1] on a local that scalar
   replacement left ({!drop_local_derefs}). *)
let store (s : stmt) : (Id.t * expr) option =
  match s with
  | Bind_variable (x, Existing, e) | Assign (Local x, e) | Expression (Binary (Assign, Local x, e)) -> Some (x, e)
  | Expression (Foreign (_, {pieces = [Value 0; Text t; Value 1]; values = [Local x; e]; _})) when String.trim t = "=" ->
    Some (x, e)
  | _ -> None

(* The variables [ss] assign, at any depth: {!Cpp_ir.Variables.assigned},
   and the mapping stores {!store} reads. *)
let assigned_in (ss : stmt list) =
  let acc = ref (Cpp_ir.Variables.assigned ss) in
  let rec v : phase Cpp_ir.Children.visitor =
    {expr = (fun e -> Cpp_ir.Children.expr v e); stmt = (fun s -> fs s); type_ = ignore}
  and fs (s : stmt) =
    (match store s with Some (x, _) -> acc := Id.Set.add x !acc | None -> ());
    Cpp_ir.Children.stmt v s
  in
  List.iter fs ss;
  !acc

(* [d] with [f params body] for each function's and method's body, [params]
   its parameters. *)
let on_bodies f (d : settled) : settled =
  let rec member ((m, a, b) : _ Cpp_ir.Field.member) : _ Cpp_ir.Field.member =
    match m with
    | Method mt -> (Method {mt with body = f mt.params mt.body}, a, b)
    | Nested_struct (x, ms) -> (Nested_struct (x, List.map member ms), a, b)
    | Out_of_line_declaration (Method mt) -> (Out_of_line_declaration (Method {mt with body = f mt.params mt.body}), a, b)
    | _ -> (m, a, b)
  in
  let rec decl (d : decl) : decl =
    match d with
    | Function ({shape = Definition (ps, body); _} as fn) -> Function {fn with shape = Definition (ps, f ps body)}
    | Template (ps, c, d) -> Template (ps, c, decl d)
    | Namespace (x, ds) -> Namespace (x, List.map decl ds)
    | Struct s -> Struct {s with fields = List.map member s.fields}
    | Merged_struct_members s -> Merged_struct_members {s with fields = List.map member s.fields}
    | Member_definition ({member = Method mt; _} as md) ->
      Member_definition {md with member = Method {mt with body = f mt.params mt.body}}
    | _ -> d
  in
  decl d

(* Whether a call of [r] has no effect: a constructor, a pure mapped
   operation, a mapping's text whose type is no monadic action. *)
let pure_global r =
  match r with
  | GlobRef.ConstructRef _ -> true
  | _ when Base.Table.is_mapped_operation r -> (Base.Mapping_operation.find r).purity = Base.Mapping_operation.Pure
  | _ when Base.Table.is_custom r -> (
    match Base.Table.find_type r with
    | ty -> not (Base.Type_util.is_monadic_core_type (Base.Type_util.core_codomain ty))
    | exception Not_found -> Base.Table.is_inline_custom r )
  | _ -> false

(* Whether evaluating [e] has no effect: it calls no function but a
   constructor (or its factory) or a {!pure_global}, and runs no lambda. *)
let rec effect_free (e : expr) =
  let here =
    match e with
    | Call ({constructs = Some _; _}, _, _) -> true
    | Call (_, Entity (r, _, _), _) -> pure_global r
    | Foreign (Call, f) -> pure_global f.custom
    (* A pure operation's body calls only what the mapping names. *)
    | Mapped_operation (r, _) when pure_global r -> true
    | Mapped_operation _ -> false
    | Call _ | Lambda _ | Foreign _ -> false
    | _ -> true
  in
  here
  &&
  let ok = ref true in
  Cpp_ir.Subterms.expr ~expr:(fun e -> if not (effect_free e) then ok := false) ~stmts:(fun _ -> ok := false) e;
  !ok

(** Dead stores: a variable declared by value that nothing reads, only
    assigns, is not kept.  Each assignment to it goes -- [x = e;], or a
    mapping's store [%a0 = %a1] on it that scalar replacement left
    ({!drop_local_derefs}) -- and so does its declaration, where it is a
    local; a parameter stays, unnamed by the printer as one nothing reads.
    What an assignment or an initialiser computes is still evaluated where
    it may have an effect: a call stays as a statement.  Anything else that
    is not plainly free of effects keeps the variable.

    Scalar replacement leaves such variables: a reference written and never
    read is a local only ever set, and a loop helper's parameter read only
    by such a write is only ever assigned.  Names are resolved over the
    whole body: a variable declared more than once, or at a reference type,
    is left alone. *)
let drop_dead_stores (d : settled) : settled =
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
        if effect_free e then self := Some x;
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
    let removable (e : expr) = effect_free e || match e with Call _ -> true | _ -> false in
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
    let rec removed (e : expr) : stmt list option =
      if effect_free e then Some [] else match e with Call _ -> Some [Expression (Map.expr (rw ()) e)] | _ -> None
    and rs (s : stmt) : stmt list =
      match (store s, s) with
      | Some (x, e), _ when dead x -> (
        match removed e with Some r -> r | None -> blocked := true; [s] )
      | None, Bind_variable (x, (Declare _ | Declare_deduced _), init) when dead x -> (
        match removed init with Some r -> r | None -> blocked := true; [s] )
      | None, (Declare (x, _, _) | Declare_value_initialized (x, _)) when dead x -> []
      | _ -> [Map.stmt (rw ()) s]
    and stmts ss = List.concat_map rs ss
    and rw () =
      rewriter ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> match rs s with [s'] -> s' | ss -> Block ss)
        ~type_:same_type ()
    in
    if Hashtbl.fold (fun x _ any -> any || dead x) decls false then
      let ss' = stmts ss in
      if !blocked then None else Some ss'
    else None
  in
  (* Dropping one store may leave what it read unread: again, a few times. *)
  let rec fixpoint params ss n =
    match body params ss with Some ss' when n > 0 -> fixpoint params ss' (n - 1) | Some ss' -> ss' | None -> ss
  in
  on_bodies (fun params ss -> fixpoint params ss 4) d

(** The [return;] a function's body ends with, in any branch
    ({!Branch_tails.drop_trailing_returns}). *)
let drop_trailing_returns (d : settled) : settled = Branch_tails.drop_trailing_returns d

(** Statements both branches of an [if] end with, written once after it
    ({!Branch_tails.hoist_common_suffixes}). *)
let hoist_common_suffixes (d : settled) : settled = Branch_tails.hoist_common_suffixes d

(** Copies of a local, propagated: [T x = y;], where [x] and [y] are
    variables declared once by value at a type copied as its bits
    ({!Plain_moves.bit_copied}), is dropped, and what follows reads [y] for
    [x], where that reads the same value: nothing after the copy writes [x]
    or takes its address, and [y] is written, if at all, by a statement of
    the same list after which nothing reads [x] -- [uint64_t y_ = y; x =
    y_; y = x_ + y_;] is [x = y; y = x_ + y;].  A lambda reading [x] is
    left alone where [y] is written after it: it may run after the write.
    Scalar replacement leaves such copies: [uint64_t x1 = r1;] for a read of
    a reference kept in a local. *)
let propagate_copies (d : settled) : settled =
  let body params (ss : stmt list) =
    let decls = Hashtbl.create 16 in
    let declare x (t : ty) =
      Hashtbl.replace decls x (match Hashtbl.find_opt decls x with Some _ -> false | None -> Plain_moves.bit_copied t)
    in
    List.iter (fun (x, t) -> declare x t) params;
    let rec note (s : stmt) =
      ( match s with
      | Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), _) | Declare (x, t, _) | Declare_value_initialized (x, t) ->
        declare x t
      | s -> List.iter (fun x -> Hashtbl.replace decls x false) (bound_otherwise s) );
      Cpp_ir.Children.stmt nv s
    and nv : phase Cpp_ir.Children.visitor =
      {expr = (fun e -> ne e); stmt = note; type_ = ignore}
    and ne (e : expr) =
      (match e with Lambda l -> List.iter (fun (t, x) -> Option.iter (fun x -> declare x t) x) l.params | _ -> ());
      Cpp_ir.Children.expr nv e
    in
    List.iter note ss;
    let plain x = Hashtbl.find_opt decls x = Some true in
    (* Whether [ss] may write [x] other than by assigning it: by its address,
       or as a mutable reference argument. *)
    let escapes x (ss : stmt list) =
      let found = ref false in
      let is_x (e : expr) = match e with Local y -> Id.equal x y | _ -> false in
      let rec v : phase Cpp_ir.Children.visitor = {expr = (fun e -> fe e); stmt = (fun s -> Cpp_ir.Children.stmt v s); type_ = ignore}
      and fe (e : expr) =
        ( match e with
        | Unary (Address_of, a) when is_x a -> found := true
        | Foreign (_, f) ->
          let values = Array.of_list f.values in
          let rec scan = function
            | Cpp_ir.Foreign.Text t :: Value i :: _
              when i < Array.length values && is_x values.(i)
                   && String.length (String.trim t) > 0
                   && (let t = String.trim t in t.[String.length t - 1] = '&') ->
              found := true
            | _ :: rest -> scan rest
            | [] -> ()
          in
          scan f.pieces
        | Call ({params = Types ts; _}, _, args) when List.length ts = List.length args ->
          List.iter2 (fun (t : ty) a -> match t with Reference (Lvalue, t') when (match t' with Const _ -> false | _ -> true) && is_x a -> found := true | _ -> ()) ts args
        | _ -> () );
        Cpp_ir.Children.expr v e
      in
      List.iter (Cpp_ir.Children.stmt v) ss;
      !found
    in
    let mentions x (ss : stmt list) = Cpp_ir.Variables.mem x (Cpp_ir.Variables.free_in_body ss) in
    let lambda_reads x (ss : stmt list) =
      let found = ref false in
      let rec v : phase Cpp_ir.Children.visitor = {expr = (fun e -> fe e); stmt = (fun s -> Cpp_ir.Children.stmt v s); type_ = ignore}
      and fe (e : expr) =
        match e with
        | Lambda _ -> if Cpp_ir.Variables.mem x (Cpp_ir.Variables.free_in_expr e) then found := true
        | _ -> Cpp_ir.Children.expr v e
      in
      List.iter (Cpp_ir.Children.stmt v) ss;
      !found
    in
    let rename x y (ss : stmt list) =
      let rec fe (e : expr) : expr = match e with Local z when Id.equal z x -> Local y | _ -> Map.expr (m ()) e
      and fs (s : stmt) : stmt = Map.stmt (m ()) s
      and m () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
      List.map fs ss
    in
    (* [rest], after the copy [x] of [y], reading [y] for [x], where that
       reads the same value. *)
    let propagated x y (rest : stmt list) =
      let declared = Cpp_ir.Variables.declared rest in
      if Id.Set.mem x (assigned_in rest)
         || Cpp_ir.Variables.mem x declared || Cpp_ir.Variables.mem y declared
         || escapes x rest || escapes y rest
      then None
      else
        let rec split before = function
          | [] -> Some (List.rev before, [])
          | s :: after when Id.Set.mem y (assigned_in [s]) -> (
            match store s with
            | Some (z, _) when Id.equal z y && not (mentions x after) && not (lambda_reads x (List.rev before)) ->
              Some (List.rev (s :: before), after)
            | _ -> None )
          | s :: after -> split (s :: before) after
        in
        match split [] rest with
        | Some (upto, after) -> Some (rename x y upto @ after)
        | None -> None
    in
    let rec stmts (ss : stmt list) : stmt list =
      match ss with
      | (Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), Local y) as s) :: rest
        when (not (Id.equal x y)) && plain x && plain y && Plain_moves.bit_copied t -> (
        match propagated x y rest with
        | Some rest -> stmts rest
        | None -> Map.stmt (rw ()) s :: stmts rest )
      (* What a propagation leaves of a copy put back, [x = x;], does
         nothing. *)
      | s :: rest when (match store s with Some (x, Local y) -> Id.equal x y | _ -> false) -> stmts rest
      | s :: rest -> Map.stmt (rw ()) s :: stmts rest
      | [] -> []
    and rw () = rewriter ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> Map.stmt (rw ()) s) ~type_:same_type () in
    stmts ss
  in
  on_bodies body d

(** {!Depth.flatten}, at the settled phase. *)
let flatten_depth (d : settled) : settled = Depth.flatten d

(** A value bound to a variable only to be moved into the statement after
    it is computed there: [List<bool> bs = std::move(_result); _result =
    cons(b, std::move(bs));] is [_result = cons(b, std::move(_result));],
    and [List<A> vs = elems(a); return std::make_pair(n, std::move(vs));]
    returns [std::make_pair(n, elems(a))].  Only where the variable is used
    once, in the very next statement, as the operand of a move, at a place
    that is always evaluated (not inside a lambda, a conditional, [&&] or
    [||]), every other operand evaluated with it is free of effects and
    shares with the value no variable either of them moves -- so no order of
    evaluation changes, and no read meets a move it would have preceded --
    and its declared type is the type of the
    value ([auto], or a value whose type is recorded and the same): nothing
    converts it at the binding.  The value is itself moved or a call's
    result, which a move's operand may be.  An expression this nests deeper
    than a compiler parses is split again by {!flatten_depth}, which runs
    after it. *)
let inline_single_uses (d : settled) : settled =
  let body params (ss : stmt list) =
    let decls = Hashtbl.create 16 in
    let declare x (t : ty) = Hashtbl.replace decls x (match Hashtbl.find_opt decls x with Some _ -> None | None -> Some t) in
    List.iter (fun (x, t) -> declare x t) params;
    let rec note (s : stmt) =
      ( match s with
      | Bind_variable (x, (Declare (t, _) | Declare_deduced (Typed t, _)), _) | Declare (x, t, _) | Declare_value_initialized (x, t) ->
        declare x t
      | s -> List.iter (fun x -> Hashtbl.replace decls x None) (bound_otherwise s) );
      Cpp_ir.Children.stmt nv s
    and nv : phase Cpp_ir.Children.visitor = {expr = (fun e -> Cpp_ir.Children.expr nv e); stmt = note; type_ = ignore} in
    List.iter note ss;
    let type_of (e : expr) : ty option =
      match e with
      | Move (Local y) | Local y -> ( match Hashtbl.find_opt decls y with Some t -> t | None -> None )
      | Call ({yields = Typed t; _}, _, _) -> Some t
      | Foreign (_, {yields = Some t; _}) -> Some t
      | _ -> None
    in
    (* One type, however it is held: {!Base.Type_util.cpp_ty_eq}, a custom
       type spelled as one of its arguments (an erased [itree E A] is [A]),
       and a mapping's instantiated text or a named C++ type compared part
       by part. *)
    let rec same (a : ty) (b : ty) =
      Base.Type_util.cpp_ty_eq a b
      ||
      let as_argument (t : ty) =
        match t with
        | Entity_application (g, xs, _) | Foreign {custom = g; types = xs; _} -> (
          match Base.Type_util.spelled_as_argument g with Some k -> List.nth_opt xs k | None -> None )
        | _ -> None
      in
      match (as_argument a, as_argument b) with
      | Some a', _ -> same a' b
      | _, Some b' -> same a b'
      | None, None ->
      match (a, b) with
      | (Const a | In_namespace (_, a)), b | b, (Const a | In_namespace (_, a)) -> same a b
      | Entity_application (g, xs, _), Entity_application (g', ys, _) ->
        GlobRef.CanOrd.equal g g' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | Foreign f, Foreign f' ->
        GlobRef.CanOrd.equal f.custom f'.custom && List.compare_lengths f.types f'.types = 0 && List.for_all2 same f.types f'.types
      | External (n, xs), External (n', ys) -> String.equal n n' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | Named (n, xs), Named (n', ys) -> Id.equal n n' && List.compare_lengths xs ys = 0 && List.for_all2 same xs ys
      | _ -> a = b
    in
    let fits (b : phase Binding.t) init =
      match b with
      | Declare_deduced _ -> true
      | Declare ((Reference _ | Auto), _) -> false
      | Declare (t, _) -> (
        match type_of init with Some t' -> same t' t | None -> false )
      | _ -> false
    in
    let movable (init : expr) = match init with Move _ | Call _ | Foreign (Call, _) -> true | _ -> false in
    let occurrences x (e : expr) =
      let n = ref 0 in
      let rec go (e : expr) =
        (match e with Local y when Id.equal x y -> incr n | _ -> ());
        Cpp_ir.Subterms.expr ~expr:go ~stmts:(fun ss -> if Cpp_ir.Variables.mem x (Cpp_ir.Variables.free_in_body ss) then n := !n + 2) e
      in
      go e;
      !n
    in
    (* Whether the one occurrence of [x] in [e] is a move's operand at a
       place always evaluated, every operand evaluated beside it free of
       effects. *)
    let rec placed x (e : expr) =
      match e with
      | Move (Local y) -> Id.equal x y
      | Local _ | Lambda _ | Conditional _ | Binary ((And | Or), _, _) -> false
      | _ ->
        let kids = ref [] and stmts_inside = ref false in
        Cpp_ir.Subterms.expr ~expr:(fun k -> kids := k :: !kids) ~stmts:(fun _ -> stmts_inside := true) e;
        (not !stmts_inside)
        &&
        match List.partition (fun k -> occurrences x k > 0) !kids with
        | [k], others -> List.for_all effect_free others && placed x k
        | _ -> false
    in
    let moved_in (e : expr) =
      let acc = ref [] in
      let rec go (e : expr) =
        (match e with Move (Local y) -> acc := y :: !acc | _ -> ());
        Cpp_ir.Subterms.expr ~expr:go ~stmts:(fun _ -> ()) e
      in
      go e;
      !acc
    in
    let value_of (s : stmt) : expr option =
      match s with
      | Return (Some e) | Expression e | Bind_variable (_, _, e) -> Some e
      | s -> Option.map snd (store s)
    in
    let substitute x init (s : stmt) : stmt =
      let rec fe (e : expr) : expr = match e with Move (Local y) when Id.equal x y -> init | _ -> Map.expr (m ()) e
      and fs (s : stmt) : stmt = Map.stmt (m ()) s
      and m () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
      fs s
    in
    let rec stmts (ss : stmt list) : stmt list =
      match ss with
      | Bind_variable (x, b, init) :: s :: rest
        when movable init && fits b init
             && (not (Cpp_ir.Variables.mem x (Cpp_ir.Variables.free_in_body rest)))
             && (match (s, value_of s) with
                 (* the variable assigned is no use of the value *)
                 | Bind_variable (z, _, _), _ when Id.equal x z -> false
                 | _, Some e ->
                   occurrences x e = 1 && placed x e
                   (* the value and the rest of the statement share no
                      variable either of them moves: a read and a move of
                      it would be unsequenced *)
                   && (let others = List.filter (fun y -> not (Id.equal x y)) (Cpp_ir.Variables.free_in_expr e) in
                       let moved = moved_in init @ moved_in e in
                       not
                         (List.exists
                            (fun y -> List.exists (Id.equal y) others && List.exists (Id.equal y) moved)
                            (Cpp_ir.Variables.free_in_expr init)))
                 | _, None -> false) ->
        stmts (substitute x init s :: rest)
      | s :: rest -> Map.stmt (rw ()) s :: stmts rest
      | [] -> []
    and rw () = rewriter ~stmts ~expr:(fun e -> Map.expr (rw ()) e) ~stmt:(fun s -> Map.stmt (rw ()) s) ~type_:same_type () in
    stmts ss
  in
  on_bodies body d

(* A type that qualifies a member in value position, [T::f(..)], spelled as
   the value it names: a named global written as an expression -- no
   [typename], since what follows is not a type, and with the namespace
   prefix the value spelling elides where it is in scope.  Anything else
   keeps its type spelling, without the keyword. *)
let value_qualifier : ty -> expr option = function
  | Entity_application (r, tys, []) ->
    let inline = Option.map Cpp_ir.Foreign.template_of_text (Base.Table.inline_custom_text r) in
    Some (Entity (r, tys, Some {inline; custom_yields = None}))
  | _ -> None

let qualified ty id : expr =
  match value_qualifier ty with Some q -> Scope (q, id, []) | None -> Type_member (ty, id)

let lower_qualifiers (d : settled) : settled =
  let rec fe (e : expr) : expr =
    match Map.expr (rw ()) e with
    | Type_member (ty, id) -> qualified ty id
    | e -> e
  and fs s = Map.stmt (rw ()) s
  (* A type may hold an expression: [decltype(T::f(..))]. *)
  and ft t = Types.map (function Type_of e -> Type_of (fe e) | t -> t) t
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:ft () in
  Map.decl (rw ()) d

(* A pointer is written in the slot its pointee is held in
   ({!Core_plan.Pointer_slot}): a shared value is its own handle, [shared_box<T>]; where
   only a functor's instantiation knows, [shared_or_t<T, P>] chooses between
   that and the pointer [P].  What is left as a pointer is an ordinary
   pointer.  A slot already chosen is a fixed point: [shared_or_t]'s pointer
   argument is not chosen again.  Expressions a type holds are reached too. *)
let pointer_slots u () =
  let rec ft (t : ty) : ty =
    Types.rewrite
      (fun (t : ty) ->
        match t with
        | External (n, [p; Shared_pointer p']) when String.equal n Cpp_ir.Crane_rt.shared_or ->
          let p' = ft p' in
          Some (External (n, [ft p; Shared_pointer p']))
        | Shared_pointer p -> (
          let p' = ft p in
          match Core_plan.Pointer_slot.of_pointee p with
          | Core_plan.Pointer_slot.Shared -> Some (External (Cpp_ir.Crane_rt.shared_box, [p']))
          | Core_plan.Pointer_slot.At_instantiation -> Some (External (Cpp_ir.Crane_rt.shared_or, [p'; Shared_pointer p']))
          | Core_plan.Pointer_slot.Pointer -> Some (Shared_pointer p') )
        | Type_of e -> Some (Type_of (fe e))
        | Entity_application (r, tys, (_ :: _ as args)) ->
          let args = List.map fe args in
          Some (Entity_application (r, List.map ft tys, args))
        | Foreign fr ->
          let yields = Option.map ft fr.yields in
          let values = List.map fe fr.values in
          Some (Foreign {fr with types = List.map ft fr.types; values; yields})
        | _ -> None )
      t
  and fe (e : expr) : expr =
    match Map.expr (rw ()) e with
    (* A shared value goes into its slot as it is: no cell to allocate. *)
    | Allocate ((Heap | Arena_scoped), t) when Core_plan.Pointer_slot.of_pointee t = Core_plan.Pointer_slot.Shared ->
      Type_member (External (Cpp_ir.Crane_rt.shared_box, [t]), Id.of_string "make")
    (* A unit of non-atomic pointers allocates in an arena through its own
       pointer's factory. *)
    | Allocate (Arena_scoped, t) when Unit_plan.Context.non_atomic_rc u ->
      Type_member (External (Cpp_ir.Crane_rt.rc, [t]), Id.of_string "make")
    | e -> e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:ft () in
  rw

let lower_pointer_slots u (d : settled) : settled = Map.decl (pointer_slots u () ()) d

let instantiate_type u t = (pointer_slots u () ()).type_ (instantiated_type ~boxing:true t)

(** {2 Unused bindings} *)

(* A branch whose body and conditions read none of its fields binds none of
   them, and so binds no alternative either. *)
let mark_unused_bindings (d : settled) : settled =
  let branch (b : phase Match.branch) : phase Match.branch =
    match b.field_bindings with
    | [] -> b
    | fields ->
      let read =
        List.concat_map Cpp_ir.Variables.free_in_expr b.extra_conditions @ Cpp_ir.Variables.free_in_body b.body
      in
      let fields =
        List.map (fun (fb : phase Match.field_binding) -> {fb with used = Cpp_ir.Variables.mem fb.name read}) fields
      in
      if List.exists (fun (fb : phase Match.field_binding) -> fb.used) fields then {b with field_bindings = fields}
      else {b with field_bindings = []; var = None}
  in
  (* A custom match that is a structured binding of its scrutinee: each
     binder its branch does not read. *)
  let custom (m : phase Custom_match.t) : phase Custom_match.t =
    if Cpp_ir.Foreign_template.structured_binding m.template = None then m
    else
      let branch (b : phase Custom_match.branch) : phase Custom_match.branch =
        let read = Cpp_ir.Variables.free_in_body b.body in
        {b with params = List.map (fun (p : phase Custom_match.param) -> {p with used = Cpp_ir.Variables.mem p.name read}) b.params}
      in
      {m with branches = List.map branch m.branches}
  in
  let rec fs (s : stmt) : stmt =
    match Map.stmt (rw ()) s with
    | Match (scrut, branches, default) -> Match (scrut, List.map branch branches, default)
    | Custom_match m -> Custom_match (custom m)
    | s -> s
  and fe e = Map.expr (rw ()) e
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Naming scrutinees} *)

(* The local a match holds its scrutinee in, named after the match's first
   binding variable -- [_m3] gives [_sv3], a frame dispatch's [_f2] gives
   [_fsv2] -- so that two matches in one scope never declare the same name
   and need no block of their own. *)
let scrutinee_name (branches : phase Match.branch list) =
  let after prefix s =
    if String.starts_with ~prefix s then
      Some (String.sub s (String.length prefix) (String.length s - String.length prefix))
    else None
  in
  match List.find_map (fun (br : phase Match.branch) -> br.var) branches with
  | None -> "_sv"
  | Some id -> (
    let s = Id.to_string id in
    match (after "_m" s, after "_f" s) with
    | Some k, _ -> "_sv" ^ k
    | None, Some k -> "_fsv" ^ k
    | None, None -> "_sv" )

(* An object a match can read its variant through as it stands: a local, or
   the receiver. *)
let is_named_object : expr -> bool = function Local _ | This | Dereference This -> true | _ -> false

(* The declaration a match's scrutinee is held in, if the match holds it, and
   the scrutinee reading that local.  A variant read through a computed object
   ([e->v()], [e.v()]) binds the object, by forwarding reference so that a
   temporary lives across the branches; any other computed scrutinee is bound
   whole by [const] reference.  A match of one constructor, exhaustive, that
   binds nothing never reads its scrutinee, and holds nothing. *)
let held_scrutinee ~avoid (scrut : phase Match.scrutinee) (branches : phase Match.branch list) default :
    (stmt * expr) option =
  let local () =
    let base = scrutinee_name branches in
    let rec from i =
      let x = Id.of_string (base ^ string_of_int i) in
      if Cpp_ir.Variables.mem x avoid then from (i + 1) else x
    in
    let x = Id.of_string base in
    if Cpp_ir.Variables.mem x avoid then from 0 else x
  in
  let is_v v = Id.to_string v = "v" in
  let forwarding : ty = Reference (Forwarding, Auto) in
  match (branches, default, scrut.expr) with
  | [{field_bindings = []; var = None; _}], None, _ -> None
  | _, _, Access_call (Arrow, obj, v, []) when is_v v && not (is_named_object obj) ->
    let x = local () in
    Some (Cpp_ir.Typed.bind (x) (forwarding) (obj), Access_call (Arrow, Local x, v, []))
  | _, _, Call (sg, Access (Dot, obj, v), []) when is_v v && not (is_named_object obj) ->
    let x = local () in
    Some (Cpp_ir.Typed.bind (x) (forwarding) (obj), Call (sg, Access (Dot, Local x, v), []))
  | _, _, (Access_call (Arrow, _, v, []) | Call (_, Access (Dot, _, v), [])) when is_v v -> None
  | _, _, (Local _ | Dereference This) -> None
  | _, _, e ->
    let x = local () in
    Some (Bind_variable (x, Declare (Reference (Lvalue, Const Auto), None), e), Local x)

(* The names [s] declares in the scope it is written in: its own
   declarations, and those of a match of one constructor, exhaustive, which
   is written without a block of its own -- its binding and its branch's
   statements are the enclosing scope's. *)
let rec declared_in_scope (s : stmt) : Id.t list =
  match s with
  | Bind_variable (x, (Declare _ | Declare_deduced _), _) | Declare (x, _, _) | Declare_value_initialized (x, _) -> [x]
  | Structured_binding (xs, _) -> xs
  | Match (_, [br], None) ->
    (match br.var with Some x -> [x] | None -> [])
    @ List.map (fun (fb : phase Match.field_binding) -> fb.name) br.field_bindings
    @ List.concat_map declared_in_scope br.body
  | _ -> []

(* The name a match holds its scrutinee under is fresh for the names declared
   in its scope before it and for those the match itself declares there: a
   match in the branch of a match of one constructor -- named first, inside
   out -- shares its scope. *)
let name_scrutinees (d : settled) : settled =
  let rec stmts ss =
    let _, outs =
      List.fold_left
        (fun (names, acc) s ->
          let out = stmt ~names s in
          (names @ List.concat_map declared_in_scope out, out :: acc) )
        ([], []) ss
    in
    List.concat (List.rev outs)
  and stmt ~names (s : stmt) : stmt list =
    match Map.stmt (rw ()) s with
    | Match (scrut, branches, default) as s -> (
      let avoid = names @ declared_in_scope s in
      match held_scrutinee ~avoid scrut branches default with
      | Some (held, expr) -> [held; Match ({scrut with expr}, branches, default)]
      | None -> [s] )
    | s -> [s]
  (* Every statement a statement or a declaration holds is in a list, which
     [stmts] rewrites; nothing asks for one statement alone. *)
  and one s =
    match stmt ~names:[] s with
    | [s] -> s
    | _ -> CErrors.anomaly (Pp.str "name_scrutinees: a match held outside a statement list")
  and fe e = Map.expr (rw ()) e
  and rw () = rewriter ~stmts ~expr:fe ~stmt:one ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Narrowed captures} *)

(* The C++ name a field read is bound to in front of the statement holding the
   lambdas that read it: [<record>_<field>], made unique in the declaration. *)
let narrowed_name ~(taken : Id.Set.t ref) (h : Id.t) (r : GlobRef.t) : Id.t =
  let field = match r with GlobRef.ConstRef c -> Id.to_string (Label.to_id (Constant.label c)) | _ -> "field" in
  let base = Base.Common.modular_rename (Id.of_string (Id.to_string h ^ "_" ^ field)) in
  let rec pick k =
    let x = Id.of_string (if k = 0 then base else base ^ string_of_int k) in
    if Id.Set.mem x !taken then pick (k + 1) else x
  in
  let x = pick 0 in
  taken := Id.Set.add x !taken;
  x

(* Every name a declaration reads or declares. *)
let names_of_decl (d : settled) : Id.Set.t =
  let acc = ref Id.Set.empty in
  let rec fe (e : expr) : expr =
    (match e with
     | Local x -> acc := Id.Set.add x !acc
     | Lambda l -> List.iter (fun (_, x) -> Option.iter (fun x -> acc := Id.Set.add x !acc) x) l.params
     | _ -> ());
    Map.expr (rw ()) e
  and fs (s : stmt) : stmt =
    List.iter (fun x -> acc := Id.Set.add x !acc) (Cpp_ir.Variables.declared [s]);
    Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  ignore (Map.decl (rw ()) d);
  !acc

(* A stored lambda reads a local record [h] only through some of its fields:
   [h]'s field reads, by field, and whether it reads [h] any other way. *)
type record_reads = {mutable fields : (GlobRef.t * expr) list; mutable whole : bool}

(* A stored lambda that reads a local record only through a few of its
   fields captures those fields rather than the record.  [[=]] copies the
   whole record -- a type class's dictionary is a record of closures, each
   copy a count bump -- where the lambda reads one or two of them: Vellvm's
   [VIntVMemInt] wraps eight methods of a thirty-field dictionary, and every
   wrapper copied all thirty.  Each field read is bound, by reference, in
   front of the statement holding the lambdas, which then capture the
   binding: the record is in scope there (it is free in the statement), and
   the statement neither assigns nor moves it, nor captures it by move.  Only when the lambdas read at
   most half the record's fields, so that the captures do not grow. *)
let narrow_captures (d : settled) : settled =
  let taken = ref (names_of_decl d) in
  (* The reads, inside stored lambdas, of each local; and the outermost stored
     lambdas of the statement, by whether a loop of the statement holds them. *)
  let scan (s : stmt) =
    let reads : (Id.t, record_reads) Hashtbl.t = Hashtbl.create 8 in
    let entry h =
      match Hashtbl.find_opt reads h with
      | Some r -> r
      | None ->
        let r = {fields = []; whole = false} in
        Hashtbl.replace reads h r;
        r
    in
    let note h r read =
      let en = entry h in
      if not (List.exists (fun (r', _) -> GlobRef.CanOrd.equal r r') en.fields) then en.fields <- (r, read) :: en.fields
    in
    let fixpoint = ref false and moved = ref [] in
    let rec expr ~stored (e : expr) =
      (match e with Move (Local h) -> moved := h :: !moved | _ -> ());
      match e with
      | Projection {record = Local h; projection = r; args} when stored ->
        note h r (Projection {record = Local h; projection = r; args = []});
        List.iter (expr ~stored) args
      | Project (Local h, r, _) when stored -> note h r e
      | Local h when stored -> (entry h).whole <- true
      | Lambda l ->
        if l.fixpoint <> None then fixpoint := true;
        (* A record a lambda takes by move is gone once the lambda is built,
           and the binding in front of the statement would read it after. *)
        moved := l.moved @ !moved;
        let stored = stored || (match l.capture with Stored -> true | _ -> false) in
        List.iter (stmt ~stored) l.body
      | _ -> Cpp_ir.Subterms.expr ~expr:(expr ~stored) ~stmts:(List.iter (stmt ~stored)) e
    and stmt ~stored (s : stmt) = Cpp_ir.Subterms.stmt ~expr:(expr ~stored) ~stmts:(List.iter (stmt ~stored)) s in
    stmt ~stored:false s;
    (reads, !fixpoint, !moved)
  in
  (* The fields of the record a projection reads. *)
  let field_count (r : GlobRef.t) =
    match Base.Table.projection_info r with
    | ind, _ -> List.length (Base.Table.get_record_fields (GlobRef.IndRef ind))
    | exception Not_found -> 0
  in
  (* Of [s], the field reads to bind in front of it: [(h, r, x)], the field
     [r] of [h] bound to [x]. *)
  let narrowings (s : stmt) : (Id.t * GlobRef.t * Id.t * expr) list =
    let reads, fixpoint, moved = scan s in
    if fixpoint then []
    else
      let free = Cpp_ir.Variables.free_in_stmt s and assigned = Cpp_ir.Variables.assigned [s] in
      Hashtbl.fold
        (fun h (r : record_reads) acc ->
          match r.fields with
          | [] -> acc
          | (r0, _) :: _ as fields ->
            let n = field_count r0 in
            if
              r.whole
              || (not (Cpp_ir.Variables.mem h free))
              || Id.Set.mem h assigned
              || Cpp_ir.Variables.mem h moved
              || 2 * List.length fields > n
            then acc
            else List.map (fun (f, read) -> (h, f, narrowed_name ~taken h f, read)) fields @ acc )
        reads []
  in
  let rewrite_lambdas (bound : (Id.t * GlobRef.t * Id.t * expr) list) (s : stmt) : stmt =
    let find h r =
      List.find_map (fun (h', r', x, _) -> if Id.equal h h' && GlobRef.CanOrd.equal r r' then Some x else None) bound
    in
    let rec fe ~stored (e : expr) : expr =
      match e with
      | Projection {record = Local h; projection = r; args} when stored -> (
        let args = List.map (fe ~stored) args in
        match find h r with
        | None -> Projection {record = Local h; projection = r; args}
        | Some x -> if args = [] then Local x else call (Local x) args )
      | Project (Local h, r, _) when stored -> ( match find h r with None -> e | Some x -> Local x )
      | Lambda l ->
        let stored = stored || (match l.capture with Stored -> true | _ -> false) in
        Map.expr (rw ~stored) e
      | _ -> Map.expr (rw ~stored) e
    and fs ~stored (s : stmt) = Map.stmt (rw ~stored) s
    and rw ~stored = rewriter ~expr:(fe ~stored) ~stmt:(fs ~stored) ~type_:same_type () in
    Map.stmt (rw ~stored:false) s
  in
  let rec stmts (ss : stmt list) : stmt list =
    List.concat_map
      (fun s ->
        let s = Map.stmt (rw ()) s in
        match narrowings s with
        | [] -> [s]
        | bound ->
          let binds =
            List.map
              (fun (_, _, x, read) : stmt -> Bind_variable (x, Declare (Reference (Lvalue, Const Auto), None), read))
              bound
          in
          binds @ [rewrite_lambdas bound s] )
      ss
  and fe e = Map.expr (rw ()) e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~stmts ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Captured scrutinees} *)

(* A stored lambda written in a branch of a borrowing match, which reads
   every field the branch binds, captures the matched value instead and
   binds the fields again inside: the value is a shared variant, one word
   whose copy is one count, where a copy of the fields is one count for each
   field held by pointer and as many as a field's own fields for one held
   in place -- a pair, a record, a type parameter.  An [ITree.iter] thunk
   captured the [(state, value)] pair its [inl] holds, every component a
   count bump, where the [inl] itself is one.  Only where the lambda reads
   every field, so that it keeps alive nothing the copies would not; where
   it moves none of them out of what it holds, as a thunk does from its own
   copy; and where the branch neither assigns nor moves the scrutinee, so
   that the lambda holds the value the branch took apart. *)
let capture_scrutinees (d : settled) : settled =
  let rec inductive_of : ty -> GlobRef.t option = function
    | Member (t, _) | In_namespace (_, t) | Const t -> inductive_of t
    | Entity_application (r, _, _) -> Some r
    | _ -> None
  in
  let rec copy_cost (t : ty) =
    match t with
    | Const t | Reference (_, t) | In_namespace (_, t) -> copy_cost t
    | Entity_application (r, _, _) when Base.Table.is_coinductive r -> 1
    | _ when not (Ownership_ir.Region.worth_moving_cpp t) -> 0
    | Shared_pointer _ | Function _ | Erased _ | Any | External ("crane::shared_box", _) -> 1
    | Entity_application (r, _, _) when Base.Table.is_shared_variant r -> 1
    | _ -> 2
  in
  let scrutinee_local (e : expr) =
    match e with
    | Call (_, Access (Dot, Local s, v), []) | Access_call (Arrow, Local s, v, []) when Id.to_string v = "v" -> Some s
    | _ -> None
  in
  let moves_any xs (body : stmt list) =
    let found = ref false in
    let rec expr (e : expr) =
      (match e with Move (Local x) when Cpp_ir.Variables.mem x xs -> found := true | _ -> ());
      Cpp_ir.Subterms.expr ~expr ~stmts:(List.iter stmt) e
    and stmt s = Cpp_ir.Subterms.stmt ~expr ~stmts:(List.iter stmt) s in
    List.iter stmt body;
    !found
  in
  let branch (scrut : phase Match.scrutinee) (b : phase Match.branch) : phase Match.branch =
    let names = List.map (fun (f : phase Match.field_binding) -> f.name) b.field_bindings in
    match (scrutinee_local scrut.expr, inductive_of b.ctor_type) with
    | Some s, Some r
      when (not scrut.owned) && (not scrut.flat) && names <> [] && b.extra_conditions = []
           && Base.Table.is_shared_variant r
           && List.fold_left (fun n (f : phase Match.field_binding) -> n + copy_cost f.type_) 0 b.field_bindings >= 2
           && (not (Id.Set.mem s (Cpp_ir.Variables.assigned b.body)))
           && not (moves_any [s] b.body) ->
      let rebind (l : phase Lambda.t) : expr =
        Lambda {l with body = [Match (scrut, [{b with body = l.body}], None)]}
      in
      let changed = ref false in
      let rec fe (e : expr) : expr =
        match e with
        | Lambda ({capture = Stored; fixpoint = None; _} as l) ->
          let free = Cpp_ir.Variables.free_in_expr e in
          if
            List.for_all (fun x -> Cpp_ir.Variables.mem x free) names
            && (not (List.exists (fun x -> Cpp_ir.Variables.mem x names) l.moved))
            && not (moves_any names l.body)
          then (
            changed := true;
            rebind l )
          else Map.expr (rw ()) e
        | _ -> Map.expr (rw ()) e
      and fs s = Map.stmt (rw ()) s
      and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
      let body = List.map fs b.body in
      if not !changed then b
      else
        let read = Cpp_ir.Variables.free_in_body body in
        let fields =
          List.map (fun (f : phase Match.field_binding) -> {f with used = Cpp_ir.Variables.mem f.name read}) b.field_bindings
        in
        if List.exists (fun (f : phase Match.field_binding) -> f.used) fields then {b with field_bindings = fields; body}
        else {b with field_bindings = []; var = None; body}
    | _ -> b
  in
  let rec fs (s : stmt) : stmt =
    match Map.stmt (rw ()) s with
    | Match (scrut, branches, default) -> Match (scrut, List.map (branch scrut) branches, default)
    | s -> s
  and fe e = Map.expr (rw ()) e
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Captures} *)

(* Inner lambdas first: what an outer body names is read off the inner
   lambdas' bodies, which deciding leaves as they are.  A variable the
   lambda was planned to take by move is taken only where its body still
   reads it: a pass after the plan may have dropped the read (Loopify an
   accumulator nothing reads), and a parameter nothing reads is written
   without a name, so a capture of it would name nothing.  A suspension's thunk
   runs once, when the suspension is first forced, and is let go of then:
   its capture is written [once].  The suspension is then its type's
   [lazy_] factory applied to the thunk. *)
let rec decide_captures (d : settled) : settled =
  let decide ~once (l : phase Lambda.t) : expr =
    match l.capture with
    | (Runs_in_place | Stored) as how ->
      let names_scope, this = lambda_needs_capture l.params l.body in
      let written : Written_capture.t =
        if not names_scope then Nothing
        else
          match how with
          | Runs_in_place -> By_reference
          | _ ->
            let read = Cpp_ir.Variables.free_in_expr (Lambda l) in
            let moved = List.filter (fun x -> Cpp_ir.Variables.mem x read) l.moved in
            By_copy {this; moved; copied = []; once}
      in
      Lambda {l with capture = Written written}
    | Written _ -> Lambda l
  in
  let rec fe (e : expr) : expr =
    match e with
    | Suspend (ty, thunk) ->
      let thunk =
        match thunk with
        | Lambda _ -> ( match Map.expr (rw ()) thunk with Lambda l -> decide ~once:true l | t -> t )
        | _ -> fe thunk
      in
      Call
        ( {yields = Typed ty; params = Unknown; constructs = None; occurrence = None},
          qualified ty (Id.of_string "lazy_"),
          [thunk] )
    | _ -> (
    match Map.expr (rw ()) e with
    | Lambda l -> decide ~once:false l
    | e -> e )
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  copy_const_captures (Map.decl (rw ()) d)

(* Each variable a by-copy lambda captures that is [const] where the lambda
   is written, and worth moving, is copied into a capture of its own: one
   [\[=\]] captures is a [const] member, which every move of the closure
   copies -- into the [crane::fn] holding it, into a suspension's node.  A
   variable is [const] where it is declared so (a parameter, a local, a
   field a borrowing match binds), and in the body of a lambda that is not
   [mutable], where what it captured is.  Declared at a type not worth
   moving, it is left to [\[=\]]; at a type not known, the capture of an
   enclosing lambda, it is copied.  A variable the plan takes by move but
   declared at a type copied as its bits ({!Plain_moves.bit_copied}) is
   left to [\[=\]] too: moving it is copying it, and [a0 = std::move(a0)]
   only says otherwise. *)
and copy_const_captures (d : settled) : settled =
  let const_declared : ty -> bool = function
    | Const _ | Reference (_, Const _) -> true
    | _ -> false
  in
  (* Each local in scope: whether it is [const] there, and the type it is
     declared at, where that is known. *)
  let declare consts x (ty : ty) = Id.Map.add x (const_declared ty, Some ty) consts in
  let held ~const consts xs =
    List.fold_left (fun c x -> match Id.Map.find_opt x c with Some (_, ty) -> Id.Map.add x (const, ty) c | None -> c) consts xs
  in
  let worth = function
    | Some (ty : ty) -> Ownership_ir.Region.worth_moving_cpp (match ty with Reference (_, t) -> t | t -> t)
    | None -> true
  in
  let rec block consts : stmt list -> stmt list = function
    | [] -> []
    | s :: rest ->
      let s = stmt consts s in
      let consts =
        match s with
        | Declare (x, ty, _) | Declare_value_initialized (x, ty) | Bind_variable (x, Declare (ty, _), _) ->
          declare consts x ty
        | Bind_variable (x, Declare_deduced _, _) -> declare consts x Auto
        | _ -> consts
      in
      s :: block consts rest
  and stmt consts (s : stmt) : stmt =
    match s with
    | Match (scrut, branches, default) ->
      let scrut = {scrut with expr = expr consts scrut.expr} in
      let branch (b : phase Match.branch) =
        let consts =
          List.fold_left
            (fun c (f : phase Match.field_binding) ->
              Id.Map.add f.name (not scrut.owned, Some f.type_) c )
            consts b.field_bindings
        in
        let consts = match b.var with Some v -> Id.Map.add v (false, None) consts | None -> consts in
        {b with extra_conditions = List.map (expr consts) b.extra_conditions; body = block consts b.body}
      in
      Match (scrut, List.map branch branches, Option.map (block consts) default)
    | _ -> Map.stmt (within consts) s
  and expr consts (e : expr) : expr =
    match e with
    | Lambda l ->
      let free = Cpp_ir.Variables.free_in_expr e in
      let capture : phase Capture.t =
        match l.capture with
        | Written (By_copy c) ->
          let bit_copied x =
            match Id.Map.find_opt x consts with
            | Some (_, Some (Reference (_, t) | t)) -> Plain_moves.bit_copied t
            | _ -> false
          in
          let moved = List.filter (fun x -> not (bit_copied x)) c.moved in
          let copied =
            List.filter
              (fun x ->
                (not (List.mem x moved))
                && match Id.Map.find_opt x consts with Some (true, ty) -> worth ty | _ -> false )
              (List.sort_uniq Id.compare free)
          in
          Written (By_copy {c with moved; copied})
        | k -> k
      in
      let consts =
        match capture with
        | Written (By_copy {once; _}) -> held ~const:(not once) consts free
        | _ -> consts
      in
      let consts =
        List.fold_left (fun c (ty, x) -> match x with Some x -> declare c x ty | None -> c) consts l.params
      in
      Lambda (Map.lambda (within consts) {l with capture})
    | _ -> Map.expr (within consts) e
  and within consts = Map.make ~stmts:(block consts) ~expr:(expr consts) ~stmt:(stmt consts) ~type_:same_type () in
  let params consts ps = List.fold_left (fun c (x, ty) -> declare c x ty) consts ps in
  let rec decl : decl -> decl = function
    | Function ({shape = Definition (ps, body); _} as f) ->
      Function {f with shape = Definition (ps, block (params Id.Map.empty ps) body)}
    | Template (ps, c, d) -> Template (ps, c, decl d)
    | Namespace (w, ds) -> Namespace (w, List.map decl ds)
    | Struct s -> Struct (struct_ s)
    | Merged_struct_members s -> Merged_struct_members (struct_ s)
    | Member_definition ({member = Method m; _} as md) -> Member_definition {md with member = Method (method_ m)}
    | d -> Map.decl (within Id.Map.empty) d
  and method_ (m : phase Method.t) = {m with body = block (params Id.Map.empty m.params) m.body}
  and struct_ (s : phase Struct.t) = {s with fields = List.map member s.fields}
  and member ((f, v, sec) : phase Field.member) : phase Field.member =
    let f : phase Field.t =
      match f with
      | Method m -> Method (method_ m)
      | Constructor c -> Constructor {c with body = block (params Id.Map.empty c.params) c.body}
      | Nested_struct (x, ms) -> Nested_struct (x, List.map member ms)
      | Out_of_line_declaration (Method m) -> Out_of_line_declaration (Method (method_ m))
      | f -> f
    in
    (f, v, sec)
  in
  decl d

(* An initialiser invoked in place by a lambda capturing nothing, which is
   what this pass writes, is left as it is: the pass is a fixed point. *)
let invoke_capturing_initialisers (d : settled) : settled =
  let invoked_in_place : expr -> bool = function
    | Call (_, Lambda {params = []; capture = Written Nothing; body = [Return (Some _)]; _}, []) -> true
    | _ -> false
  in
  let rec decl : decl -> decl = function
    | Variable a when (not (invoked_in_place a.init)) && expr_contains_capturing_lambda a.init ->
      let returning : expr =
        Lambda
          { params = [];
            type_params = [];
            return_type = None;
            body = [Return (Some a.init)];
            capture = Written Nothing;
            moved = [];
            binders = [];
            modes = [];
            fixpoint = None }
      in
      Variable {a with init = call returning []}
    | Template (tps, c, inner) -> Template (tps, c, decl inner)
    | Namespace (id, ds) -> Namespace (id, List.map decl ds)
    | d -> d
  in
  decl d

(** {2 Methods and projections} *)

(* The type arguments a reference to the method [n] at [tys] writes
   ({!Unit_plan.Cpp_names.method_type_args}), and the erased instantiation
   for each variable the method's head must be written at that the use does
   not instantiate: the index of a natural transformation named unapplied,
   [@handle E : AE ~> itree E], which the lambda of its value binds, read
   by the slot the value fills at the erased index. *)
let method_type_args u n (tys : ty list) =
  let written = Unit_plan.Cpp_names.method_type_args u.Unit_plan.Context.callables n tys in
  let unsupplied =
    match Core_plan.Callable_abi.lookup u.Unit_plan.Context.callables n with
    | None -> []
    | Some abi ->
      List.filter_map
        (fun (p : Core_plan.Callable_abi.template_parameter) ->
          match (p.origin, p.write) with
          | From_scheme v, Writable when Core.Scheme.Var.ordinal v > List.length tys -> Some Cpp_ir.Type.Any
          | _ -> None )
        (Core_plan.Callable_abi.template_head abi)
  in
  written @ unsupplied

(* The lambda a methodified function [n] is written as where it is a value,
   its receiver at [pos].  It takes the function's parameters at the types the
   method was declared at, not [const auto &]: a generic lambda has no
   deducible signature, so whatever inspects one -- [crane_erase_fn] probing
   whether it accepts [std::any], [std::function] CTAD -- must instantiate its
   body to find out, and an instantiation that does not type-check is a hard
   error rather than a substitution failure.  A type mentioning a template
   parameter can only be spelled where that parameter is in scope, which a
   lambda in a static data member's initialiser is not, so such a type is left
   generic; a method planned nowhere leaves only the generic form. *)
let method_value u n (tys : ty list) pos : expr =
  let contains_tvar = Cpp_ir.Children.exists_type (function Variable _ | Auto -> true | _ -> false) in
  let spellable ty = if contains_tvar ty then None else Some ty in
  let receiver =
    match Unit_plan.Cpp_state.is_registered_method n with
    | None -> None
    | Some (epon_ref, _) ->
      let positions = Unit_plan.Cpp_state.lookup_method_ind_tvar_positions n in
      let ind_tys = List.filteri (fun i _ -> List.mem i positions) tys in
      (* Every one of the receiver's template parameters has to be recovered:
         an inductive spelled with too few is not a type. *)
      if List.length ind_tys <> Base.Table.get_ind_nb_tparams epon_ref then None
      else spellable (Entity_application (epon_ref, ind_tys, []))
  in
  let params, receiver_pos =
    match Unit_plan.Cpp_state.lookup_method_arity n with
    | arity when arity <= 1 -> ([receiver], 0)
    | arity ->
      (* The plan records the declared parameters in order, without the
         receiver's slot; each carries however many qualifiers the
         declaration gave it, and the lambda spells its own. *)
      let declared = Option.default [] (Core_plan.Callable_abi.method_params u.Unit_plan.Context.callables n) in
      let rec unqualified : ty -> ty = function Reference (_, t) | Const t -> unqualified t | t -> t in
      let param i =
        if i = pos then receiver
        else
          let i = if i > pos then i - 1 else i in
          Option.bind (List.nth_opt declared i) (fun ty -> spellable (unqualified ty))
      in
      (List.init arity param, pos)
  in
  Method_value
    { method_ = n;
      access = Dot;
      receiver = receiver_pos;
      params;
      type_args = method_type_args u n tys }

(* Whether a global is written as a function of its own, not a mapping's
   text. *)
let not_inline : phase Cpp_ir.Foreign.custom option -> bool =
  function None | Some {inline = None; _} -> true | _ -> false

let lower_method_calls u (d : settled) : settled =
  let rec fe (e : expr) : expr =
    match e with
    | Call (_, Entity (n, tys, ci), args) when not_inline ci -> (
      match Unit_plan.Cpp_names.lookup_method_this_pos n with
      | None -> Map.expr (rw ()) e
      | Some pos -> (
        match Base.Common.extract_at_pos pos args with
        | Some receiver, rest ->
          (* Every inductive is a value type, reached with a dot; [this] is a
             raw pointer and a dereference dereferences a smart one, and both
             are reached with an arrow instead.  A method takes its receiver
             as a const [this], so moving it gives the method nothing, and
             on a coinductive's projection picks the overload that copies the
             field out ({!Borrow_projection}). *)
          let receiver = match fe receiver with Move r -> r | r -> r in
          let ((access, receiver) : Access.t * expr) =
            match receiver with This -> (Arrow, This) | Dereference p -> (Arrow, p) | receiver -> (Dot, receiver)
          in
          let args = List.map fe rest in
          let type_args = method_type_args u n tys in
          Method_call {method_ = n; access; receiver; type_args; args}
        | None, _ -> Map.expr (rw ()) e ) )
    | Entity (n, tys, ci) when not_inline ci -> (
      match Unit_plan.Cpp_names.lookup_method_this_pos n with Some pos -> method_value u n tys pos | None -> e )
    | e -> Map.expr (rw ()) e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(* A projection reads a field, and the field's name does not depend on what
   the record was instantiated at, so its type arguments are ignored rather
   than required to be absent: one of a module obtained by functor
   application is applied at a type, and must still become a field read, not
   an ordinary call of a function a suppressed projection never has. *)
let lower_projections (d : settled) : settled =
  let rec fe (e : expr) : expr =
    match e with
    | Call (_, Entity (r, _, ci), record :: rest) when not_inline ci && Base.Table.is_projection r ->
      let args = List.map fe rest in
      Projection {projection = r; record = fe record; args}
    | Entity (r, _, ci) when not_inline ci && Base.Table.is_projection r -> Projection_value r
    | e -> Map.expr (rw ()) e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Choices} *)

(* A string literal outside any nested statement: as a [?:] branch it stays a
   [const char*], where the lambda's declared return type converted it. *)
let rec reads_string_literal (e : expr) =
  match e with
  | Literal (String _) -> true
  | _ ->
    let found = ref false in
    Cpp_ir.Subterms.expr ~expr:(fun e -> if not !found then found := reads_string_literal e) ~stmts:(fun _ -> ()) e;
    !found

(* The two values a lambda's body chooses between, when all it does is choose:
   a match of one alternative against the rest, an [if], or a mapped two-way
   case whose template is an [if]. *)
let chosen_values (l : phase Lambda.t) : (expr * expr * expr) option =
  match l with
  | {params = []; body = [Match (scrut, branches, wildcard)]; capture = Runs_in_place; _} -> (
    let returns_only (br : phase Match.branch) =
      match br with {field_bindings = []; extra_conditions = []; body = [Return (Some e)]; _} -> Some e | _ -> None
    in
    let tested (br : phase Match.branch) e1 e2 = Some (call (Holds_alternative br.ctor_type) [scrut.expr], e1, e2) in
    match (branches, wildcard) with
    | [br1; br2], None -> (
      match (returns_only br1, returns_only br2) with Some e1, Some e2 -> tested br1 e1 e2 | _ -> None )
    | [br1], Some [Return (Some e2)] -> ( match returns_only br1 with Some e1 -> tested br1 e1 e2 | None -> None )
    | _ -> None )
  | {params = []; body = [If {condition; then_ = [Return (Some e1)]; else_ = [Return (Some e2)]}]; _}
    when not (reads_string_literal e1 || reads_string_literal e2) ->
    Some (condition, e1, e2)
  | { params = [];
      body =
        [ Custom_match
            {scrutinee; branches = [{body = [Return (Some e1)]; _}; {body = [Return (Some e2)]; _}]; template; _} ];
      _ }
    when String.trim template = "if (%scrut) { %br0 } else { %br1 }"
         && not (reads_string_literal e1 || reads_string_literal e2) ->
    Some (scrutinee, e1, e2)
  | _ -> None

(* A branch of a choice, converted to the function type the lambda's return
   type joined its callables at: the conditional has no return type to convert
   them, and two callables -- two closures, a closure and a function name --
   have no common type of their own.  A branch that already is that function
   value is left alone. *)
let at_join_type (ret : ty option) (e : expr) : expr =
  let rec bare (t : ty) = match t with Const t | Reference (_, t) -> bare t | t -> t in
  match (Option.map bare ret, e) with
  | Some (Function _ as ft), Converting_construct (ft', [_]) when ft' = ft -> e
  | Some (Function _ as ft), _ -> Converting_construct (ft, [e])
  | _ -> e

(* The guards read the lambda as written, before anything nested inside it is
   rewritten: a nested conditional exposes the string literals its own lambda
   kept inside a statement. *)
let lower_conditionals (d : settled) : settled =
  let rec fe (e : expr) : expr =
    match e with
    | Call (_, Lambda l, []) -> (
      match chosen_values l with
      | Some (c, e1, e2) ->
        let e2 = at_join_type l.return_type (fe e2) in
        let e1 = at_join_type l.return_type (fe e1) in
        Conditional (fe c, e1, e2)
      | None -> Map.expr (rw ()) e )
    | e -> Map.expr (rw ()) e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(* Bottom-up, so that a move hoisted out of an inner access reaches the outer
   one, and one hoisted into a move already there is that move: the member
   read was moved already. *)
let lower_access_moves (d : settled) : settled =
  let rec fe (e : expr) : expr =
    match Map.expr (rw ()) e with
    | Access (acc, Move inner, id) -> Move (Access (acc, inner, id))
    | Access_call (acc, Move inner, m, args) -> Access_call (acc, inner, m, args)
    | Move (Move _ as moved) -> moved
    | e -> e
  and fs s = Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  Map.decl (rw ()) d

(** {2 Literal types} *)

let rec is_literal_type (ty : ty) =
  (not (is_any_shaped ty))
  &&
  match ty with
  | Shared_pointer _ | Void | Variable _ | Instance _ | Promoted_member _ | Any | Obligation _ | Auto | Polymorphic_callable _ -> false
  (* [std::function] erases what it holds. *)
  | Function _ | Decay _ -> false
  (* A mapping asks what the application it instantiates asks. *)
  | Foreign fr -> is_literal_type (Entity_application (fr.custom, fr.types, fr.values))
  (* A typed-mapped type is what its copy model says, before instantiation
     as after ({!instantiated_type}): a [BitCopy] type is, a
     [CopyComponents] one is when its components are, a type that
     duplicates or retains anything ([mpz_class], [std::string], a handle)
     is not -- its structured type names a class this pass cannot see
     into. *)
  | Entity_application (r, tys, _) when Base.Mapping_plan.is_type_head r ->
    Base.Mapping_plan.copies_cheaply (Base.Mapping_plan.find r) ~argument:(fun i ->
        match List.nth_opt tys i with Some t -> is_literal_type t | None -> false)
  | Entity_application (r, _, _) when is_axiom_type_ref r -> false
  | Entity_application (r, [], _) when Base.Table.is_custom_scalar_ref r -> true
  (* A generated inductive other than an enum has user-provided constructors
     that are not [constexpr], so it is not a literal type. *)
  | Entity_application ((GlobRef.IndRef _ as r), tys, _) ->
    Base.Table.is_enum_inductive r && List.for_all is_literal_type tys
  | Const t | Reference (_, t) | Pointer t | Non_deduced t | In_namespace (_, t) | Member (t, _) -> is_literal_type t
  | Variant (_, tys) -> List.for_all is_literal_type tys
  (* A defined constant with no arguments is an alias nothing here sees
     through, as is a named type with none. *)
  | Entity_application (GlobRef.ConstRef _, [], _) | Named (_, []) -> false
  (* An instantiated typed-mapped type that duplicates its value. *)
  | External (s, _) when Base.Mapping_plan.duplicates_name s -> false
  | Entity_application (_, tys, _) | Named (_, tys) | External (_, tys) -> List.for_all is_literal_type tys
  | Rebind (h, x) -> is_literal_type h && is_literal_type x
  | Carrier_parameter | Erased _ -> true
  | Type_of _ | Decltype_auto -> false
  (* An applied associated type is whatever the instance makes it. *)
  | Type_constructor _ | Apply _ -> false

let literal_signature ret params = List.for_all is_literal_type (ret :: List.map snd params)

let eligible b : phase Constexpr.t = if b then Eligible else Ineligible

let decide_constexpr (d : settled) : settled =
  let method_ (m : phase Method.t) =
    { m with
      constexpr = eligible (m.receiver = Static && (not m.no_pure) && literal_signature m.return_type m.params) }
  in
  let rec fields fs = List.map (fun ((f, vis, tag) : phase Field.member) -> (field f, vis, tag)) fs
  and field : phase Field.t -> phase Field.t = function
    | Method m -> Method (method_ m)
    | Out_of_line_declaration (Method m) -> Out_of_line_declaration (Method (method_ m))
    | Nested_struct (id, fs) -> Nested_struct (id, fields fs)
    | f -> f
  in
  let struct_ (s : phase Struct.t) = {s with fields = fields s.fields} in
  let rec decl : decl -> decl = function
    | Template (tps, c, d) -> Template (tps, c, decl d)
    | Namespace (r, ds) -> Namespace (r, List.map decl ds)
    | Function f ->
      let types, throws =
        match f.shape with
        | Definition (params, body) ->
          (List.map snd params, match body with [Return (Some (Abort _))] -> true | _ -> false)
        | Declaration params -> (List.map snd params, false)
      in
      Function
        { f with
          constexpr = eligible ((not (throws || f.no_pure)) && List.for_all is_literal_type (f.return_type :: types)) }
    | Variable a ->
      let literal =
        match a.init with
        | Numeral _ | Literal (Uint63 _ | Int _ | Bool _) | Enum_value _ -> true
        (* A mapped constant constructor of a literal type ([true]) is that
           type's literal. *)
        | Entity ((GlobRef.ConstructRef _ as r), [], _) -> Base.Table.is_custom r
        (* And so is its text once instantiated ({!instantiate_foreign}). *)
        | Foreign (Constant, {custom = GlobRef.ConstructRef _ as r; types = []; values = []; _}) -> Base.Table.is_custom r
        | _ -> false
      in
      Variable {a with constexpr = eligible (literal && is_literal_type a.type_)}
    | Struct s -> Struct (struct_ s)
    | Merged_struct_members s -> Merged_struct_members (struct_ s)
    | Member_definition ({member = Method m; _} as md) -> Member_definition {md with member = Method (method_ m)}
    | d -> d
  in
  decl d

(* A global is a constant too, built once before [main] (or, in a template,
   the first time it is read).  Under [Set Crane SharedVariant], where the
   blocks it holds are the runtime's own, one whose type is not a literal
   type is initialised through [crane::immortal], as a function's constants
   are ({!Constants}): no copy or drop of anything it holds then touches a
   count. *)
let immortal_globals (d : settled) : settled =
  let rec decl : decl -> decl = function
    | Variable ({constexpr = Ineligible; _} as a) when not (is_literal_type a.type_) ->
      Variable {a with init = call (Runtime Cpp_ir.Crane_rt.Immortal) [a.init]}
    | Template (tps, c, d) -> Template (tps, c, decl d)
    | Namespace (r, ds) -> Namespace (r, List.map decl ds)
    | d -> d
  in
  if Base.Table.shared_variant () then decl d else d

(** {2 Free type variables} *)

let tvar_is = Cpp_ir.Type.is_variable_named

(** Every spelling of every type variable [ty] names: the parameter name a
    variable was given and the positional name its index prints as. *)
let tvar_spellings (ty : ty) =
  let acc = ref Id.Set.empty in
  ignore
    (Cpp_ir.Children.exists_type
       (fun (t : ty) ->
         ( match t with
         | Variable (Named n) -> acc := Id.Set.add n !acc
         | Variable (Index (i, name)) ->
           Option.iter (fun n -> acc := Id.Set.add n !acc) name;
           acc := Id.Set.add (Cpp_ir.Type.positional_id i) !acc
         | _ -> () );
         false )
       ty );
  !acc

(** [bind_free_tvars decl] spells [std::any] every type variable a body names
    that nothing in scope declares.

    A declaration's head is the authority on what type variables it has.  The
    head is built from the instance context a definition sits in; the body is
    generated against the Core type, which still carries the definition's own
    [forall].  Where the two disagree the body wins nothing -- it names [T2]
    under a head declaring [T1], and a name nothing declares does not compile.
    Erasing the use is the same repair {!Core_plan.Head_relaxation.settle_lowered_lambda} makes for a
    lambda, one level up, and for the same reason: half a quantifier is worth
    less than none.

    Scope is threaded rather than collected, because it genuinely nests -- a
    function template inside a struct template inside a namespace, and a
    lambda with template parameters of its own inside all three.  The
    signature counts as declaring: whatever a parameter or the return type
    names, the head had to declare for the signature itself to compile, so the
    body may name it too.

    Only bodies are rewritten.  A signature naming a variable its head does
    not declare is the same defect, but the honest repair there is a different
    one -- give the head the parameter -- and erasing it here would hide the
    case rather than fix it. *)
let bind_free_tvars (d : settled) : settled =
  let add_ids ids bound = List.fold_left (fun acc id -> Id.Set.add id acc) bound ids in
  let add_ty ty bound = Id.Set.union (tvar_spellings ty) bound in
  let add_tys tys bound = List.fold_left (fun acc t -> add_ty t acc) bound tys in
  let erase bound =
    Types.map (fun (t : ty) ->
        match t with Variable _ when not (Id.Set.exists (fun b -> tvar_is b t) bound) -> Any | _ -> t )
  in
  (* A lambda is the one expression that introduces type variables, so it is
     the one expression this has to spell out. *)
  let rec fe bound (e : expr) : expr =
    match e with
    | Lambda l ->
      let bound = add_ids l.type_params bound in
      Lambda (Map.lambda (rw bound) l)
    | _ -> Map.expr (rw bound) e
  and fs bound (s : stmt) : stmt =
    match Map.stmt (rw bound) s with
    (* A structured binding writes none of its field types -- [const auto
       &[a0, a1]] spells only the names -- so a free variable among them is
       not a name the compiler can fail on, and erasing it would convert an
       imprecision in the program into a decision about representation, which
       the printer then has to paper over with a cast at every use.  Restore
       them from the statement as it came in. *)
    | Match (scrut, branches', dflt) ->
      let restore (b' : phase Match.branch) (b : phase Match.branch) = {b' with field_bindings = b.field_bindings} in
      let branches =
        match s with
        | Match (_, branches, _) when List.length branches = List.length branches' ->
          List.map2 restore branches' branches
        | _ -> branches'
      in
      Match (scrut, branches, dflt)
    | s' -> s'
  and rw bound = rewriter ~expr:(fe bound) ~stmt:(fs bound) ~type_:(erase bound) () in
  let body bound stmts = List.map (fs bound) stmts in
  let method_scope bound (m : phase Method.t) =
    bound |> add_ids (List.map snd m.type_params) |> add_ty m.return_type |> add_tys (List.map snd m.params)
  in
  let member bound : phase Out_of_line.t -> phase Out_of_line.t = function
    | Method m ->
      let bound = method_scope bound m in
      Method {m with body = body bound m.body}
    | Destructor stmts -> Destructor (body bound stmts)
  in
  let rec field bound ((f, vis, tag) as fld : phase Field.member) : phase Field.member =
    match f with
    | Method m ->
      let bound = method_scope bound m in
      (Method {m with body = body bound m.body}, vis, tag)
    | Constructor c ->
      let bound = bound |> add_ids (List.map snd c.type_params) |> add_tys (List.map snd c.params) in
      (Constructor {c with body = body bound c.body}, vis, tag)
    | Destructor stmts -> (Destructor (body bound stmts), vis, tag)
    | Nested_struct (id, fields) -> (Nested_struct (id, List.map (field bound) fields), vis, tag)
    (* An out-of-line declaration is the half without a body; the body is the
       member definition that follows, and is reached there. *)
    | _ -> fld
  in
  let rec go bound (d : decl) : decl =
    match d with
    | Template (tps, cstr, inner) -> Template (tps, cstr, go (add_ids (List.map snd tps) bound) inner)
    | Namespace (r, decls) -> Namespace (r, List.map (go bound) decls)
    | Struct st -> Struct (struct_ bound st)
    | Merged_struct_members st -> Merged_struct_members (struct_ bound st)
    | Member_definition dm ->
      let bound = add_ids (List.map snd dm.type_params) bound in
      Member_definition {dm with member = member bound dm.member}
    | Function ({shape = Definition (params, stmts); return_type; _} as f) ->
      let bound = bound |> add_ty return_type |> add_tys (List.map snd params) in
      Function {f with shape = Definition (params, body bound stmts)}
    (* A global's initialiser is a body like any other, and its declared type
       is as much a signature as a function's return type. *)
    | Variable a -> Variable {a with init = fe (add_ty a.type_ bound) a.init}
    | _ -> d
  and struct_ bound (st : phase Struct.t) =
    let bound = add_ids (List.map snd st.type_params) bound in
    {st with fields = List.map (field bound) st.fields}
  in
  go Id.Set.empty d

(** {2 The seam} *)

(** Whether [ty] mentions anywhere a global with no C++ name, asked of the
    type as the printer writes it: an application of a nameless constructor
    comes out as its argument ({!Base.Type_util.has_no_cpp_spelling}). *)
let has_no_cpp_spelling (ty : ty) =
  let as_printed =
    Types.map
      (fun (t : ty) ->
        match t with Apply (Entity_application (r, _, _), [arg]) when Base.Type_util.ref_has_no_cpp_name r -> arg | t -> t )
      ty
  in
  Cpp_ir.Children.exists_type
    (function Entity_application (r, _, _) -> Base.Type_util.ref_has_no_cpp_name r | _ -> false)
    as_printed

(** Report what {!has_no_cpp_spelling} saw of a custom match's binder.

    Two audiences.  A [Crane Extract Skip] on a constant that a custom
    template later needs {e by name} degrades silently: the binder becomes
    [std::any] and the only symptom is a type error a long way downstream, so
    that one is always warned about, naming the directive to remove.  A module
    left out by [Crane Extract Skip Module] was left out wholesale and on
    purpose, so it is not worth a word unless asked.

    [CRANE_DBG_UNSPELLABLE] adds the full shape.  The ordinal is the
    discriminator: firings are reported in the order declarations are
    finished, which is the only handle on {e which} site fired when several
    share a custom template, and the alternative -- a table of the
    declaration being finished -- is the thing that must not be built. *)
let unspellable_firings = ref 0

let unspellable_warned : (string, unit) Hashtbl.t = Hashtbl.create 7

let report_unspellable where (ty : ty) =
  let empty_custom = ref [] and skipped_mod = ref [] in
  ignore
    (Cpp_ir.Children.exists_type
       (fun (t : ty) ->
         match t with
         | Entity_application (r, _, _) when Base.Type_util.ref_has_no_cpp_name r ->
           let n = Pp.string_of_ppcmds (GlobRef.print r) in
           if Base.Type_util.ref_has_no_spelling r then empty_custom := n :: !empty_custom
           else skipped_mod := n :: !skipped_mod;
           false
         | _ -> false )
       ty );
  incr unspellable_firings;
  List.iter
    (fun n ->
      if not (Hashtbl.mem unspellable_warned n) then begin
        Hashtbl.add unspellable_warned n ();
        Feedback.msg_warning
          (Pp.str
             (Printf.sprintf
                "crane: a custom template needs %s by name, but [Crane Extract Skip] removed it, so the binder is \
                 typed std::any and the type is lost here.  If %s is still reachable, drop the directive that skips \
                 it."
                n n ) )
      end )
    (List.rev !empty_custom);
  if Sys.getenv_opt "CRANE_DBG_UNSPELLABLE" <> None then begin
    let shape : ty -> string = function
      | Entity_application _ -> "Entity_application"
      | Apply _ -> "Apply"
      | Member _ -> "Member"
      | Variable _ -> "Variable"
      | Instance _ -> "Instance"
      | Promoted_member _ -> "Promoted_member"
      | Named _ -> "Named"
      | External _ -> "External"
      | Non_deduced _ -> "Non_deduced"
      | Rebind _ -> "Rebind"
      | Carrier_parameter -> "Carrier_parameter"
      | Reference (Forwarding, _) -> "Reference (Forwarding, _)"
      | Type_of _ -> "Type_of"
      | Decltype_auto -> "Decltype_auto"
      | Type_constructor _ -> "Type_constructor"
      | Any -> "Any"
      | _ -> "other"
    in
    let tagged tag l = List.map (fun n -> n ^ " [" ^ tag ^ "]") l in
    Feedback.msg_warning
      (Pp.str
         (Printf.sprintf "crane: firing %d: %s yields std::any; outermost %s; nameless globs: %s" !unspellable_firings
            where (shape ty)
            (String.concat ", "
              (tagged "empty custom" (List.rev !empty_custom) @ tagged "skipped module" (List.rev !skipped_mod))) ) )
  end

(* Whether the template of [m] writes down the type of branch [i]'s binder
   [j], [p], which C++ cannot spell. *)
let unspellable_binder (m : phase Custom_match.t) =
  let written = Cpp_ir.Foreign_template.match_template (custom_match_text m) in
  fun i j (p : phase Custom_match.param) ->
    List.mem (Cpp_ir.Foreign_template.Br_var_ty (i, j)) written && has_no_cpp_spelling p.type_

(* An unknown representation in [ty] settled into [std::any], inside a
   carrier abstraction's body too: {!Cpp_ir.Types.map} stops at a type
   constructor, whose body is still written down where the carrier is minted
   an alias template. *)
let settle_opaque (ty : ty) : ty =
  let in_body = Types.rewrite (fun (t : ty) -> match t with Obligation Opaque_type -> Some Any | _ -> None) in
  Types.map
    (fun (t : ty) ->
      match t with Obligation Opaque_type -> Any | Type_constructor body -> Type_constructor (in_body body) | t -> t )
    ty

let materialise (d : decl) : settled =
  let spelled (m : phase Custom_match.t) =
    let unspellable = unspellable_binder m in
    fun i (b : phase Custom_match.branch) : phase Custom_match.branch ->
      let params =
        List.mapi
          (fun j (p : phase Custom_match.param) ->
            if unspellable i j p then begin
              report_unspellable (Printf.sprintf "branch %d var %d of %s" i j (custom_match_text m)) p.type_;
              {p with type_ = Any}
            end
            else p )
          b.params
      in
      {b with params}
  in
  let rec fe e = Map.expr (rw ()) e
  and fs (s : stmt) : stmt =
    match s with
    | Custom_match m -> Map.stmt (rw ()) (Custom_match {m with branches = List.mapi (spelled m) m.branches})
    | s -> Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:settle_opaque () in
  Map.decl (rw ()) d

let writes_unspellable_binder (d : settled) =
  let exception Found in
  let rec fe e = Map.expr (rw ()) e
  and fs (s : stmt) : stmt =
    ( match s with
    | Custom_match m ->
      let unspellable = unspellable_binder m in
      List.iteri
        (fun i (b : phase Custom_match.branch) ->
          List.iteri (fun j p -> if unspellable i j p then raise_notrace Found) b.params )
        m.branches
    | _ -> () );
    Map.stmt (rw ()) s
  and rw () = rewriter ~expr:fe ~stmt:fs ~type_:same_type () in
  match ignore (Map.decl (rw ()) d) with () -> false | exception Found -> true
