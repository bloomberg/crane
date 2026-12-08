(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether evaluating an expression may have an effect.  See
    [effects.mli]. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t
type stmt = Cpp_ir.Lowered.Stmt.t
type decl = Cpp_ir.Lowered.Decl.t

module Op = Base.Mapping_operation

type call = Pure | Effectful

let of_bool effectful = if effectful then Effectful else Pure

(* Whether Crane runs a computation in the monad [m] directly, its effects
   where the computation is evaluated: every monad but one kept as a tree
   ({!Core_plan.Effects.Reified}), whose computations are values. *)
let runs_directly m = Core_plan.Effects.mode_of_monad m = Core_plan.Effects.Sequential

(* Whether [ty] is an action: a computation in a monad Crane runs
   directly, seen through aliases. *)
let is_action ty = match Base.Type_util.type_monad ty with Some m -> runs_directly m | None -> false

(* Whether [ty] mentions a monadic action anywhere: as a domain, a
   codomain, a type argument, or inside an alias's expansion.  A type
   variable is a value; one applied, [M A], may be an action. *)
let rec mentions_action : 'p. 'p Core.Type.at -> bool =
 fun ty ->
  is_action ty
  ||
  match Base.Type_util.resolve_meta ty with
  | Arrow {parameter; result} -> mentions_action parameter || mentions_action result
  | Global_app {head; type_arguments; _} -> (
    List.exists mentions_action type_arguments
    ||
    match head with
    | ConstRef kn -> (
      match Base.Table.lookup_typedef_unchecked kn with
      | Some body -> mentions_action (Base.Core_util.type_subst_list type_arguments (Core.Widen.type_ body))
      | None -> false )
    | _ -> false )
  | Variable_app _ -> true
  | Forall q | Boxed_quantifier q -> mentions_action q.body
  | _ -> false

(* [Some (mentions_action t)] for the type [t] of the definition a helper
   [r] was lifted out of, [None] where [r] is no such helper or its
   definition has no registered type. *)
let lifted_from_action r =
  match Option.bind (Base.Lifted.of_ref r) Base.Lifted.origin with
  | Some origin -> (
    match Base.Table.inspect_type origin {read = mentions_action} with
    | b -> Some b
    | exception Not_found -> None )
  | None -> None

type t = {function_values : call}

let callee fx (r : GlobRef.t) : call =
  match r with
  | ConstructRef _ when Base.Mapping_plan.is_event_constructor r -> Effectful
  | ConstructRef _ -> Pure
  | _ when Base.Table.is_mapped_operation r -> of_bool ((Op.find r).purity <> Pure)
  | _ -> (
    match
      Base.Table.inspect_type r
        {read = (fun ty -> match Base.Type_util.codomain_monad ty with Some m -> runs_directly m | None -> false)}
    with
    | monadic -> of_bool monadic
    | exception Not_found -> (
      match lifted_from_action r with
      | Some b -> of_bool b
      | None when Base.Lifted.of_ref r <> None -> fx.function_values
      | None -> of_bool (not (Base.Table.is_inline_custom r)) ) )

(* Whether a body defining [entity] runs no action: see [of_decl]. *)
let body_runs_none (entity : GlobRef.t option) =
  match entity with
  | None -> true
  | Some r -> (
    match Base.Table.inspect_type r {read = (fun ty -> not (mentions_action ty))} with
    | b -> b
    | exception Not_found -> lifted_from_action r = Some false )

(* Whether each body and initialiser [d] defines runs no action, and [d]
   defines one. *)
let runs_none (d : decl) : bool =
  let path (p : _ Cpp_ir.Grammar.Function.path) = fst (List.fold_left (fun _ x -> x) p.outer p.inner) in
  let rec member ((m, _, _) : _ Cpp_ir.Grammar.Field.member) =
    match m with
    | Method mt | Out_of_line_declaration (Method mt) -> [body_runs_none mt.globref]
    | Nested_struct (_, _, ms) -> List.concat_map member ms
    | _ -> []
  in
  let rec bodies (d : decl) : bool list =
    match d with
    | Function ({shape = Definition _; _} as f) -> [body_runs_none (Some (path f.path))]
    | Variable v -> [body_runs_none (Some v.ref_)]
    | Template (_, _, d) -> bodies d
    | Namespace (_, ds) -> List.concat_map bodies ds
    | Struct s | Merged_struct_members s -> List.concat_map member s.fields
    | Member_definition {member = Method mt; _} -> [body_runs_none mt.globref]
    | _ -> []
  in
  match bodies d with [] -> false | bs -> List.for_all Fun.id bs

let of_decl (d : decl) : t = {function_values = of_bool (not (runs_none d))}

(* What evaluating [e] does itself, its subexpressions aside. *)
type node =
  | Calls of call  (** a call whose callee is classified so *)
  | Runs_in_place of stmt list  (** a lambda invoked where it is written *)
  | Defers  (** a lambda: nothing of it is evaluated here *)
  | Evaluates  (** its subexpressions, and nothing of its own *)

let node fx (e : expr) : node =
  match e with
  | Lambda _ -> Defers
  | Call (_, Lambda l, _) -> Runs_in_place l.body
  (* An event's constructor performs it ({!Base.Mapping_plan.is_event_constructor}). *)
  | Entity ((ConstructRef _ as r), _, _) | Call (_, Entity ((ConstructRef _ as r), _, _), _)
    when Base.Mapping_plan.is_event_constructor r ->
    Calls Effectful
  | Call ({constructs = Some _; _}, _, _) -> Calls Pure
  | Call (_, Entity (r, _, _), _) | Method_call {method_ = r; _} -> Calls (callee fx r)
  | Call (_, (Allocate _ | Runtime _ | Variant_get _ | Holds_alternative _), _) -> Calls Pure
  | Call (_, Foreign (_, f), _) | Foreign (_, f) -> Calls (callee fx f.custom)
  | Mapped_operation (r, _) -> Calls (callee fx r)
  | Call _ | Erased_call _ | Tolerant_call _ | Projection {args = _ :: _; _} -> Calls fx.function_values
  | _ -> Evaluates

let rec expr fx (e : expr) : bool =
  match node fx e with
  | Calls Effectful -> true
  | Defers -> false
  | Runs_in_place body -> stmts fx body || subterms fx e
  | Calls Pure | Evaluates -> subterms fx e

(* Whether a subexpression of [e], or a statement it holds, may have an
   effect.  An immediately invoked lambda's body is read by [expr]; the
   lambda itself, a subexpression, {!Defers}. *)
and subterms fx (e : expr) : bool =
  let found = ref false in
  Cpp_ir.Subterms.expr
    ~expr:(fun e -> if not !found then found := expr fx e)
    ~stmts:(fun ss -> if not !found then found := stmts fx ss)
    e;
  !found

and stmts fx (ss : stmt list) : bool = List.exists (stmt fx) ss

and stmt fx (s : stmt) : bool =
  let found = ref false in
  Cpp_ir.Subterms.stmt
    ~expr:(fun e -> if not !found then found := expr fx e)
    ~stmts:(fun ss -> if not !found then found := stmts fx ss)
    s;
  !found

let may_have_effect = expr
let effect_free fx e = not (expr fx e)
