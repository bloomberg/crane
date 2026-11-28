(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(* Whether [t] holds a quantifier or a quantified variable. *)
let quantified t =
  Base.Core_util.exists_core_type (function Core.Type.Forall _ | Core.Type.Bound _ -> true | _ -> false) t

let rec type_ : type p. p Core.Type.at -> p Core.Type.at =
 fun t ->
  if not (quantified t) then t
  else
    match t with
    | Core.Type.Forall {body; _} ->
      Core.Type.Arrow {parameter = Core.Type.Erased Core.Erasure_reason.Type_argument; result = type_ body}
    | Core.Type.Bound _ -> Core.Type.Unknown
    | Core.Type.Arrow {parameter; result} -> Core.Type.Arrow {parameter = type_ parameter; result = type_ result}
    | Core.Type.Global_app g -> Core.Type.Global_app {g with type_arguments = List.map type_ g.type_arguments}
    | Core.Type.Variable_app v -> Core.Type.Variable_app {v with arguments = List.map type_ v.arguments}
    | Core.Type.Meta {contents = Some u; _} -> type_ u
    | t -> t

let erased_type_argument = Core.Expr.Erased_value Core.Erasure_reason.Type_argument

(* [f] applied to [args], extended when [f] is the application an
   instantiation became. *)
let extend f args =
  match f with
  | Core.Expr.Apply {callee; arguments} -> Core.Expr.Apply {callee; arguments = arguments @ args}
  | f -> Core.Expr.Apply {callee = f; arguments = args}

let rec expr e =
  match e with
  | Core.Expr.Type_lambda {body; _} ->
    Core.Expr.Lambda
      { parameter = Core.Binder_name.Anonymous;
        parameter_type = Core.Type.Erased Core.Erasure_reason.Type_argument;
        body = Base.Core_util.ast_lift 1 (expr body) }
  | Core.Expr.Instantiate {value = Core.Expr.Instantiate _ as value; _} -> extend (expr value) [erased_type_argument]
  | Core.Expr.Instantiate {value; _} -> Core.Expr.Apply {callee = expr value; arguments = [erased_type_argument]}
  | Core.Expr.Apply {callee = Core.Expr.Instantiate _ as callee; arguments} ->
    extend (expr callee) (List.map expr arguments)
  | e -> Base.Core_util.ast_map expr e

let term e = Base.Core_util.ast_map_types type_ (expr e)

let decl = function
  | Core.Decl.Inductive _ as d -> d
  | Core.Decl.Type_alias a -> Core.Decl.Type_alias {a with body = type_ a.body}
  | Core.Decl.Value v -> Core.Decl.Value {v with body = term v.body; type_ = type_ v.type_}
  | Core.Decl.Recursive_group defs ->
    Core.Decl.Recursive_group
      (Core.Nonempty.map
         (fun (d : _ Core.Recursion.Definition.at) -> {d with body = term d.body; type_ = type_ d.type_})
         defs )

let spec = function
  | Core.Signature.Declaration.Inductive _ as s -> s
  | Core.Signature.Declaration.Type t -> Core.Signature.Declaration.Type {t with body = Option.map type_ t.body}
  | Core.Signature.Declaration.Value v ->
    Core.Signature.Declaration.Value {v with body = term v.body; type_ = type_ v.type_}

(* Under [CRANE_CHECK_IR]: no quantifier is left for the back end. *)
let check struc =
  if Base.Probe.checking () then (
    let left what = Base.Probe.violation "quantifier compat" Pp.(str ("a " ^ what ^ " survived erasure")) in
    if Modutil.struct_ast_search (function Core.Expr.Type_lambda _ | Core.Expr.Instantiate _ -> true | _ -> false) struc
    then left "type abstraction or instantiation";
    Modutil.struct_iter
      (fun d ->
        List.iter
          (fun (fd : _ Core.Recursion.Definition.at) ->
            if quantified fd.type_ then left "quantified declaration type";
            ignore
              (Base.Core_util.ast_map_types
                 (fun t ->
                   if quantified t then left "quantified annotation";
                   t )
                 fd.body ) )
          (Base.Core_util.term_defs d) )
      (fun _ -> ())
      (fun _ -> ())
      struc )

let structure struc =
  let struc = Modutil.map_struct ~spec ~with_type:type_ decl struc in
  check struc;
  struc
