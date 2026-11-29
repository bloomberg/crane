(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(* The quantifier [t] is, through solved metavariables. *)
let quantifier t =
  match Base.Core_util.core_resolve t with
  | Core.Type.Forall q -> Some q
  | _ -> None

(* [v], of type [Forall q], at the box: [fun _ => v Unknown], a callable
   past the erased slot a type argument takes, as a value of [Boxed q] is. *)
let box v =
  Core.Expr.Lambda
    { parameter = Core.Binder_name.Anonymous;
      parameter_type = Core.Type.Erased Core.Erasure_reason.Type_argument;
      body =
        Core.Expr.Instantiate
          {value = Base.Core_util.ast_lift 1 v; type_argument = Core.Type.Unknown; occurrence = Core.Occurrence.fresh ()} }

let rec expr (e : Core.Expr.extracted) : Core.Expr.extracted =
  match e with
  | Core.Expr.Coerce {source_type; target_type; value; occurrence} -> (
    let value = expr value in
    match (quantifier source_type, quantifier target_type) with
    | Some q, None ->
      Core.Expr.Coerce {source_type = Core.Type.Boxed_quantifier q; target_type; value = box value; occurrence}
    | _ -> Core.Expr.Coerce {source_type; target_type; value; occurrence} )
  | e -> Base.Core_util.ast_map expr e

let decl = function
  | (Core.Decl.Inductive _ | Core.Decl.Type_alias _) as d -> d
  | Core.Decl.Value v -> Core.Decl.Value {v with body = expr v.body}
  | Core.Decl.Recursive_group defs ->
    Core.Decl.Recursive_group
      (Core.Nonempty.map (fun (d : _ Core.Recursion.Definition.at) -> {d with body = expr d.body}) defs)

let structure = Modutil.map_struct decl
