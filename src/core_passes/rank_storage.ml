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

(* Whether a quantifier occurs anywhere in [t]. *)
let holds_quantifier t = Base.Core_util.exists_core_type (function Core.Type.Forall _ -> true | _ -> false) t

(* Whether [t] has a quantifier where C++ writes a type for the value: inside
   a type argument. *)
let stores_quantifier t =
  Base.Core_util.exists_core_type
    (function
      | Core.Type.Global_app {type_arguments; _} | Core.Type.Variable_app {arguments = type_arguments; _} ->
        List.exists holds_quantifier type_arguments
      | _ -> false)
    t

let check struc =
  if Base.Probe.checking () then (
    let report what = Base.Probe.violation "rank storage" Pp.(str ("a quantified value " ^ what)) in
    ignore
      (Modutil.struct_ast_search
         (fun e ->
           ( match e with
           | Core.Expr.Coerce {source_type; target_type; _}
             when Option.has_some (quantifier source_type) && not (Option.has_some (quantifier target_type)) ->
             report "flows into a type that is no quantifier, unboxed"
           | Core.Expr.Global use ->
             Option.iter
               (fun inst ->
                 Core.Scheme.Instantiation.fold
                   (fun _ (s : _ Core.Type.at Core.Scheme.slot) () ->
                     match s.solution with
                     | Core.Scheme.Type t when holds_quantifier t -> report "instantiates a scheme variable"
                     | _ -> () )
                   inst () )
               (Core.Global_use.instantiation use)
           | _ -> () );
           ignore (Base.Core_util.ast_map_types (fun t -> if stores_quantifier t then report "is a type argument"; t) e);
           false )
         struc ) )

let structure struc =
  let struc = Modutil.map_struct decl struc in
  check struc;
  struc
