(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

open Names

type expr = Cpp_ir.Lowered.Expr.t

(** The fewest elements a chain is built from by the list factory. *)
let min_elements = 3

(** Whether [e] names no variable and not [this]. *)
let closed (e : expr) =
  let exception Found in
  let rec expr (e : expr) =
    match e with
    | This | Shared_from_this _ -> raise_notrace Found
    | e -> Cpp_ir.Children.expr v e
  and stmt s = Cpp_ir.Children.stmt v s
  and v : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore} in
  Cpp_ir.Variables.free_in_expr e = [] && match expr e with () -> true | exception Found -> false

(** The list-shaped inductive [e] constructs, its shape and the qualifier
    its factory is called through, where [e] is a call of a constructor's
    factory. *)
let factory_call (e : expr) =
  match e with
  | Call ({constructs = Some c; _}, Type_member (q, _), _) ->
    Option.map (fun shape -> (c, shape, q)) (Core_plan.List_shape.of_inductive c)
  | _ -> None

(** The elements of the chain of [shape]'s constructors [e], in the order
    written, if it ends in the constructor without fields and each element
    is {!closed}. *)
let elements (shape : Core_plan.List_shape.t) (e : expr) =
  let rec go acc (e : expr) =
    match e with
    | Call ({constructs = Some c; _}, Type_member _, []) when GlobRef.CanOrd.equal c shape.nil -> Some acc
    | Call ({constructs = Some c; _}, Type_member _, [a; b]) when GlobRef.CanOrd.equal c shape.cons ->
      let x, rest = if shape.tail_first then (b, a) else (a, b) in
      if closed x then go (x :: acc) rest else None
    | _ -> None
  in
  (* The chain is walked from its outermost constructor: a tail-first one
     holds its last element there, an element-first one its first. *)
  Option.map (fun xs -> if shape.tail_first then xs else List.rev xs) (go [] e)

(** The type [shape]'s list factory takes an element at, called through
    the qualifier [q]: the qualifier's type argument for the parameter the
    element's field holds, where the field holds a parameter and the
    qualifier writes one argument for each; or the type the field holds,
    where that is a type constant mapped to a C++ type. *)
let element_type (shape : Core_plan.List_shape.t) (q : Cpp_ir.Lowered.Type.t) =
  let field =
    match Base.Table.get_ctor_ip_types_opt shape.cons with
    | Some [a; b] -> Some (Base.Core_util.core_resolve (if shape.tail_first then b else a))
    | _ -> None
  in
  let rec args (q : Cpp_ir.Lowered.Type.t) = match q with In_namespace (_, q) -> args q | Entity_application (_, ts, _) -> Some ts | _ -> None in
  match (field, args q) with
  | Some (Core.Type.Variable {variable = k; _}), Some ts
    when Base.Table.get_ind_hkt_params shape.cons = [] && List.length ts = Base.Table.get_ind_nb_tparams shape.cons ->
    List.nth_opt ts (k - 1)
  | Some (Core.Type.Global_app {head; type_arguments = []; index_arguments = []}), _
    when Base.Mapping_plan.is_type_head head ->
    Some (Base.Mapping_plan.cpp_type (Base.Mapping_plan.find head) [])
  | _ -> None

let rec expr (e : expr) : expr =
  let chain =
    Option.bind (factory_call e) (fun (c, shape, q) ->
        match elements shape e with
        | Some xs when List.length xs >= min_elements -> Some (c, shape, q, xs)
        | _ -> None )
  in
  match chain with
  | Some (c, shape, q, xs) ->
    let ind = match c with GlobRef.ConstructRef (ind, _) -> GlobRef.IndRef ind | r -> r in
    List_literal (ind, Type_member (q, Base.Common.list_factory), element_type shape q, List.map expr xs)
  | None -> Cpp_ir.Map.expr (rewrite ()) e

and rewrite () = Cpp_ir.Map.make ~expr ~stmt:(fun s -> Cpp_ir.Map.stmt (rewrite ()) s) ~type_:Fun.id ()

let decl d = Cpp_ir.Map.decl (rewrite ()) d
