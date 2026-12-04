(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An instance field holding an instance written inline is an instance of
    its own.  See [instance_fields.mli]. *)

open Names

(* [e] without the wrappers extraction may leave around a construction, and
   the function putting them back. *)
let rec unwrap (e : Core.Expr.extracted) =
  match e with
  | Core.Expr.Coerce ({value; _} as c) ->
    let v, rewrap = unwrap value in
    (v, fun v -> Core.Expr.Coerce {c with value = rewrap v})
  | Core.Expr.Boxed_value ({value; _} as c) ->
    let v, rewrap = unwrap value in
    (v, fun v -> Core.Expr.Boxed_value {c with value = rewrap v})
  | Core.Expr.Lambda_group_barrier ({value; _} as c) ->
    let v, rewrap = unwrap value in
    (v, fun v -> Core.Expr.Lambda_group_barrier {c with value = rewrap v})
  | e -> (e, Fun.id)

(* The class [c] a construction by [constructor] builds an instance of. *)
let constructed_class constructor =
  match constructor with
  | GlobRef.ConstructRef (ind, _) when Base.Table.is_typeclass (GlobRef.IndRef ind) -> Some (GlobRef.IndRef ind)
  | _ -> None

(* The class-typed fields of [cls], by position: [Some] of its projection
   and type for a field whose type is a class. *)
let instance_fields cls =
  List.map
    (fun {Core.Record.Field.projection; type_} ->
      match (projection, type_) with
      | Some fr, (Core.Type.Global_app {head = r; _} as ty) when Base.Table.is_typeclass r -> Some (fr, Core.Widen.type_ ty)
      | _ -> None )
    (Base.Table.get_record_field_bindings cls)

(* The items of the module [mp] holding [items], each instance's inline
   field instances declared ahead of it. *)
let rec items mp (l : (Id.t * Core.Module.Structure_item.extracted) list) =
  let taken = ref (Id.Set.of_list (List.map fst l)) in
  let fresh base =
    let rec go n =
      let id = Id.of_string (if n = 0 then base else base ^ string_of_int n) in
      if Id.Set.mem id !taken then go (n + 1) else id
    in
    let id = go 0 in
    taken := Id.Set.add id !taken;
    id
  in
  (* [body], an instance named [owner], with its inline field instances
     replaced by the names of definitions made of them; those definitions
     come first, in field order, each with its own made before it. *)
  let rec lift owner (body : Core.Expr.extracted) =
    let inner, rewrap = unwrap body in
    match inner with
    | Core.Expr.Construct ({constructor; arguments; result_type = outer_ty; _} as c) -> (
      match constructed_class constructor with
      | Some cls ->
        let fields = instance_fields cls in
        if List.length fields <> List.length arguments then ([], body)
        else
          let made, arguments =
            List.split
              (List.map2
                 (fun field arg ->
                   match (field, fst (unwrap arg)) with
                   | Some (fr, field_ty), Core.Expr.Construct {constructor = sub; _}
                     when constructed_class sub <> None ->
                     (* The field's type at the instance's class arguments:
                        [ToStr unary] at [unary := bool] is [ToStr bool].
                        The construction was checked against the field's
                        type, so it names the class's variables, which mean
                        nothing at the top level: they are read at the same
                        arguments throughout. *)
                     let at_arguments =
                       match outer_ty with
                       | Core.Type.Global_app {type_arguments; _} -> Base.Core_util.type_subst_list type_arguments
                       | _ -> Fun.id
                     in
                     let result_type = at_arguments field_ty in
                     let arg = Base.Core_util.ast_map_types at_arguments arg in
                     let l =
                       fresh
                         (Id.to_string (Base.Common.label_of_r owner)
                         ^ "_"
                         ^ Id.to_string (Base.Common.label_of_r fr))
                     in
                     let r = GlobRef.ConstRef (Constant.make2 mp l) in
                     let before, sub_body = lift r arg in
                     Base.Table.add_type r result_type;
                     ( before
                       @ [ ( l,
                             Core.Module.Structure_item.Declaration
                               (Core.Decl.Value {entity = r; body = sub_body; type_ = result_type}) ) ],
                       Core.Expr.Global (Core.Global_use.monomorphic r) )
                   | _ -> ([], arg) )
                 fields arguments )
          in
          (List.concat made, rewrap (Core.Expr.Construct {c with arguments}))
      | None -> ([], body) )
    | _ -> ([], body)
  in
  List.concat_map
    (fun ((lbl, se) : Id.t * Core.Module.Structure_item.extracted) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Value ({entity = r; body; _} as d))
        when not (Base.Table.is_custom r) ->
        let made, body = lift r body in
        made @ [(lbl, Core.Module.Structure_item.Declaration (Core.Decl.Value {d with body}))]
      | Core.Module.Structure_item.Module ({Core.Module.expr = Core.Module.Expr.Structure {path; items = l}; _} as m) ->
        let expr = Core.Module.Expr.Structure {path; items = items path l} in
        [(lbl, Core.Module.Structure_item.Module {m with Core.Module.expr})]
      | se -> [(lbl, se)] )
    l

let structure struc = List.map (fun (mp, l) -> (mp, items mp l)) struc
