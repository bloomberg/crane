(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A parameter holding an action takes it suspended.  See
    [suspended_actions.mli]. *)

open Names

(* Whether [ty] is an action: a computation in a monad Crane runs where it is
   evaluated, not one kept as a tree. *)
let is_action ty =
  match Base.Type_util.type_monad ty with Some m -> not (Base.Table.is_monad_reified m) | None -> false

(* The positions of the domains of [ty] that are actions, counted among its
   value domains (erased ones, which no lambda or argument need stand for,
   skipped): the [i]th value domain is the [i]th lambda binder and the [i]th
   argument that is not erased. *)
let action_positions ty =
  List.concat (List.mapi (fun i d -> if is_action d then [i] else []) (Base.Type_util.core_value_domains ty))

let erased_type = Base.Type_util.erased_by_extraction

let erased_arg = function Core.Expr.Erased_value _ -> true | _ -> false

(* The positions [r] takes suspended: those of the actions its type takes,
   where [r] is a definition Crane writes the body of -- not a mapping, a
   monad's operation, a projection or a constructor.  Read off [r]'s type
   alone, so a unit using [r] and the unit declaring it agree. *)
let suspended r =
  match r with
  | GlobRef.ConstRef _ when not (Base.Table.is_any_custom r || Base.Table.is_projection r) -> (
    match Base.Table.find_extracted_type r with
    | ty -> action_positions ty
    | exception Not_found -> [] )
  | _ -> []

let unit_type () =
  match Base.Table.resolve_unit_type () with
  | Some u -> Some (Core.Type.Global_app {head = u; type_arguments = []; index_arguments = []})
  | None -> None

(* [ty] with each value domain at [ps] taking [unit] first. *)
let suspend_type unit_ty ps ty =
  let rec go i ty =
    match Base.Type_util.resolve_meta ty with
    | Core.Type.Arrow {parameter; result} when erased_type parameter -> Core.Type.Arrow {parameter; result = go i result}
    | Core.Type.Arrow {parameter; result} ->
      let parameter = if List.mem i ps then Core.Type.Arrow {parameter = unit_ty; result = parameter} else parameter in
      Core.Type.Arrow {parameter; result = go (i + 1) result}
    | _ -> ty
  in
  go 0 ty

let tt unit_ty tt_ref =
  Core.Expr.Construct {result_type = unit_ty; constructor = tt_ref; arguments = []; occurrence = Core.Occurrence.fresh ()}

(* [a] suspended: [fun _ : unit => a], or [x] for a read [x tt] of a
   suspended parameter. *)
let suspend unit_ty (a : Core.Expr.extracted) : Core.Expr.extracted =
  match a with
  | Core.Expr.Apply {callee = Core.Expr.Bound_variable _ as x; arguments = [Core.Expr.Construct {constructor; arguments = []; _}]}
    when Base.Table.is_tt_constructor constructor ->
    x
  | _ ->
    Core.Expr.Lambda
      {parameter = Core.Binder_name.Generated (Id.of_string "u"); parameter_type = unit_ty; body = Base.Core_util.ast_lift 1 a}

(* [e] with every read of the variable [Rel k] run: [x tt]. *)
let rec force tt k (e : Core.Expr.extracted) : Core.Expr.extracted =
  match e with
  | Core.Expr.Bound_variable {index; _} when index = k -> Core.Expr.Apply {callee = e; arguments = [tt ()]}
  | e -> Base.Core_util.ast_map_lift (force tt) k e

(* The use [u] of a global taking [ps] suspended, applied to [args]: each
   argument at [ps] suspended.  A use applied to fewer arguments than the
   last of [ps] is eta-expanded first, its type as written unchanged. *)
let adapt unit_ty ps (u : _ Core.Global_use.at) args =
  let n = 1 + List.fold_left max 0 ps in
  (* the arguments, each at [ps] among the unerased ones suspended *)
  let wrap args =
    let j = ref (-1) in
    List.map
      (fun a ->
        if erased_arg a then a
        else (
          incr j;
          if List.mem !j ps then suspend unit_ty a else a ) )
      args
  in
  let m = List.length (List.filter (fun a -> not (erased_arg a)) args) in
  if m >= n then Core.Expr.Apply {callee = Core.Expr.Global u; arguments = wrap args}
  else
    let k = n - m in
    let doms =
      Base.Type_util.core_value_domains (Base.Core_util.subst_written_evidence u (Base.Table.find_extracted_type u.callee))
    in
    (* outermost first *)
    let extra =
      List.init k (fun j ->
          (Core.Binder_name.Generated (Id.of_string (Printf.sprintf "_eta%d" j)), Option.default Core.Type.Unknown (List.nth_opt doms (m + j))) )
    in
    let vars = List.init k (fun j -> Core.Expr.fresh_rel (k - j)) in
    let call =
      Core.Expr.Apply {callee = Core.Expr.Global u; arguments = wrap (List.map (Base.Core_util.ast_lift k) args @ vars)}
    in
    Base.Core_util.named_lams (List.rev extra) call

let rec expr unit_ty (e : Core.Expr.extracted) : Core.Expr.extracted =
  match e with
  | Core.Expr.Apply {callee = Core.Expr.Global u; arguments} -> (
    let arguments = List.map (expr unit_ty) arguments in
    match suspended u.callee with
    | [] -> Core.Expr.Apply {callee = Core.Expr.Global u; arguments}
    | ps -> adapt unit_ty ps u arguments )
  | Core.Expr.Global u -> ( match suspended u.callee with [] -> e | ps -> adapt unit_ty ps u [] )
  | e -> Base.Core_util.ast_map (expr unit_ty) e

(* The body [b] of a definition of type [ty] taking [ps] suspended: its
   binders at [ps] take [unit -> M A], each read of one running it. *)
let body unit_ty tt ps ty b =
  let n = 1 + List.fold_left max 0 ps in
  let ids, _ = Base.Core_util.collect_lams b in
  let m = List.length (List.filter (fun (_, t) -> not (erased_type t)) ids) in
  let b =
    if m >= n then b
    else
      let doms = Base.Type_util.core_value_domains ty in
      let k = n - m in
      let ids, inner = Base.Core_util.collect_lams b in
      let extra =
        List.init k (fun j ->
            (Core.Binder_name.Generated (Id.of_string (Printf.sprintf "_eta%d" j)), Option.default Core.Type.Unknown (List.nth_opt doms (m + j))) )
      in
      let vars = List.init k (fun j -> Core.Expr.fresh_rel (k - j)) in
      Base.Core_util.named_lams (List.rev extra @ ids)
        (Base.Core_util.apply_eta_args (Base.Core_util.ast_lift k inner) vars)
  in
  let rec go i (b : Core.Expr.extracted) =
    match b with
    | Core.Expr.Lambda {parameter; parameter_type; body} when i < n && erased_type parameter_type ->
      Core.Expr.Lambda {parameter; parameter_type; body = go i body}
    | Core.Expr.Lambda {parameter; parameter_type; body} when i < n ->
      let body = go (i + 1) body in
      if List.mem i ps then
        Core.Expr.Lambda
          { parameter;
            parameter_type = Core.Type.Arrow {parameter = unit_ty; result = parameter_type};
            body = force tt 1 body }
      else Core.Expr.Lambda {parameter; parameter_type; body}
    | b -> b
  in
  go 0 b

(* The type and body of the definition [r]; its new type, if it has one,
   is noted in [retyped], registered once every use has been rewritten. *)
let definition unit_ty tt retyped r ty b =
  match suspended r with
  | [] -> (ty, expr unit_ty b)
  | ps ->
    let ty' = suspend_type unit_ty ps ty in
    retyped := (r, ty') :: !retyped;
    (ty', expr unit_ty (body unit_ty tt ps ty b))

let structure (s : Core.Program.extracted) : Core.Program.extracted =
  match (unit_type (), Base.Table.resolve_tt_ctor ()) with
  | Some unit_ty, Some tt_ref ->
    let tt () = tt unit_ty tt_ref in
    let retyped = ref [] in
    let decl = function
      | (Core.Decl.Inductive _ | Core.Decl.Type_alias _) as d -> d
      | Core.Decl.Value v ->
        let type_, body = definition unit_ty tt retyped v.entity v.type_ v.body in
        Core.Decl.Value {v with type_; body}
      | Core.Decl.Recursive_group defs ->
        Core.Decl.Recursive_group
          (Core.Nonempty.map
             (fun (d : _ Core.Recursion.Definition.at) ->
               let type_, body = definition unit_ty tt retyped d.entity d.type_ d.body in
               {d with type_; body} )
             defs )
    in
    let spec = function
      | Core.Signature.Declaration.Value v -> (
        match suspended v.entity with
        | [] -> Core.Signature.Declaration.Value v
        | ps -> Core.Signature.Declaration.Value {v with type_ = suspend_type unit_ty ps v.type_} )
      | d -> d
    in
    let s = Modutil.map_struct ~spec decl s in
    List.iter (fun (r, ty) -> Base.Table.add_type r ty) !retyped;
    s
  | _ -> s
