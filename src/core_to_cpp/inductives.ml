(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Inductive types: methods generated onto an inductive's struct, and the
    struct itself -- constructors, factories, conversions, accessors and the
    iterative destructor.

    Part of declaration generation: {!Lower_decl} includes this module after
    {!Functions}, and {!Emit.Entities} calls {!gen_ind_header_v2} and
    {!gen_record_methods} to turn an inductive or an eponymous record into a
    CppIR struct (or enum).  Methods are generated ahead of the files
    ({!generate_method_ahead}) and taken from {!methods_ahead} when the struct
    is built.  A method is CppIR from the statements translation generates
    for its body on. *)

open Base.Common
open Names
open Base.Core_util
open Base.Table
open Util
open Lowering_state
open Base.Type_util
open Lower_expr
open Core_plan.Plan_templates
open Decl_state
open Functions

module IntSet = Core_plan.Escape.IntSet

(** Replace [this] in an expression that a method returns with
    [shared_from_this()] of [inner_ty], recursing into lambdas and calls: a
    raw [this] cannot convert to the [shared_ptr] the return type expects. *)
let rec replace_return_this_expr inner_ty (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
  match e with
  | This -> Shared_from_this inner_ty
  | Lambda l -> Lambda {l with body = List.map (replace_return_this_stmt inner_ty) l.body}
  | Call (_, f, args) ->
    Call
      ( Cpp_ir.Build.signature ~nargs:(List.length args) (),
        replace_return_this_expr inner_ty f,
        List.map (replace_return_this_expr inner_ty) args )
  | e -> e

(** Statement-level counterpart of {!replace_return_this_expr}: recurses into
    if/switch/match branches to replace [return this] with [shared_from_this]. *)
and replace_return_this_stmt inner_ty (s : Cpp_ir.Lowered.Stmt.t) : Cpp_ir.Lowered.Stmt.t =
  let body = List.map (replace_return_this_stmt inner_ty) in
  match s with
  | Return (Some e) -> Return (Some (replace_return_this_expr inner_ty e))
  | If i -> If {i with then_ = body i.then_; else_ = body i.else_}
  | Custom_match c ->
    Custom_match
      { c with
        branches = List.map (fun (b : _ Cpp_ir.Stmt.Custom_match.branch) -> {b with body = body b.body}) c.branches }
  | Switch w ->
    Switch
      { w with
        branches = List.map (fun (ctor, stmts) -> (ctor, body stmts)) w.branches;
        default = Option.map body w.default }
  | Match (scrut, branches, default) ->
    Match
      ( scrut,
        List.map (fun (br : _ Cpp_ir.Stmt.Match.branch) -> {br with body = body br.body}) branches,
        Option.map body default )
  | Expression e -> Expression (replace_return_this_expr inner_ty e)
  | s -> s

(** Prevent dangling [this] in by-value lambda captures.

    When a methodified function contains a by-value lambda that references
    [this], the lambda may escape the method scope (returned through
    [option], [pair], record, etc.).  The raw [this] pointer dangles once
    the caller's [shared_ptr] is released.

    Fix: bind [shared_from_this()] to a local [_self] at the top of the
    method body, then replace [this] inside every by-value lambda body
    with the local [_self].  The lambda's [=] capture picks up [_self] as
    a [shared_ptr] copy that keeps the object alive.  The outer method
    body keeps raw [this] for direct method calls (safe because the
    method is invoked on a live object). *)
let replace_this_in_lambdas ?receiver (self_type : Cpp_ir.Lowered.Type.t) (stmts : Cpp_ir.Lowered.Stmt.t list) =
  let self_id = Id.of_string "_self" in
  let visit ~expr ~stmt : _ Cpp_ir.Children.visitor = {expr; stmt; type_ = ignore} in
  (* Whether [this] or [shared_from_this()] appears in an expression, the
     bodies of the lambdas in it included: a lambda nested in a stored one,
     an invoked local fixpoint's, reads the receiver through the stored
     one's capture. *)
  let rec expr_has_this (e : Cpp_ir.Lowered.Expr.t) =
    match e with
    | This | Shared_from_this _ -> true
    | e ->
      let found = ref false in
      Cpp_ir.Children.expr
        (visit
           ~expr:(fun e' -> if expr_has_this e' then found := true)
           ~stmt:(fun s -> if stmt_has_this s then found := true) )
        e;
      !found
  (* Whether [this] or [shared_from_this()] appears in a statement. *)
  and stmt_has_this s =
    let found = ref false in
    Cpp_ir.Children.stmt
      (visit
         ~expr:(fun e -> if expr_has_this e then found := true)
         ~stmt:(fun s' -> if stmt_has_this s' then found := true) )
      s;
    !found
  in
  let stmts_have_this stmts = List.exists stmt_has_this stmts in
  (* Check if any by-value lambda in the method body captures this. *)
  let rec lambda_captures_this_expr (e : Cpp_ir.Lowered.Expr.t) =
    match e with
    | Lambda {body; capture = Stored; _} -> stmts_have_this body
    | e ->
      let found = ref false in
      Cpp_ir.Children.expr
        (visit
           ~expr:(fun e' -> if lambda_captures_this_expr e' then found := true)
           ~stmt:(fun s -> if lambda_captures_this_stmt s then found := true) )
        e;
      !found
  and lambda_captures_this_stmt s =
    let found = ref false in
    Cpp_ir.Children.stmt
      (visit
         ~expr:(fun e -> if lambda_captures_this_expr e then found := true)
         ~stmt:(fun s' -> if lambda_captures_this_stmt s' then found := true) )
      s;
    !found
  in
  let needs_self = List.exists lambda_captures_this_stmt stmts in
  if not needs_self then stmts
  else
    (* Determine whether _self is a value type (non-enum).
       Coinductives and regular inductives are both value types. *)
    let is_value_self =
      match self_type with
      | Entity_application (self_ref, _, _) -> not (is_enum_inductive self_ref)
      | _ -> false
    in
    (* For value-type methods, the loopifier uses "_self" as the name for the
       receiver pointer (const T *_self = this / _f._self).  Using the same
       name for the value copy would cause a redefinition conflict in loopified
       methods.  Use "_self_val" for the value copy to avoid the clash. *)
    let self_id = if is_value_self then Id.of_string "_self_val" else self_id in
    (* Substitute [this] and [shared_from_this()] by the local [self_id]
       inside by-value lambda bodies.  For value-type _self_val, also collapse
       [*this] into the local, to avoid dereferencing a value. *)
    let rec subst_expr (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
      match e with
      | Dereference (This | Shared_from_this _) when is_value_self -> Local self_id
      | This | Shared_from_this _ -> Local self_id
      | e -> Cpp_ir.Map.expr (subst_map ()) e
    and subst_stmt s = Cpp_ir.Map.stmt (subst_map ()) s
    and subst_map () = (Cpp_ir.Map.make ~expr:subst_expr ~stmt:subst_stmt ~type_:Fun.id ()) in
    (* A closure taking the receiver by move takes the copy by move. *)
    let copy_moved (l : _ Cpp_ir.Expr.Lambda.t) =
      match receiver with
      | Some r when List.exists (Id.equal r) l.moved ->
        {l with moved = List.sort Id.compare (self_id :: List.filter (fun x -> not (Id.equal x r)) l.moved)}
      | _ -> l
    in
    let rec walk_expr (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
      match e with
      | Lambda ({capture = Stored; _} as l) -> Lambda (copy_moved {l with body = List.map subst_stmt l.body})
      | e -> Cpp_ir.Map.expr (walk_map ()) e
    and walk_stmt s = Cpp_ir.Map.stmt (walk_map ()) s
    and walk_map () = (Cpp_ir.Map.make ~expr:walk_expr ~stmt:walk_stmt ~type_:Fun.id ()) in
    let self_expr, (self_ty : _ Cpp_ir.Stmt.Binding.t) =
      if is_value_self then (Cpp_ir.Expr.Dereference This, Declare (self_type, None))
      else (Shared_from_this self_type, Declare (Shared_pointer self_type, None))
    in
    (Bind_variable (self_id, self_ty, self_expr) : Cpp_ir.Lowered.Stmt.t) :: List.map walk_stmt stmts

(** Whether an expression of a method body is [shared_from_this()]: itself,
    or inside a lambda's body or a call. *)
let rec expr_has_shared_from_this : Cpp_ir.Lowered.Expr.t -> bool = function
  | Shared_from_this _ -> true
  | Lambda {body; _} -> List.exists stmt_has_shared_from_this body
  | Call (_, f, args) -> expr_has_shared_from_this f || List.exists expr_has_shared_from_this args
  | _ -> false

(** Statement-level counterpart of {!expr_has_shared_from_this}: checks whether
    any statement in a method body contains [shared_from_this()]. *)
and stmt_has_shared_from_this : Cpp_ir.Lowered.Stmt.t -> bool = function
  | Return (Some e) -> expr_has_shared_from_this e
  | Expression e -> expr_has_shared_from_this e
  | If {then_; else_; _} ->
    List.exists stmt_has_shared_from_this then_ || List.exists stmt_has_shared_from_this else_
  | Custom_match {branches; _} ->
    List.exists (fun (b : _ Cpp_ir.Stmt.Custom_match.branch) -> List.exists stmt_has_shared_from_this b.body) branches
  | Switch {branches; default; _} ->
    List.exists (fun (_, stmts) -> List.exists stmt_has_shared_from_this stmts) branches
    || (match default with Some stmts -> List.exists stmt_has_shared_from_this stmts | None -> false)
  | Match (_, branches, default) ->
    List.exists (fun (b : _ Cpp_ir.Stmt.Match.branch) -> List.exists stmt_has_shared_from_this b.body) branches
    || (match default with Some stmts -> List.exists stmt_has_shared_from_this stmts | None -> false)
  | Bind_variable (_, _, e) -> expr_has_shared_from_this e
  | _ -> false

(** What a method is generated under, settled before its body: the
    function's type and body with its variables renumbered so the
    inductive's come first, the variables of its own and their names, its
    return type, its parameters and the environment naming them, and the head
    before {!method_head} decides which of its own variables it keeps. *)
type method_scope = {
  ty : Core.Type.t;  (** The function's type, renumbered. *)
  ret_ty : Core.Type.t;  (** Its Core return type, renumbered. *)
  body : Core.Expr.t;  (** Its body, renumbered. *)
  all_tvars : int list;
      (** The variables of the type before renumbering, sorted. *)
  remap : int -> int;
      (** The renumbering, from a variable of the function's scheme to its
          position after the inductive's. *)
  extra_tvars_orig : int list;
      (** The function's own variables, the ones the inductive does not bind,
          numbered as in its scheme. *)
  extra_tvar_names : Id.t list;
      (** The C++ names of {!method_scope.extra_tvars_orig}, in the same order. *)
  subst_extra_tvars : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t;
      (** Spells the function's own variables in a C++ type by their names. *)
  method_ns : Core.Ref.User.Set.t;
      (** The inductive alone: what its body reads the inductive's own
          values under. *)
  ret_cpp : Cpp_ir.Lowered.Type.t;
      (** The C++ return type, before {!method_head} erases the variables it
          alone mentions. *)
  ids_with_types : (Core.Binder_name.t * Core.Type.t) list;
      (** The declared parameters, innermost first. *)
  inner_body : Core.Expr.t;  (** The body under those parameters. *)
  env : env;  (** The environment naming the parameters, renamed apart. *)
  method_owned_flags : bool list;
      (** Whether each parameter is owned, innermost first. *)
  this_arg_id : Id.t option;
      (** The parameter that becomes the receiver [this]. *)
  params : (Id.t * Cpp_ir.Lowered.Type.t) list;
      (** The C++ parameters: the runtime ones other than the receiver, each
          wrapped by ownership, a callable as an [F &&]. *)
  modes : Cpp_ir.Param_mode.t list;
      (** How each of {!method_scope.params} is passed. *)
  fun_params : (Id.t * Core_plan.Callable_abi.kind * Id.t) list;
      (** The callable parameters generalised to a template parameter: the
          parameter, its [Callable_declared] constraint and the template
          parameter's name. *)
  template_params : Cpp_ir.Lowered.phase Cpp_ir.Template.parameters;
      (** The template parameters before {!method_head} drops any: the
          instances, then the function's own variables, then the
          callables. *)
  minted : (Id.t * Core_plan.Callable_abi.minted) list;
      (** What each of {!method_scope.template_params} was made for: a dictionary, a
          variable of the function's scheme, or a callable parameter. *)
  deduced_callables : Core_plan.Param_pos.orig Core_plan.Param_pos.pos list;
      (** The declared positions of the callables deduced as an [F &&]. *)
}

(** [method_scope name vars (func_ref, body, ty, this_pos)] settles the scope
    of the method made of the function [func_ref], of body [body] and type
    [ty], in the inductive [name] whose template variables are [vars];
    [this_pos] is the 0-based index of the parameter that becomes [this]. *)
let method_scope cx name vars (func_ref, body, ty, this_pos) =
  (* Promotion moves a function into a struct; it does not change what the
     function returns.  The mode is read off the codomain here exactly as it is
     for a function left at top level -- otherwise an [itree] body reached as a
     method would be desugared sequentially while the signature it is being
     given says [shared_ptr<ITree<_>>]. *)
  with_itree_mode_for cx ty @@ fun () ->
  let decl_ty = ty in
  let num_ind_vars = List.length vars in
  let _, ret_ty = get_args_and_ret [] ty in
  (* The function's variables renumbered so the inductive's come first and
     its own after them ({!Core_plan.Method_registry.renumbering}), the positions
     cpp_ir_of_core_type maps. *)
  let renumbering = Core_plan.Method_registry.renumbering ~num_ind_vars ~this_pos ty in
  let extra_tvars_orig = renumbering.extra in
  let remap_core_tvar = renumbering.rename in
  let all_tvars = List.sort compare (Core_plan.Query.collect_tvars [] ty) in
  let ty = Core_plan.Method_registry.renumber_type renumbering ty in
  let ret_ty = Core_plan.Method_registry.renumber_type renumbering ret_ty in
  let body = Core_plan.Method_registry.renumber_body renumbering body in
  let extra_remap = List.mapi (fun i orig -> (orig, num_ind_vars + 1 + i)) extra_tvars_orig in
  (* After remapping, extra tvars are at positions num_ind_vars+1,
     num_ind_vars+2, ... *)
  let extra_tvars = List.map snd extra_remap in
  let extra_tvar_names = List.mapi (fun i _ -> tvar_id (i + 1)) extra_tvars in
  let extra_tvar_map = List.combine extra_tvars extra_tvar_names in
  let subst_extra_tvars = Tvars.make_subst_extra_tvars num_ind_vars extra_tvar_map in

  (* What a method's body reads its own inductive's values under.  Its
     signature is typed as a function's is, with no [ns]: only a constructor's
     field holds a value of its own type behind a pointer, and [d (d A)] is
     [d<d<A>>] to the method as to its callers. *)
  let method_ns = Core.Ref.User.Set.singleton name in
  let ret_cpp = Types.cpp_ir_of_core_type cx (empty_env ()) vars ret_ty in
  let ret_cpp = subst_extra_tvars ret_cpp in
  (* A method returns [void] where the function it was made of does. *)
  let ret_cpp = Monadic.apply_unit_void (Monadic.core_type_is_void_call ty) ret_cpp in

  (* Collect lambda parameters and build environment for de Bruijn lookup.
     push_vars' may rename duplicate parameters (e.g., two params named 't'
     become 't', 't0').

     The renamed ids (all_ids) are used consistently for both the
     environment, so gen_expr/gen_stmts produce correct variable references,
     and the C++ method signature, so parameter names match what the body
     references.  Signing with the original names would declare
     [void method(tree t)] around a body reading [t0].

     Only as many as the type declares, as for a function: a lambda beyond
     them -- under a result that is an alias of a function type -- is the
     closure the method returns, which is how its callers, reading the
     type, call it. *)
  (* A body with fewer lambdas than the type has domains -- [tree_to_adder :
     tree -> nat -> nat] matching and returning closures -- is eta-expanded,
     as a function's is. *)
  let ids_with_types, inner_body = declared_parameters ty body in
  let ids_converted, typeclass_temps =
    promote_typeclass_params cx
      (List.map (fun (x, ty) -> (cpp_id_of_id (id_of_binder_name x), ty)) ids_with_types)
  in
  let all_ids, env = push_vars' ids_converted (empty_env ()) in
  reset_env_types cx;
  Binders.push_parameters cx env all_ids;
  (* Infer owned/borrowed for method parameters. Note: method 'this' is always
     borrowed (const method). *)
  let n_method_params = List.length ids_with_types in
  let method_owned_flags = Core_plan.Ownership.read_off ~settled:(settled_ownership cx) ids_with_types inner_body in
  (* What the body does with each parameter ({!Core_plan.Access}), by de
     Bruijn index; a method keeps canonical forms, as a function named as a
     value does. *)
  let method_access = Ownership.infer_access cx ~owner:func_ref inner_body ids_with_types in

  (* Extract 'this' argument at this_pos - use renamed ids for consistency with
     body *)
  let ids_normal_order = List.rev all_ids in
  let this_arg_id_opt, param_ids_with_pos =
    Base.Common.extract_at_pos
      this_pos
      (List.mapi (fun i (id, ty) -> (id, ty, i)) ids_normal_order)
  in
  let this_arg_id = Option.map (fun (id, _, _) -> id) this_arg_id_opt in
  let param_ids_with_pos =
    List.filter
      (fun (_, ty, i) ->
        (* An instance is either promoted to a template parameter or skipped
           outright; either way it is not among the arguments a call passes,
           and {!Base.Type_util.core_type_is_instance} is where both cases are
           recognised -- a skipped class is a [ConstRef] mapped to the empty
           string, which [is_typeclass_type] alone does not see. *)
        Base.Type_util.is_runtime_binder_type ty
        && (not (Base.Type_util.declaration_drops_parameter decl_ty i ty))
        && not (Base.Type_util.core_type_is_instance ty) )
      param_ids_with_pos
  in

  (* Build owned flag lookup for non-this params. ids_normal_order is
     outermost-first. de Bruijn index of element i in normal order =
     n_method_params - i. method_owned_flags[db - 1] gives the owned flag. *)
  let get_param_owned_flag normal_order_idx =
    let db = n_method_params - normal_order_idx in
    match List.nth_opt method_owned_flags (db - 1) with
    | Some b -> b
    | None -> false
  in

  (* A callable parameter is generalised to [F &&] as a free function's is:
     not where a self-call passes something else for it, nor where a closure
     holds on to it. *)
  let ungeneralised =
    Callable_params.ungeneralised_callable_params cx ~self_ref:func_ref
      ~suspended:(Base.Table.is_coinductive_type ret_ty) n_method_params inner_body
  in
  let params_with_idx =
    List.mapi
      (fun i (id, ty, orig_idx) ->
        let cpp_ty = Types.cpp_ir_of_core_type cx env vars ty in
        let cpp_ty = subst_extra_tvars cpp_ty in
        let owned = get_param_owned_flag orig_idx in
        (id, cpp_ty, i, owned, not (Core_plan.Escape.IntSet.mem orig_idx ungeneralised)) )
      param_ids_with_pos
  in

  (* Extract function-typed parameters for template params *)
  let fun_params =
    List.filter_map
      (fun (id, (cpp_ty : Cpp_ir.Lowered.Type.t), i, _, generalised) ->
        match cpp_ty with
        | Function (dom, cod) when generalised ->
          Some (id, (Callable_declared (dom, cod) : Core_plan.Callable_abi.kind), fun_tparam_id i)
        | _ -> None )
      params_with_idx
  in

  (* Build template params *)
  let extra_type_params =
    List.map (fun name -> ((Typename : Core_plan.Callable_abi.kind), name)) extra_tvar_names
  in
  let fun_template_params =
    List.map (fun (_, tt, fname) -> (tt, fname)) fun_params
  in
  (* The instances come first, as they do for a free function: a call site
     spells the same list in the same order.  An instance's constraint
     ([requires Sz<_tcI0, T1>]) is over the function's variables, renumbered,
     and names them as the signature and the body do: the inductive's by the
     struct's parameters, the function's own by theirs. *)
  let template_params =
    let named =
      Cpp_ir.Map.make ~expr:Fun.id ~stmt:Fun.id
        ~type_:(fun t -> tvar_subst_type (vars @ extra_tvar_names) (subst_extra_tvars t))
        ()
    in
    Cpp_ir.Map.template_parameters named (List.map (fun (tt, id, _, _) -> (tt, id)) typeclass_temps)
    @ extra_type_params
    @ fun_template_params
  in

  (* The declared positions of the callables deduced as an [F &&], among the
     function's binders in source order. *)
  let deduced_callables =
    let binder_tys = List.rev_map snd ids_with_types in
    List.filter_map
      (fun ((_, (cpp_ty : Cpp_ir.Lowered.Type.t), _, _, generalised), (_, _, orig_idx)) ->
        match cpp_ty with
        | Function _ when generalised -> Core_plan.Param_pos.of_source_index binder_tys orig_idx
        | _ -> None )
      (List.combine params_with_idx param_ids_with_pos)
  in

  (* Build final params with proper wrapping. Use escape analysis to determine
     owned vs borrowed: owned params are passed by value (for move semantics),
     borrowed params are passed by const ref. This matches gen_dfun's logic to
     ensure forward declarations and definitions agree. *)
  let params =
    List.map2
      (fun (id, (cpp_ty : Cpp_ir.Lowered.Type.t), i, owned, generalised) (_, core, _) ->
        let wrapped, mode =
          match cpp_ty with
          | Function _ when generalised ->
            ( (Reference (Forwarding, Variable (Named (fun_tparam_id i))) : Cpp_ir.Lowered.Type.t),
              Cpp_ir.Param_mode.forwarded )
          | _ ->
            let access = List.nth_opt method_access (n_method_params - 1 - i) in
            Ownership.wrap_param_by_ownership cx ~is_owned:owned ?access ~reference_allowed:false ~core cpp_ty
        in
        ((id, wrapped), mode) )
      params_with_idx param_ids_with_pos
  in
  let params, modes = List.split params in

  {
    ty = ty;
    ret_ty = ret_ty;
    body = body;
    all_tvars = all_tvars;
    remap = remap_core_tvar;
    extra_tvars_orig = extra_tvars_orig;
    extra_tvar_names = extra_tvar_names;
    subst_extra_tvars = subst_extra_tvars;
    method_ns = method_ns;
    ret_cpp = ret_cpp;
    ids_with_types = ids_with_types;
    inner_body = inner_body;
    env = env;
    method_owned_flags = method_owned_flags;
    this_arg_id = this_arg_id;
    params = params;
    modes = modes;
    fun_params = fun_params;
    template_params = template_params;
    minted =
      List.mapi (fun k (_, id, _, _) -> (id, Core_plan.Callable_abi.Instance_param k)) typeclass_temps
      @ List.map2 (fun name orig -> (name, Core_plan.Callable_abi.Scheme_param orig)) extra_tvar_names extra_tvars_orig
      @ List.filter_map
          (fun (_, (cpp_ty : Cpp_ir.Lowered.Type.t), i, _, generalised) ->
            match cpp_ty with
            | Function _ when generalised -> Some (fun_tparam_id i, Core_plan.Callable_abi.Callable_param i)
            | _ -> None )
          params_with_idx;
    deduced_callables = deduced_callables;
  }

(** Whether a type mentions the template parameter [name] anywhere. *)
let cpp_type_has_tvar name =
  Cpp_ir.Children.exists_type (fun (t : Cpp_ir.Lowered.Type.t) ->
      match t with
      | Variable (Index (_, Some n) | Named n) -> Id.equal n name
      | _ -> false )

(** The head of the method [s] is the scope of, with which of its own
    variables it keeps decided: its template parameters, its return type, the
    variables of its own the return type alone mentions, which it erases
    there, and those it drops, each with the variable of the function's
    scheme it stood for.  Decided from the signature and the body's
    annotations, so before the body is generated. *)
type method_head = {
  tparams : Cpp_ir.Lowered.phase Cpp_ir.Template.parameters;
      (** The template parameters the method keeps: instances, its own
          variables that something still names, callables. *)
  ret : Cpp_ir.Lowered.Type.t;
      (** The C++ return type, with {!method_head.return_only} erased to [std::any]. *)
  return_only : Id.Set.t;
      (** Its own variables that only the return type mentions. *)
  dropped : (int * Id.t) list;
      (** Its own variables it does not quantify, each with the variable of
          the function's scheme it stood for. *)
}

(** [method_head vars s] decides the {!method_head} of the method whose scope
    is [s], in an inductive whose template variables are [vars]. *)
let method_head cx vars s =
  let {
    extra_tvars_orig = extra_tvars_orig;
    extra_tvar_names = extra_tvar_names;
    subst_extra_tvars = subst_extra_tvars;
    method_ns = method_ns;
    ret_cpp = ret_cpp;
    inner_body = inner_body;
    params = params;
    fun_params = fun_params;
    template_params = template_params;
    _
  } = s in
  (* Filter out phantom extra template params: if an extra tvar name doesn't
     appear in any param type or the return type, it's phantom (e.g., a killed
     inductive type arg) and shouldn't be a template param. *)
  let extra_tvar_name_set =
    List.fold_left (fun s n -> Id.Set.add n s) Id.Set.empty extra_tvar_names
  in
  (* The body counts too.  A tvar the signature never mentions is usually one
     erasure killed outright, but a local binding can still be declared at it
     -- the result of a trigger is an index of the event type, so it has no
     spelling but the variable's own -- and dropping the parameter leaves the
     body naming something that is no longer declared.  Read off the body's
     own annotations as C++ spells them, and the callables the head deduces,
     so the head is decided without generating the body. *)
  let body_names =
    let annotations = ref [] in
    ignore
      (Base.Core_util.ast_map_types
         (fun t ->
           annotations := t :: !annotations;
           t )
         inner_body );
    (* A hole names no variable; it is declined rather than converted.  Nor
       does the variable a type abstraction's body type reads as bound: it is
       its generic lambda's own template parameter, not one of the head's. *)
    let declined =
      Base.Core_util.map_core_type (function Core.Type.Hole _ | Core.Type.Bound _ -> Core.Type.Unknown | t -> t)
    in
    let annotations =
      with_type_vars cx (vars @ extra_tvar_names) (fun () ->
          List.rev_map
            (fun t ->
              subst_extra_tvars
                (Types.cpp_ir_of_core_type cx (empty_env ()) vars (declined t)) )
            !annotations )
    in
    let constraints =
      List.concat_map
        (fun (_, (tt : Core_plan.Callable_abi.kind), _) -> match tt with Callable_declared (d, c) -> c :: d | _ -> [])
        fun_params
    in
    fun name -> List.exists (cpp_type_has_tvar name) (constraints @ annotations)
  in
  (* An extra tvar the return type is alone in mentioning is a dead letter.
     Nothing deduces it -- the receiver carries only the inductive's own
     parameters, and no value parameter names it -- and the body cannot honour
     it either, since the body never names it: whatever the body builds, it
     builds at one fixed type.  Quantifying it declares a method no call can
     name; the honest spelling is the erased one, which is also what the index
     of an event family reaches C++ as everywhere else. *)
  let return_only_tvars =
    List.filter_map
      (fun (_tt, tname) ->
        if
          Id.Set.mem tname extra_tvar_name_set
          && cpp_type_has_tvar tname ret_cpp
          && (not (List.exists (fun (_, pty) -> cpp_type_has_tvar tname pty) params))
          && not (body_names tname)
        then Some tname
        else None )
      template_params
  in
  let return_only_set =
    List.fold_left (fun s n -> Id.Set.add n s) Id.Set.empty return_only_tvars
  in
  let ret_cpp =
    if Id.Set.is_empty return_only_set then ret_cpp
    else
      Cpp_ir.Types.map
        (fun (t : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t ->
          match t with
          | Variable (Index (_, Some n) | Named n) when Id.Set.mem n return_only_set -> Any
          | t -> t )
        ret_cpp
  in
  let template_params =
    List.filter (fun (_tt, tname) ->
      if not (Id.Set.mem tname extra_tvar_name_set) then true
      else if Id.Set.mem tname return_only_set then false
      else
        cpp_type_has_tvar tname ret_cpp
        || List.exists (fun (_, pty) -> cpp_type_has_tvar tname pty) params
        || body_names tname)
    template_params
  in
  let surviving_names =
    List.fold_left (fun s (_, n) -> Id.Set.add n s) Id.Set.empty template_params
  in
  {
    tparams = template_params;
    ret = ret_cpp;
    return_only = return_only_set;
    dropped =
      List.filter
        (fun (_, n) -> Id.Set.mem n extra_tvar_name_set && not (Id.Set.mem n surviving_names))
        (List.combine extra_tvars_orig extra_tvar_names);
  }

(** The callable plan of the method [func_ref] whose scope is [s] and head
    [h]: a parameter for one of its own variables declares the function's
    variable it was renumbered from ({!method_scope}). *)
let method_plan func_ref s h =
  let scheme = Base.Core_util.reference_scheme func_ref in
  Core_plan.Callable_abi.of_head ~minted:s.minted
    ~omitted:(Tvars.type_arg_omission func_ref)
    ~deduced_callables:s.deduced_callables ~modes:s.modes
    ~receiver:
      { dropped =
          List.filter_map (fun (i, _) -> Option.bind scheme (fun sc -> Core.Scheme.Var.of_tvar sc i)) h.dropped;
        dropped_names = List.map snd h.dropped;
        params = List.map snd s.params;
        ret = h.ret;
        return_only = Id.Set.elements h.return_only }
    ~callee:func_ref ~scheme h.tparams

(** [plan_method name vars candidate] is the callable plan of the method
    made of [candidate] in the inductive [name] whose variables are [vars],
    as generating it would plan it, without generating its body. *)
let plan_method cx name vars ((func_ref, _, ty, _) as candidate) =
  let s = method_scope cx name vars candidate in
  with_itree_mode_for cx ty @@ fun () -> method_plan func_ref s (method_head cx vars s)

(** The head of the method [func_ref] whose scope is [s]: its plan's, which
    was made before anything was generated, as its template parameters, its
    return type, the variables the return type alone mentions, and the names
    of the variables it drops.  Under [CRANE_CHECK_IR] the head is decided
    again ({!method_head}) and checked against the plan. *)
let planned_method_head cx func_ref vars s =
  let abi = Core_plan.Callable_abi.planned (Lowering_state.callables cx) func_ref in
  if Base.Probe.checking () then
    Core_plan.Callable_abi.check (Lowering_state.callables cx) (method_plan func_ref s (method_head cx vars s));
  match Core_plan.Callable_abi.receiver abi with
  | Some r ->
    (Core_plan.Callable_abi.declared_head abi, r.ret, Id.Set.of_list r.return_only, r.dropped_names)
  | None ->
    CErrors.anomaly
      Pp.(str "the method " ++ GlobRef.print func_ref ++ str " was planned as a function.")

(** Generate a single method for an inductive type from a method candidate:
    its body, generated under {!method_scope} and its planned head. *)
let generate_method cx name vars ((func_ref, _, ty, this_pos) as candidate) =
  let s = method_scope cx name vars candidate in
  (* Promotion moves a function into a struct; it does not change what the
     function returns: see {!method_scope}. *)
  with_itree_mode_for cx ty @@ fun () ->
  let tparams, ret, return_only, dropped_names = planned_method_head cx func_ref vars s in
  let func_name = Base.Common.id_of_global Term func_ref in
  let {
    ty = ty;
    ret_ty = ret_ty;
    body = body;
    all_tvars = all_tvars;
    remap = remap_core_tvar;
    extra_tvar_names = extra_tvar_names;
    method_ns = method_ns;
    ret_cpp = ret_cpp;
    ids_with_types = ids_with_types;
    inner_body = inner_body;
    env = env;
    method_owned_flags = method_owned_flags;
    this_arg_id = this_arg_id;
    params = params;
    modes = modes;
    _
  } = s in
  let modes = List.map2 (fun (x, _) m -> (x, m)) params modes in
  (* Suspended at its constructors, and whole only where it calls itself
     outside all of them: see [cofix_wrap] in [gen_dfun]. *)
  let is_cofix_method =
    Suspension.suspends_whole func_ref ret_ty (snd (collect_lams body))
  in
  let method_k : Destination.t =
    if is_cofix_method then
      Custom
        { build =
            suspend_whole
              ~cpp_of:(Types.cpp_ir_of_core_type cx (empty_env ()) ~ns:(Core.Ref.User.Set.singleton name) vars)
              ~cod:ret_cpp ret_ty;
          into = Exactly ret_cpp;
          returns = true }
    else Return (Exactly ret_cpp)
  in
  (* Generate the method body, owning its owned parameters.  The de Bruijn
     environment has parameters in reverse order: ids_normal_order has
     outermost-first, push_vars' reverses them. *)
  begin_body cx ~owner:func_ref ~all_locals:true
    ~suspended_tail:
      ( if is_cofix_method then
          Core_plan.Closures.suspended_tail ~effects:cx.ctx.input.unit.effects inner_body
        else [] )
    ();
  let method_n_params = List.length ids_with_types in
  (* method_owned_flags[i] corresponds to de Bruijn index i+1.
     db index i+1 maps to ids_with_types[i] (innermost first, the order
     push_vars' puts at the front of the environment).
     Only track ownership for non-trivial types (inductives). *)
  let owned_params =
    Ownership.owned_parameters (List.length method_owned_flags)
      ~owned:(fun i ->
        (* The receiver at [this_pos] is the const [this], borrowed: a move of
           it copies, and a reuse arm would try to consume it via v_mut() on a
           const method.  Its closures own the copy they capture
           ([closures_copy]).  [this_pos] counts the parameters outermost
           first, [i] innermost first. *)
        (not (this_arg_id <> None && i = method_n_params - 1 - this_pos))
        &&
        match List.assoc_opt (Base.Common.get_db_name (i + 1) env) modes with
        | Some mode -> Cpp_ir.Param_mode.holds_own_value mode
        | None -> List.nth method_owned_flags i )
      ~declared:(fun i -> List.assoc_opt (Base.Common.get_db_name (i + 1) env) params)
      ~ty:(fun i -> snd (List.nth ids_with_types i))
  in
  (* The receiver becomes [this]; a closure reading it captures a copy of
     the object ({!replace_this_in_lambdas}), which the closures own. *)
  let closures_copy = if this_arg_id <> None then [method_n_params - this_pos] else [] in
  (* Where it is lowered as a machine with a stack of frames, the frames it
     saves are planned with the body: certainly, or perhaps. *)
  let resumes, certain =
    match
      Control_to_cpp.Lower.method_resumes ~unit:(Lowering_state.unit_context cx) func_ref ~inductive:name
        ~receiver:this_pos ~depth:(List.length (fst env))
    with
    | Some (resumes, certain) -> (Some resumes, Some certain)
    | None -> (None, None)
  in
  (* The scope covers both the inductive's type vars and the extra ones, so
     that gen_expr/eta_fun convert Tvars to the named C++ types the method
     body expects (e.g. recursive calls carry type args).  The return type is
     exposed to the body as [gen_dfun] exposes a function's, so a result
     recovered from a box is recovered at it. *)
  let stmts =
    let ret = Some ret_cpp in
    with_type_vars cx (vars @ extra_tvar_names) (fun () ->
        (* Include all local value-type inductives with recursive fields in the
           method ns.  This ensures that when the method body constructs or
           manipulates containers of recursive types (e.g. List<tree>), the
           type arguments get shared_ptr wrapping to match struct field
           types. *)
        with_method_ns_for_locals cx ~base:method_ns (fun () ->
            with_region cx ~ret ~owned:owned_params ~copied:closures_copy ?resumes ?certain inner_body (fun () ->
                gen_stmts cx (Slot.at ~ret ()) env method_k inner_body ) ) )
  in
  (* Add type args to recursive self-calls. Inside fixpoint bodies, the
     extraction produces a self reference whose variables stand for themselves
     and are written nowhere ({!Base.Core_util.self_reference}). When the function is a
     method, the recursive call needs
     explicit template args for non-deducible params. Replace [Entity (func_ref,
     [], _)] with [Entity (func_ref, all_type_args, _)].

     The type args must be in the ORIGINAL tys order (matching the
     inductive's variable positions {!Unit_plan.Cpp_names.method_type_args} filters out
     at the call site, {!Unit_plan.Cpp_state.lookup_method_ind_tvar_positions}).
     Position i in tys
     corresponds to Core.Type.Variable (i+1) in the original Core type. After remapping, Core.Type.Variable
     (i+1) → remap_core_tvar(i+1). We construct the C++ type arg from
     extended_vars at that remapped position. *)
  let extended_vars = vars @ extra_tvar_names in
  let all_method_type_args =
    List.filter_map
      (fun orig_tvar_idx ->
        let remapped = remap_core_tvar orig_tvar_idx in
        if remapped - 1 >= List.length extended_vars then
          None
        else
          let name = List.nth extended_vars (remapped - 1) in
          Some (Cpp_ir.Build.named_variable name) )
      all_tvars
  in
  let stmts =
    if all_method_type_args <> [] then
      let self_call_with_tys = Base.Type_util.global_entity func_ref all_method_type_args in
      List.map (glob_subst_stmt func_ref self_call_with_tys) stmts
    else
      stmts
  in
  let stmts =
    match this_arg_id with
    | Some id ->
      (* For value-type methods, substitute with [Dereference This] so that
         return positions produce a value copy rather than a raw pointer.
         For shared_ptr/coinductive methods, keep bare [This]. *)
      let this_expr : Cpp_ir.Lowered.Expr.t =
        if not (Base.Table.is_coinductive name) && not (is_enum_inductive name) then
          Dereference This
        else This
      in
      List.map (var_subst_stmt id this_expr) stmts
    | None -> stmts
  in
  (* Replace [This] with [Shared_from_this] in return expressions.  When a
     method body returns or stores [this] in a position that expects [shared_ptr]
     (e.g. [return this;], [return std::make_pair(this, this);]), the raw pointer
     cannot convert to [shared_ptr].  Using [shared_from_this()] produces a valid
     [shared_ptr] from the raw pointer.  Only applied when the return type
     contains [shared_ptr] (e.g. [shared_ptr<T>], [pair<shared_ptr, shared_ptr>])
     to avoid replacing [this] in method calls that just forward the receiver. *)
  (* Compute self_type unconditionally: both the return-this and the
     lambda-this passes need it. *)
  let self_type : Cpp_ir.Lowered.Type.t =
    Entity_application (name, List.map Cpp_ir.Build.named_variable vars, [])
  in
  let stmts =
    if Cpp_ir.Types.exists (function Shared_pointer _ -> true | _ -> false) ret_cpp then
      List.map (replace_return_this_stmt self_type) stmts
    else stmts
  in
  (* Replace [This] inside by-value lambda bodies with a copy of the
     receiver bound at the top of the method ({!replace_this_in_lambdas}).
     When a method returns a closure that captures [this], the raw pointer
     would dangle once the receiver is gone; the closure holding its own copy
     keeps the value alive. *)
  let stmts = return_captures_by_value stmts in
  let stmts = replace_this_in_lambdas ?receiver:this_arg_id self_type stmts in
  (* Apply tvar_subst_stmt with the extended vars list (defined above).
     extended_vars covers positions 1..num_ind_vars (inductive vars) and
     num_ind_vars+1, num_ind_vars+2, etc. (extra vars) so tvar_subst_stmt can
     name them all correctly. *)
  (* A [tt] the method returns is dead where its result is not [unit] -- with
     the codomain read as a top-level function's is, a monad's unit included. *)
  let stmts =
    finish_fn_body cx
      (if Monadic.core_type_is_void_call ty then Void else ret_cpp)
      (List.map (tvar_subst_stmt extended_vars) stmts)
  in


  let no_pure = is_monadic_core_type ret_ty in
  (* What the body generated does name.  A callee printed verbatim from its
     custom text names its type arguments, and the signature recorded on a
     call to it, only where the text spells them: not at all, here.  A method
     callee, this one's own self-call included, is written on its receiver
     with only the type arguments {!Unit_plan.Cpp_names.method_type_args} keeps: the
     ones the receiver carries and the ones its head dropped are not. *)
  let stmt_has_tvar name stmts =
    let found = ref false in
    let rec visitor : Cpp_ir.Lowered.phase Cpp_ir.Children.visitor Lazy.t =
      lazy
        { expr = on_expr;
          stmt = (fun s -> Cpp_ir.Children.stmt (Lazy.force visitor) s);
          type_ = (fun t -> if cpp_type_has_tvar name t then found := true) }
    and on_expr (e : Cpp_ir.Lowered.Expr.t) =
      match e with
      | Entity (_, _, Some {inline = Some _; _}) -> ()
      | Call (_, Entity (_, _, Some {inline = Some _; _}), args) -> List.iter on_expr args
      | Entity (r, tys, ci) when Unit_plan.Cpp_names.lookup_method_this_pos r <> None ->
        let tys = Unit_plan.Cpp_names.method_type_args (Lowering_state.callables cx) r tys in
        Cpp_ir.Children.expr (Lazy.force visitor) (Entity (r, tys, ci))
      | e -> Cpp_ir.Children.expr (Lazy.force visitor) e
    in
    List.iter (fun s -> Cpp_ir.Children.stmt (Lazy.force visitor) s) stmts;
    !found
  in
  (* A variable the head drops must be one the body does not name either:
     the body would name a parameter no longer declared. *)
  if Base.Probe.checking () then
    List.iter
      (fun name ->
        if stmt_has_tvar name stmts then
          Base.Probe.violation "method head"
            Pp.(
              str "the body of " ++ GlobRef.print func_ref ++ str " names " ++ Id.print name
              ++ str ", which none of its annotations does" ) )
      dropped_names;
  (* The body still builds its value at the one type it knows; the signature
     now promises the erased one.  [crane_container_cast] is the conversion
     between the two, and it is the identity when they agree.

     A return type that erased away entirely needs nothing said: anything
     converts to [std::any] by boxing. *)
  let stmts =
    if Id.Set.is_empty return_only || ret = Any then stmts
    else
      let rec cast_stmt (s : Cpp_ir.Lowered.Stmt.t) : Cpp_ir.Lowered.Stmt.t =
        match s with
        | Return (Some e) -> Return (Some (Container_cast (ret, e, false)))
        | _ -> Cpp_ir.Map.stmt (Cpp_ir.Map.make ~expr:Fun.id ~stmt:cast_stmt ~type_:Fun.id ()) s
      in
      List.map cast_stmt stmts
  in
  let phantom_name_set = Id.Set.of_list dropped_names in
  let rec strip_phantom_any_cast_expr (e : Cpp_ir.Lowered.Expr.t) =
    let e : Cpp_ir.Lowered.Expr.t =
      match e with
      | Any_cast (Variable (Index (_, Some name) | Named name), inner) when Id.Set.mem name phantom_name_set ->
        strip_phantom_any_cast_expr inner
      | Coerce ({plan = Cast_box {into = Variable (Index (_, Some name) | Named name); _}; _}, inner)
        when Id.Set.mem name phantom_name_set ->
        strip_phantom_any_cast_expr inner
      | _ -> e
    in
    Cpp_ir.Map.expr (strip_phantom_map ()) e
  and strip_phantom_any_cast_stmt s = Cpp_ir.Map.stmt (strip_phantom_map ()) s
  and strip_phantom_map () =
    Cpp_ir.Map.make ~expr:strip_phantom_any_cast_expr ~stmt:strip_phantom_any_cast_stmt ~type_:Fun.id ()
  in
  let stmts =
    if Id.Set.is_empty phantom_name_set then stmts
    else List.map strip_phantom_any_cast_stmt stmts
  in
  ( ( Method
        { name = func_name;
          globref = Some func_ref;
          type_params = tparams;
          return_type = ret;
          params;
          body = stmts;
          receiver =
            Instance
              { this_position = this_pos;
                is_const = true;
                ref_qualifier = Any;
                returns_field = Core_plan.Escape.returns_receiver_field ~this_pos body };
          is_inline = false;
          no_pure;
          constexpr = Undecided;
          is_noexcept = false;
          is_conversion = false;
          binders = parameter_binders cx env params;
          modes;
          receiver_binder = Option.bind this_arg_id (local_binder cx env);
          control = Control_ir.Outcome.Generated },
      Public,
      Untagged )
    : Cpp_ir.Lowered.phase Cpp_ir.Field.member )

(** The methods generated ahead of the files, by the function each is made
    of, with the struct and variables it was generated for, and the helpers
    lifted out of its body. *)
let methods_ahead :
    ((GlobRef.t * Id.t list) * (Cpp_ir.Lowered.phase Cpp_ir.Field.member * Cpp_ir.Lowered.Decl.t list)) list
    Core.Ref.User.Tbl.t =
  Core.Ref.User.Tbl.create 16

let () = Base.State.on_reset Base.State.Unit (fun () -> Core.Ref.User.Tbl.reset methods_ahead)

(** [generate_method_ahead name vars candidate] generates the method made of
    [candidate] in the inductive [name], whose variables are [vars], before
    the files are rendered, records it in {!methods_ahead} with the helpers
    lifted out of its body, and returns those helpers. *)
let generate_method_ahead cx name vars ((func_ref, _, _, _) as candidate) =
  let generation = collecting_lifted cx (fun () -> generate_method cx name vars candidate) in
  Core.Ref.User.Tbl.replace methods_ahead func_ref
    (((name, vars), generation)
     :: Option.default [] (Core.Ref.User.Tbl.find_opt methods_ahead func_ref) );
  snd generation

(** [check_method_ahead name vars candidate] generates the method again and
    raises an anomaly unless it is the one {!generate_method_ahead}
    recorded.  Run under [CRANE_CHECK_IR], in the reverse order: the order
    methods are generated in must not change them. *)
let check_method_ahead cx name vars ((func_ref, _, _, _) as candidate) =
  let recorded =
    List.find_map
      (fun ((name', vars'), (field, _)) ->
        if globref_equal name name' && List.equal Id.equal vars vars' then Some field else None )
      (Option.default [] (Core.Ref.User.Tbl.find_opt methods_ahead func_ref))
  in
  let again = fst (collecting_lifted cx (fun () -> generate_method cx name vars candidate)) in
  if not (Option.equal (fun a b -> compare a b = 0) recorded (Some again)) then
    CErrors.anomaly
      Pp.(str "Crane: the method " ++ GlobRef.print func_ref
          ++ str " was generated differently in reverse order.")

(** [gen_single_method name vars candidate] is the method made of
    [candidate] in the inductive [name] whose variables are [vars], as
    generated ahead of the files ({!generate_method_ahead}), its helpers
    lifted again into the generation that takes it.  Under [CRANE_CHECK_IR]
    it is generated again and compared. *)
let gen_single_method cx name vars ((func_ref, _, _, _) as candidate) =
  match
    List.find_map
      (fun ((name', vars'), g) ->
        if globref_equal name name' && List.equal Id.equal vars vars' then Some g else None )
      (Option.default [] (Core.Ref.User.Tbl.find_opt methods_ahead func_ref))
  with
  | Some (field, lifted) ->
    relift cx lifted;
    if Base.Probe.checking ()
       && compare field (fst (collecting_lifted cx (fun () -> generate_method cx name vars candidate))) <> 0
    then
      CErrors.anomaly
        Pp.(str "Crane: the method " ++ GlobRef.print func_ref
            ++ str " was generated differently ahead of the header and in it.");
    field
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: the method " ++ GlobRef.print func_ref
          ++ str " was not generated ahead of the files.")

(** The methods made of [candidates] in the inductive [name], as its struct
    declares them ({!Cpp_passes.Borrow_projection.lend}), with their control lowered
    from their ControlIR where that is the bridge's to lower
    ({!Control_to_cpp.Lower.lower_struct_methods}).  The struct is merged into
    its module's where it is the one the module is promoting, or [merged]
    says so. *)
let gen_methods cx ?(merged = false) name vars candidates =
  let merged =
    merged || Option.cata (fun r -> globref_equal r name) false !Unit_plan.Cpp_state.eponymous_promote_ref
  in
  Control_to_cpp.Lower.lower_struct_methods ~unit:(Lowering_state.unit_context cx) ~merged name vars
    (List.concat_map
       (fun c -> Cpp_passes.Borrow_projection.lend ~coinductive:(Base.Table.is_coinductive name) (gen_single_method cx name vars c))
       candidates )

(** Does the Core type [core_ty] contain [ind_ref] (or a mutual sibling) anywhere
    in its type arguments, but NOT at the top level?  Used to detect fields
    like [list(tree(A))] inside [tree]'s definition, which need field-level
    [shared_ptr] wrapping instead of type-argument wrapping. *)
let core_type_has_nested_self_ref ~ind_ref core_ty =
  let ind_kn_opt =
    match ind_ref with
    | GlobRef.IndRef (kn, _) -> Some kn
    | _ -> None
  in
  let is_self_or_mutual r =
    globref_equal r ind_ref
    || match r, ind_kn_opt with
       | GlobRef.IndRef (kn2, _), Some kn ->
         MutInd.CanOrd.equal kn2 kn
       | _ -> false
  in
  let rec has_self_ref = function
    | Core.Type.Global_app {head = r; type_arguments = args; _} ->
      is_self_or_mutual r || List.exists has_self_ref args
    | Core.Type.Meta {contents = Some t} -> has_self_ref t
    | Core.Type.Arrow {parameter = t1; result = t2} ->
      has_self_ref t1 || has_self_ref t2
    | _ -> false
  in
  match core_ty with
  | Core.Type.Global_app {head = r; type_arguments = args; _} when not (is_self_or_mutual r) ->
    List.exists has_self_ref args
  | Core.Type.Meta {contents = Some (Core.Type.Global_app {head = r; type_arguments = args; _})}
    when not (is_self_or_mutual r) ->
    List.exists has_self_ref args
  | _ -> false

(** Does [core_ty] recurse into [ind_ref] specifically THROUGH a boxed-element
    container (a container boxing its element, [BoxedComponent], e.g. [list <self>]
    mapped to [immer::flex_vector<immer::box<self>>])?  When it does, the element
    box already breaks the completeness cycle, so the outer field-level
    [shared_ptr]/arena-pointer indirection is redundant and the field can be
    stored by value. *)
let core_type_recurses_through_boxed_container ~ind_ref core_ty =
  let rec find_boxed_rec t =
    match t with
    | Core.Type.Global_app {head = g; type_arguments = args; _} ->
      ( match Base.Table.find_boxed_wrapper_opt g with
      | Some _ when core_type_has_nested_self_ref ~ind_ref t -> true
      | _ -> List.exists find_boxed_rec args )
    | Core.Type.Arrow {parameter = a; result = b} -> find_boxed_rec a || find_boxed_rec b
    | Core.Type.Meta {contents = Some t'} -> find_boxed_rec t'
    | _ -> false
  in
  find_boxed_rec core_ty

(** Completeness-aware element wrapping: if a constructor field of [ind_ref]
    recurses THROUGH a boxed-element container (a container carrying a
    [BoxedComponent] box, e.g. [list <self>] where
    [list -> immer::flex_vector]), record [ind_ref] as an inductive that must
    be boxed as a container element everywhere it occurs, so its C++
    representation is type-consistent: a type is complete only after its
    definition, and a container of the incomplete type is legal only when
    each element sits behind a box.  Call this for every constructor field
    type. *)
let maybe_record_boxed_recursive_ind ~ind_ref core_ty =
  if core_type_recurses_through_boxed_container ~ind_ref core_ty then
    Base.Table.add_boxed_recursive_ind ind_ref

(** The type a constructor struct of the inductive [name] stores field [ty]
    at, under the variable names [var_names]: recursive occurrences and,
    under [Crane BoxedFields], held inductives behind the smart pointer.
    Every reading of a field's storage -- the struct, its factories, its
    conversion to another instantiation, the pointer fields planned before
    rendering -- comes from here.  Recursive fields are always the ordinary
    smart pointer ([Tshared_ptr], rendered as std::shared_ptr / crane::rc);
    whether an object lives in an arena is decided per object at the factory
    call site, not baked into the field type. *)
let constructor_field_storage cx ~name ~is_coinductive var_names ty =
  let cpp_ty =
    Types.cpp_ir_of_core_type cx (empty_env ()) ~ns:(Core.Ref.User.Set.singleton name) var_names ty
  in
  (* Wrap fields that contain a nested self-reference in
     their type arguments (e.g. list(tree(A)) inside tree).
     The cycle is broken at the field level using a bare
     (no-ns) type so the outer shared_ptr provides pointer
     indirection without extra inner shared_ptrs for elements.
     E.g. option(chain) → shared_ptr<optional<chain>>,
          list(tree)   → shared_ptr<List<tree>>.
     The body sees *a0 at the bare type directly with no
     element-wise conversion needed. *)
  (* Completeness-aware element wrapping: record [name] as boxed wherever it
     is a container element ({!maybe_record_boxed_recursive_ind}). *)
  maybe_record_boxed_recursive_ind ~ind_ref:name ty;
  let bare_cpp_ty = Types.cpp_ir_of_core_type cx (empty_env ()) var_names ty in
  if core_type_has_nested_self_ref ~ind_ref:name ty && not is_coinductive then
    (* If the field recurses THROUGH a boxed-element container, the
       element box already breaks the completeness cycle, so the outer
       shared_ptr/arena pointer is redundant: store the container by
       value. *)
    if core_type_recurses_through_boxed_container ~ind_ref:name ty then bare_cpp_ty
    else Shared_pointer bare_cpp_ty
  else
    match cpp_ty with
    | Shared_pointer _ -> cpp_ty
    | _ when (not is_coinductive) && boxes_field ty -> Shared_pointer bare_cpp_ty
    | _ when (not is_coinductive) && boxes_param_field ~owner:name ty && bare_cpp_ty <> Any ->
      External (Cpp_ir.Crane_rt.field, [bare_cpp_ty])
    | _ -> cpp_ty

(** A field's storage type at the inductive's own variables [vars], erased
    where the inductive has none. *)
let constructor_field_at_own_vars vars (cpp_ty : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t =
  if vars = [] then
    match cpp_ty with
    | Shared_pointer _ -> tvar_erase_type cpp_ty
    | _ when has_unnamed_tvar cpp_ty -> Any
    | _ -> cpp_ty
  else cpp_ty

(** The fields of a constructor of [name], of types [tys], that its struct
    stores behind the smart pointer, each with whether it holds [name]
    itself and whether its value lies in the slot ({!Core_plan.Pointer_slot}): what loop lowering reads off the struct, decided before it is
    generated ({!Core_plan.Pointer_fields.add}). *)
let constructor_pointer_fields cx ~name ~is_coinductive vars tys =
  List.concat
    (List.mapi
       (fun i ty ->
         match
           constructor_field_at_own_vars vars
             (constructor_field_storage cx ~name ~is_coinductive vars ty)
         with
         | Shared_pointer p ->
           let recursive = match p with Entity_application (r, _, _) -> globref_equal r name | _ -> false in
           let in_slot = Core_plan.Pointer_slot.of_pointee p <> Core_plan.Pointer_slot.Pointer in
           [{Core_plan.Pointer_fields.index = i; recursive; pointee = p; in_slot}]
         | _ -> [] )
       tys )

(** Whether Core type [t] is a reference to [ref_name] applied to the same type
    variables [ref_vars], its parameters (i.e., a direct recursive or mutual
    recursive occurrence).  The arguments after them are a family's type
    indices, which its C++ type does not take: [succE : expr nat -> expr nat]
    holds an [expr] like any other. *)
let rec is_ref_to ref_name ref_vars = function
  | Core.Type.Global_app {head = r; type_arguments = args; _} ->
    globref_equal r ref_name
    && List.length args >= List.length ref_vars
    && List.for_all
         (fun (j, arg) ->
           match arg with
           | Core.Type.Variable {variable = k; _} -> k = j + 1
           | Core.Type.Meta {contents = Some (Core.Type.Variable {rigidity = Core.Type.Rigidity.Schematic;
                                                                  variable = k})}
           | Core.Type.Meta {contents = Some (Core.Type.Variable {rigidity = Core.Type.Rigidity.Rigid;
                                                                  variable = k})} ->
             k = j + 1
           | _ -> false)
         (List.mapi (fun j a -> (j, a)) (CList.firstn (List.length ref_vars) args))
  | Core.Type.Meta {contents = Some t} -> is_ref_to ref_name ref_vars t
  | _ -> false

(* Short names for the CppIR modules the struct is built from. *)
module T = Cpp_ir.Type
module E = Cpp_ir.Expr
module S = Cpp_ir.Stmt
module F = Cpp_ir.Field
module B = Cpp_ir.Build
module V = F.Visibility
module Sec = F.Section

(** A plain static member function: no template parameters, no [this], and
    none of the qualifiers a real method carries.  Factories are the only
    producer -- they are methods with every flag off, so they are spelled as
    methods rather than as a second, near-identical field kind. *)
let static_method ~name ~ret ~params ~body : Cpp_ir.Lowered.phase F.Method.t =
  { name;
    globref = None;
    type_params = [];
    return_type = ret;
    params;
    body;
    receiver = Static;
    is_inline = false;
    no_pure = false;
    constexpr = Undecided;
    is_noexcept = false;
    is_conversion = false;
    binders = [];
    modes = [];
    receiver_binder = None;
    control = Control_ir.Outcome.Generated }

(** [accessor ~no_pure name ret body] is the member [name] of the struct
    returning [ret] by [body], called on [this] and taking nothing else:
    [const] unless [is_const] says otherwise, an accessor's section unless
    [section] says otherwise. *)
let accessor ?(is_const = true) ?(is_inline = false) ?(section = F.Section.Accessors) ~no_pure name ret body
    : Cpp_ir.Lowered.phase F.member =
  ( Method
      { name = Id.of_string name;
        globref = None;
        type_params = [];
        return_type = ret;
        params = [];
        body;
        receiver = Instance {this_position = 0; is_const; ref_qualifier = Any; returns_field = false};
        is_inline;
        no_pure;
        constexpr = Undecided;
        is_noexcept = false;
        is_conversion = false;
        binders = [];
        modes = [];
        receiver_binder = None;
        control = Control_ir.Outcome.Generated },
    Public,
    section )

(** [constructor ?tparams ?explicit ?delegate ?body params inits] is a
    constructor of the struct, its body empty and itself [explicit] unless
    said otherwise, in the creators' section. *)
let constructor ?(tparams = []) ?(explicit = true) ?(from_instantiation = false) ?delegate ?(body = []) params inits :
    Cpp_ir.Lowered.phase F.member =
  (Constructor {type_params = tparams; params; delegate; inits; body; explicit; noexcept = false; from_instantiation}, Public, Creators)

(** [t] with each inductive it names wrapped in its namespace, those [skip] answers for and inline
    mappings excepted. *)
let rec qualify_inductives_lowered ~skip (t : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t =
  let go = qualify_inductives_lowered ~skip in
  match t with
  | Entity_application (g, ts, es) -> (
    let core : Cpp_ir.Lowered.Type.t = Entity_application (g, List.map go ts, es) in
    match g with
    | GlobRef.IndRef _ when skip g -> core
    | GlobRef.IndRef _ when Base.Table.is_inline_custom g -> core
    | GlobRef.IndRef _ -> In_namespace (g, core)
    | _ -> core )
  | In_namespace (g, t) -> (
    let inner = go t in
    match inner with In_namespace (g2, _) when GlobRef.CanOrd.equal g g2 -> inner | _ -> In_namespace (g, inner) )
  | Shared_pointer t -> Shared_pointer (go t)
  | Reference (k, t) -> Reference (k, go t)
  | Const t -> Const (go t)
  | Pointer t -> Pointer (go t)
  | Function (args, ret) -> Function (List.map go args, go ret)
  | Named (id, ts) -> Named (id, List.map go ts)
  | External (id, ts) -> External (id, List.map go ts)
  | Non_deduced t -> Non_deduced (go t)
  | Rebind (h, x) -> Rebind (go h, go x)
  | Member (base, id) -> Member (go base, id)
  | t -> t

(** A CppIR lambda, for a lambda with no template parameters
    of its own: a [const] on the return type is dropped, and a nullary
    lambda whose body only throws is that abort. *)
let lambda params ret body ~(capture : Cpp_ir.Lowered.phase E.Capture.t) : Cpp_ir.Lowered.Expr.t =
  let return_type = match ret with Some (T.Const t) -> Some t | r -> r in
  match (params, body) with
  | [], [S.Throw msg] -> E.Abort (msg, match return_type with Some t -> t | None -> T.Any)
  | _ -> E.Lambda {params; type_params = []; return_type; body; capture; moved = []; binders = []; modes = []; fixpoint = None}

(** Generate the C++ declaration of an inductive type: an encapsulated struct
    with its methods.

    Produces one of four shapes depending on the inductive:
    {ul
    {- {b Empty}: a struct whose default constructor is deleted.}
    {- {b Enum}: a plain [enum class], for a non-mutual, non-custom inductive
       without parameters whose constructors are all nullary.}
    {- {b Flat}: a plain struct of public fields, for a flat inductive
       ({!Base.Table.is_flat_inductive}), with [clone], a conversion to another
       instantiation and one factory.}
    {- {b Variant}: a struct with a nested struct per constructor
       alternative (e.g. [Leaf {}], [Node { ... }]), [using variant_t =
       std::variant<Leaf, Node>] and a private member of that type ([v_], or
       [d_v_] under BDE); a coinductive holds a [crane::lazy<variant_t>]
       ([lazy_v_] / [d_lazyV_]) instead.}}

    The variant shape's members, in order: constructor structs, the variant
    alias, the marker aliases [crane_family_tag] / [crane_cheap_copy] where
    they apply, the private member, a default constructor, an explicit
    constructor per alternative, the converting constructor from another
    instantiation, the coinductive's thunk constructor, static factory
    methods (with their [__reuse] variants under [Crane Reuse]), the
    coinductive's [lazy_] factory, the iterative destructor for recursive
    types with re-defaulted copy/move members, [v_mut()], mutating methods,
    [v()], the coinductive's [lazy_cell()], and const methods.  Every shape
    gets the methods from [method_candidates] ({!gen_methods}).

    @param is_mutual       whether this type is part of a mutual block
    @param consarg_names   binder names from
                           {!Core.Inductive.Packet.t.ip_consarg_names}, indexed by
                           constructor: struct fields and factory parameters
                           use them instead of positional names ([d_a0])
    @param mutual_partners the other types of the mutual block, each with its
                           constructors, their argument types and binder
                           names
    @param vars            the inductive's template variable names
    @param name            the inductive
    @param cnames          its constructors
    @param tys             the argument types of each constructor
    @param method_candidates
      functions to generate as methods: [(func_ref, body, type, this_pos)]
    @param kind        whether the inductive is coinductive *)
let gen_ind_header_v2 cx
    ?(is_mutual = false)
    ?(consarg_names = [||])
    ?(mutual_partners = [])
    vars
    name
    cnames
    tys
    method_candidates
    ind_kind =
  let is_coinductive = ind_kind = Core.Inductive.Kind.Coinductive in
  (* Arena allocation is not a compile-time property of the type.  Every
     recursive field is the ordinary smart pointer ([std::shared_ptr] /
     [crane::rc]); the recursive-field factory
     is the *runtime-arena-aware* one ([crane::arena_make_shared] /
     [crane::rc<T>::make], see [Arena_scoped]), which bump-allocates from the
     current arena only when a [crane::arena_scope] is open at the call site and
     otherwise falls back to a plain heap allocation.  [arena_runtime_ok] just
     decides whether the generated factory contains that runtime branch at all:
     it requires the [Set Crane Arena] master switch (off by default, so the
     common case emits the plain make_shared/make_rc factory and pulls in no
     arena runtime); it is further suppressed for [Crane NoArena] types (which
     must never bump-allocate), and for coinductive (lazy thunks) and mutually
     recursive ([std::any]) types whose special field handling the runtime-arena
     path does not cover -- those keep the plain make_shared factory too. *)
  let arena_runtime_ok =
    Base.Table.arena_enabled ()
    && Base.Table.should_use_arena_at_runtime name
    && (not is_coinductive)
    && not is_mutual
  in
  let templates =
    hkt_templates name vars (List.concat (Array.to_list tys))
  in
  let type_params = templates in
  let ty_vars = List.map B.named_variable vars in

  (* Handle empty inductives (no constructors) - generate uninhabitable
     struct *)
  if Array.length cnames = 0 then
    (* For empty types like `Inductive empty : Type := .`, generate: struct
       empty { empty() = delete; }; This type cannot be constructed, matching
       the semantics of empty types. *)
    let method_fields =
      gen_methods cx name vars method_candidates
    in
    (Struct
       { ref_ = name;
         fields = [(F.Deleted_default_constructor, V.Public, Sec.Untagged)] @ method_fields;
         type_params;
         constraint_ = None;
         needs_shared_from_this = false }
      : Cpp_ir.Lowered.Decl.t)
  else (* Check if all constructors are nullary: eligible for enum class *)
    let all_nullary = Array.for_all (fun tys_list -> tys_list = []) tys in
    if all_nullary && vars = [] && (not is_mutual) && not (is_custom name) then (
      (* Register as enum inductive for type/constructor/match generation *)
      Base.Table.add_enum_inductive name;
      let ctor_names =
        Array.to_list
          (Array.map
             (fun c ->
               match c with
               | GlobRef.ConstructRef ((kn, i), cidx) ->
                 Id.of_string (Base.Common.enum_ctor_name_of_ref kn i cidx)
               | _ -> ctor_fallback_id 0 )
             cnames )
      in
      (Enum {ref_ = name; ctors = List.combine ctor_names (Array.to_list cnames); type_params = []}
        : Cpp_ir.Lowered.Decl.t) )
    else
      (* The main struct type: all inductives (including coinductives)
         are value types. *)
      let self_ty = T.Entity_application (name, ty_vars, []) in

      (* Preparation registered the flat inductives
         ({!Base.Table.is_flat_inductive_packet}). *)
      if Base.Table.is_flat_inductive name then begin
        let tys_list = tys.(0) in
        let c = cnames.(0) in
        let cname_str = ctor_struct_name_of_ref ~fallback_idx:0 c in
        let ctor_consarg_names =
          if 0 < Array.length consarg_names then consarg_names.(0) else [] in
        let n_fields = List.length tys_list in
        let field_ids =
          Naming.compute_and_register_field_names ~owner:c cname_str
            (Naming.augment_with_args_renaming c ctor_consarg_names)
            ctor_consarg_names n_fields in
        let erase_if_needed (cpp_ty : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t =
          if vars = [] then
            match cpp_ty with
            | Shared_pointer _ -> tvar_erase_type cpp_ty
            | _ when has_unnamed_tvar cpp_ty -> Any
            | _ -> cpp_ty
          else cpp_ty
        in
        (* A field's value type, and the type the struct stores it at:
           boxed under [Crane BoxedFields] when it holds an inductive. *)
        let value_ty var_names ty =
          erase_if_needed (Types.cpp_ir_of_core_type cx (empty_env ()) var_names ty)
        in
        let stored_ty var_names ty =
          let t = value_ty var_names ty in
          if boxes_field ty then T.Shared_pointer t else t
        in
        let flat_fields =
          List.mapi (fun j ty ->
            ((F.Data (List.nth field_ids j, stored_ty vars ty), V.Public, Sec.Data) : Cpp_ir.Lowered.phase F.member)
          ) tys_list
        in
        let field_exprs = List.map (fun fid -> E.Local fid) field_ids in
        let clone_body = [S.Return (Some (E.Braced field_exprs))] in
        let clone_field = accessor ~no_pure:true "clone" self_ty clone_body in
        let conversion_field =
          (* An inductive's [vars] already begin with its promoted variables
             (see [Emit.Entities]), so nothing is left to keep. *)
          conversion_to_other_instantiation cx ~leading:[] ~name ~templates ~vars
            ~fields:
              (List.mapi
                 (fun j ty -> (List.nth field_ids j, fun var_names -> stored_ty var_names ty))
                 tys_list)
        in
        let factory_name = Id.of_string (Naming.factory_name_of_ctor c) in
        let factory_params =
          List.mapi (fun j ty -> (List.nth field_ids j, value_ty vars ty)) tys_list
        in
        let factory_args =
          List.map2 (fun (param_name, cpp_ty) ty : Cpp_ir.Lowered.Expr.t ->
            if boxes_field ty then
              B.call (E.Allocate (Heap, cpp_ty)) [E.Move (E.Local param_name)]
            else if is_trivially_copyable_type cpp_ty then E.Local param_name
            else E.Move (E.Local param_name)
          ) factory_params tys_list
        in
        let factory_body = [S.Return (Some (E.Braced factory_args))] in
        let factory_field : Cpp_ir.Lowered.phase F.member =
          ( Method
              (static_method ~name:factory_name ~ret:self_ty
                 ~params:factory_params ~body:factory_body),
            V.Public, Sec.Creators )
        in
        let method_fields = gen_methods cx name vars method_candidates in
        let all_flat_fields =
          flat_fields @ [clone_field] @ conversion_field @ [factory_field]
          @ method_fields
        in
        (Struct
           { ref_ = name;
             fields = all_flat_fields;
             type_params;
             constraint_ = None;
             needs_shared_from_this = false }
          : Cpp_ir.Lowered.Decl.t)
      end else



      let field_storage_ty var_names ty = constructor_field_storage cx ~name ~is_coinductive var_names ty in
      let compute_field_cpp_ty ty =
        let cpp_ty = field_storage_ty vars ty in
        constructor_field_at_own_vars vars cpp_ty
      in
      (* A coinductive's constructor struct holds values of the coinductive
         itself and of its mutual siblings, each incomplete inside its own
         body.  Each of those types becomes a parameter of the struct, so the
         struct is completed only once they are. *)
      let deferred_ctor_struct cname fields =
        let group =
          (* Mutual siblings share their parameters. *)
          (name, vars)
          :: List.map (fun (pname, _, _, _) -> (pname, vars)) mutual_partners
        in
        let selves =
          List.mapi
            (fun k (r, rvars) ->
              ( (r, List.length rvars),
                ( Base.Generated_name.indexed "S" k,
                  (T.Entity_application (r, List.map B.named_variable rvars, []) : Cpp_ir.Lowered.Type.t) ) ) )
            group
        in
        let through_selves =
          Cpp_ir.Types.map (fun (t : Cpp_ir.Lowered.Type.t) ->
            match t with
            | Entity_application (r, args, _) | In_namespace (_, Entity_application (r, args, _)) -> (
              match
                List.find_opt
                  (fun ((r', n), _) -> globref_equal r r' && List.length args = n)
                  selves
              with
              | Some (_, (id, _)) -> B.named_variable id
              | None -> t )
            | _ -> t )
        in
        (List.map snd selves, List.map (fun (f, ty) -> (f, through_selves ty)) fields)
      in
      (* 1. Constructor alternative structs (simple, just fields, no make) *)
      let constructor_structs =
        Array.to_list
          (Array.mapi
             (fun i tys_list ->
               let c = cnames.(i) in
               let cname = ctor_struct_id_of_ref ~fallback_idx:i c in
               (* Fields: convert types, using self_ty for recursive
                  references *)
               let ctor_struct_name = Id.to_string cname in
               let ctor_consarg_names =
                 if i < Array.length consarg_names then consarg_names.(i)
                 else []
               in
               let n_fields = List.length tys_list in
               let field_ids =
                 Naming.compute_and_register_field_names ~owner:c ctor_struct_name
                   (Naming.augment_with_args_renaming c ctor_consarg_names)
                   ctor_consarg_names n_fields
               in
               let fields =
                 List.mapi
                   (fun j ty -> (List.nth field_ids j, compute_field_cpp_ty ty))
                   tys_list
               in
               (* Deferred only where a field names the incomplete type. *)
               let selves, deferred_fields = deferred_ctor_struct cname fields in
               if is_coinductive && deferred_fields <> fields then
                 ( (F.Deferred_struct {ctor = c; name = cname; selves; fields = deferred_fields}
                     : Cpp_ir.Lowered.phase F.t),
                   V.Public,
                   Sec.Types )
               else
                 ( F.Nested_struct
                     ( c,
                       cname,
                       List.map
                         (fun (f, ty) : Cpp_ir.Lowered.phase F.member -> (F.Data (f, ty), V.Public, Sec.Untagged))
                         fields ),
                   V.Public,
                   Sec.Types ) )
             tys )
      in

      (* 2. variant_t type alias - use simple Id-based refs that match nested struct names *)
      (* Note: nested structs inherit template params from parent, so don't add <A> to them *)
      let variant_ty : Cpp_ir.Lowered.Type.t =
        T.Variant
          ( (if Base.Table.is_shared_variant name then Shared else Inline),
            Array.to_list
             (Array.mapi
                (fun i c ->
                  let cname_id = ctor_struct_id_of_ref ~fallback_idx:i c in
                  (* Use T.Named for local nested struct types - no template args
                     since they inherit *)
                  T.Named (cname_id, []) )
                cnames ) )
      in
      (* Collision detection: internal names must not equal the enclosing type name *)
      let type_name_str = Base.Common.pp_global_name Type name in
      let escape_if_clashes base =
        if String.equal base type_name_str then base ^ "_" else base
      in
      let variant_alias_name = escape_if_clashes "variant_t" in
      let variant_using : Cpp_ir.Lowered.phase F.member =
        (F.Nested_type_alias ([], Id.of_string variant_alias_name, variant_ty), V.Public, Sec.Types)
      in
      (* A type parameterised by families is itself one: [crane::rebind_t]
         leaves it alone, as the family's own struct it is, rather than
         reading its erased index as an element (see [obj.h]). *)
      let element_using : Cpp_ir.Lowered.phase F.member list =
        if List.exists (fun i -> Base.Table.is_family_ind_param name i)
             (List.init (List.length vars) Fun.id)
        then
          [ ( F.Nested_type_alias ([], Id.of_string "crane_family_tag", T.Void),
              V.Public,
              Sec.Types ) ]
        else []
      in
      (* A coinductive value is a lazy cell, as cheap to copy as a pointer:
         a [crane::field] of it is not boxed (see field.h). *)
      let element_using =
        if is_coinductive && Base.Table.boxed_fields () then
          element_using
          @ [(F.Nested_type_alias ([], Id.of_string "crane_cheap_copy", T.Void), V.Public, Sec.Types)]
        else element_using
      in

      (* 3. Private variant member: v_ for inductive, lazy_v_ for coinductive *)
      let variant_member_name =
        escape_if_clashes
          (if Base.Table.std_lib () = "BDE" then
             (if is_coinductive then "d_lazyV_" else "d_v_")
           else
             (if is_coinductive then "lazy_v_" else "v_"))
      in
      let variant_alias_id = Id.of_string variant_alias_name in
      let variant_alias_ty : Cpp_ir.Lowered.Type.t = T.Named (variant_alias_id, []) in
      let vmn_id = Id.of_string variant_member_name in
      let variant_member_ty =
        if is_coinductive then
          T.External (Cpp_ir.Crane_rt.lazy_, [variant_alias_ty])
        else
          variant_alias_ty
      in
      let variant_member : Cpp_ir.Lowered.phase F.member =
        ( F.Data (Id.of_string variant_member_name, variant_member_ty),
          V.Private,
          Sec.Data )
      in

      (* A coinductive's cell type, [crane::lazy<variant_t>], as the callee of
         its constructor. *)
      let lazy_cell : Cpp_ir.Lowered.Expr.t =
        E.Local (Id.of_string_soft (Cpp_ir.Crane_rt.lazy_ ^ "<" ^ variant_alias_name ^ ">"))

      in

      (* 4. Public explicit constructors for each alternative.
         Public so that std::make_shared can construct instances directly
         (single allocation). *)
      (* Note: nested struct types don't need template args - they inherit from parent *)
      let public_ctors =
        Array.to_list
          (Array.mapi
             (fun i c ->
               let cname = ctor_struct_id_of_ref ~fallback_idx:i c in
               let param_name = Id.of_string "_v" in
               let param_ty = T.Named (cname, []) in
               if is_coinductive then
                 (* For coinductive:
                    d_lazyV_(crane::lazy<variant_t>(variant_t(std::move(_v)))) *)
                 let init_expr =
                   B.call lazy_cell
                     [ B.call (E.Local variant_alias_id)
                         [E.Move (E.Local param_name)] ]
                 in
                 let init_list = [(vmn_id, init_expr)] in
                 constructor [(param_name, param_ty)] init_list
               else
                 (* For inductive: d_v_(std::move(_v)) when the constructor
                    struct has non-trivial fields (shared_ptr etc.).  For
                    trivially-copyable structs (e.g., empty nullary constructors
                    like O, Nil, Leaf), skip std::move: it has no effect and
                    triggers performance-move-const-arg. *)
                 let has_nontrivial_fields =
                   List.exists (fun ty -> not (is_erased_type ty)) tys.(i)
                 in
                 let init_v =
                   if has_nontrivial_fields then E.Move (E.Local param_name)
                   else E.Local param_name
                 in
                 let init_list =
                   [(vmn_id, init_v)]
                 in
                 constructor [(param_name, param_ty)] init_list )
             cnames )
      in

      (* Default constructor, which lets loopify declare [T _result{};] for
         stack-based iteration.  An inductive's variant default-constructs to
         its first alternative (e.g. Nil); a coinductive's lazy cell to an
         empty one -- the state a moved-from value is already in, and which
         only a slot written before it is read, as [_result] is, may hold. *)
      let default_ctor =
        [constructor ~explicit:false [] []]
      in

      (* Iterative destructor preventing stack overflow from deeply recursive
         [shared_ptr] chains.  Drains recursive fields into an explicit stack,
         only entering nodes with [use_count() == 1] (sole ownership).

         Self-recursive types use [shared_ptr<Self>] directly on the stack.
         Mutually recursive types use a variant of the handle types when their
         drain has a small closed worklist, or an erased worklist otherwise.  Returns [[]] for non-recursive or coinductive types, and for
         a shared variant, whose blocks the runtime already frees iteratively
         (shared_block.h's [free_block]). *)
      (* A destructor walking its children with [use_count] tests says what
         it is for in one line. *)
      let iterative_teardown body =
        F.Destructor
          (S.Comment
             "Release the children this node alone owns in a loop, not recursively, so a deep value cannot overflow \
              the stack."
          :: body)
      in
      let iterative_destructor =
        (* Recursive fields are ordinary smart pointers even for arena-backed
           values (the region only owns the payload memory; per-node
           refcounting still drives destruction), so the
           iterative destructor that drains those smart-pointer chains is
           needed here exactly as for any other recursive type. *)
        if is_coinductive || Base.Table.is_shared_variant name then []
        else
          let is_direct_self_ref t = is_ref_to name vars t in
          (* Does [t] mention the inductive being generated anywhere, at any
             depth?  [is_direct_self_ref] only matches the type at the root. *)
          let rec contains_self t =
            is_direct_self_ref t
            || match t with
               | Core.Type.Meta {contents = Some t'} -> contains_self t'
               | Core.Type.Global_app {type_arguments = args; _} -> List.exists contains_self args
               | Core.Type.Arrow {parameter = a; result = b} -> contains_self a || contains_self b
               | _ -> false
          in
          let is_mutual_ref ty =
            List.exists
              (fun (pname, _, _, _) -> is_ref_to pname vars ty)
              mutual_partners
          in
          (* Self-recursion routed through another user-defined inductive
             (e.g. [RNode : box rose -> rose], where [box] is a plain
             one-field wrapper).  The occurrence is neither direct nor a
             list, so without this the type would look non-recursive, no
             drain would be emitted at all, and destruction would recurse once
             per level
             through the default member-wise [~shared_ptr] chain -- a stack
             overflow on deep values (CWE-674; regression:
             tests/regression/wrapper_nested_recursion_no_drain).

             Restricted to "flat" wrappers: single-constructor inductives
             laid out as a plain struct, so a uniquely-owned
             [shared_ptr<box<rose>>] reaches its nested [rose] by a direct
             member access.  Multi-constructor wrappers would need per-
             alternative [get_if] dispatch and are still classified [`None].

             Returns the wrapper's field names that hold a self-reference:
             those whose declared type is a parameter the field instantiates
             with [Self], plus any that name [Self] outright. *)
          let wrapper_self_fields g args =
            match g with
            | GlobRef.IndRef (kn, i) when Base.Table.is_flat_inductive g ->
              let ctor = GlobRef.ConstructRef ((kn, i), 1) in
              (match Base.Table.get_ctor_ip_types_opt ctor with
               | None -> []
               | Some ip_types ->
                 let cname_str = ctor_struct_name_of_ref ~fallback_idx:0 ctor in
                 let nargs = List.length args in
                 List.filter_map
                   (fun (j, fty) ->
                     let rec holds_self = function
                       | Core.Type.Variable {variable = k; _} ->
                         k >= 1 && k <= nargs
                         && is_direct_self_ref (List.nth args (k - 1))
                       | Core.Type.Meta {contents = Some t} -> holds_self t
                       | t -> is_direct_self_ref t
                     in
                     if holds_self fty
                     then Some (Base.Common.lookup_ctor_field_name ~owner:ctor cname_str j)
                     else None)
                   (List.mapi (fun j t -> (j, t)) ip_types))
            | _ -> []
          in
          (* Recognise a "list-shaped" inductive: exactly two constructors, the
             first nullary and the second [A -> g A -> g A].  That is the shape
             the [`List] drain below knows how to walk iteratively.

             [is_list_global] matches only the stdlib [list], by identity.  A
             user-defined inductive of the same shape needs the same treatment,
             because a type whose recursion goes *through* it --
             [Inductive tree := node : nat -> lst tree -> tree] -- has no direct
             self-reference and so would otherwise get no iterative drain at
             all.  Destroying a deep value then recurses
             ~lst<tree> -> ~tree -> ~lst<tree> -> ... and overflows the stack. *)
          let is_list_shaped_ind g =
            match g with
            | GlobRef.IndRef (kn, i) ->
              let ctor j =
                Base.Table.get_ctor_ip_types_opt (GlobRef.ConstructRef ((kn, i), j))
              in
              (* A third constructor means this is not the Nil/Cons shape. *)
              ctor 3 = None
              && (match (ctor 1, ctor 2) with
                  | Some [], Some [elem; tail] ->
                    let is_first_tvar t =
                      match Base.Type_util.resolve_meta t with
                      | Core.Type.Variable {variable = 1; _} -> true
                      | _ -> false
                    in
                    let is_self t =
                      match Base.Type_util.resolve_meta t with
                      | Core.Type.Global_app {head = g'; _} -> globref_equal g' g
                      | _ -> false
                    in
                    is_first_tvar elem && is_self tail
                  | _ -> false)
            | _ -> false
          in
          let rec classify_core_self_ref = function
            | core_ty when is_direct_self_ref core_ty -> `Direct
            | Core.Type.Global_app {head = g; type_arguments = [arg]; _}
              when (is_list_global g || is_list_shaped_ind g)
                   && is_direct_self_ref arg ->
              `List g
            | Core.Type.Meta {contents = Some t} -> classify_core_self_ref t
            | Core.Type.Global_app {head = g; type_arguments = args; _} as core_ty
              when not (globref_equal g name) ->
              (match wrapper_self_fields g args with
               | [] ->
                 (* Recursion routed through some *other* mediating shape --
                    [prod], [option], a record, a list of pairs, a nested list,
                    a user-defined option-like inductive, ...  The cases above
                    cover the direct, list-shaped and flat-wrapper shapes,
                    which have dedicated drains; everything else is handed to
                    [harvest_field],
                    which walks the mediator's structure and moves out every
                    [Self] it reaches.  See its comment for the traversal. *)
                 if List.exists contains_self args then `Nested core_ty else `None
               | fields -> `Wrapper fields)
            | _ -> `None
          in
          let has_mutual =
            Array.exists (fun tys_list ->
              List.exists is_mutual_ref tys_list) tys
          in
          (* Shared identifiers used across the destructor body *)
          let _stack_id = Id.of_string "_stack" in
          let _alt_id = Id.of_string "_alt" in
          let _v_id = Id.of_string "_v" in
          let _cur_id = Id.of_string "_cur" in
          let _sp_id = Id.of_string "_sp" in
          let _pv_id = Id.of_string "_pv" in
          (* The alias, under whatever name it was actually emitted: an
             inductive named [variant_t] pushes it to [variant_t_]. *)
          let variant_t_ty = variant_alias_ty in
          let self_ty : Cpp_ir.Lowered.Type.t = T.Entity_application (name, ty_vars, []) in
          (* Qualify inductive references for use outside [name]'s own scope;
             [name] itself is skipped because the destructor is written inside
             it. *)
          let q_destr ty =
            let skip g = GlobRef.CanOrd.equal g name in
            qualify_inductives_lowered ~skip ty
          in
          (* Expand a [Drain "..."] template for a custom container field into a
             statement list. [%scrut] -> the container field expression [scrut];
             [%yield(e)] -> a structured [push_back(make_rc<Self>(e))] onto the
             worklist. The template is split into raw chunks around the structured
             pushes so that the [_stack] reference is a real [E.Local] the lambda
             capture-analysis can see (a fully-raw body would collapse to an
             empty [[]] capture). [%yield]'s argument is captured with
             balanced-paren matching, so it may itself contain parentheses
             (e.g. [std::move(%scrut.front())]). *)
          let expand_drain_template ~scrut ~self tmpl =
            let subst s = Base.Common.render_template [("%scrut", scrut)] s in
            List.map
              (function
                | Cpp_ir.Foreign_template.Drain_text t -> S.Foreign_text (subst t)
                | Drain_yield arg ->
                  S.Expression
                    (E.Access_call
                       ( Dot,
                         E.Local _stack_id,
                         Id.of_string "push_back",
                         [B.call (E.Allocate (Heap, self)) [E.Foreign_text (subst arg)]] )) )
              (Cpp_ir.Foreign_template.drain_template tmpl)
          in
          (* Every drain below establishes sole ownership with
             [p && p.use_count() == 1] and then mutates the pointee, moving a
             value out of it.  Emitted right after each such test, before the
             first access to the pointee.  Why that is thread-safe:

             1. The count cannot rise behind our back, so this is not a
                check-then-use race.  Incrementing a refcount requires copying
                an existing owning pointer, i.e. already holding a reference.
                If the count is 1 and *we* hold that one reference, no other
                owning pointer exists anywhere, so there is nothing for another
                thread to copy from.  The only ways to obtain a reference from
                a non-owning handle -- weak_ptr::lock, shared_from_this -- both
                require an existing strong reference to succeed.  So once we
                observe 1 from the sole-owner position, the value is stable.

                The error is one-sided, in the safe direction: a spuriously
                *high* reading is possible (another owner's decrement not yet
                visible to us) and merely stops the drain early, leaving the
                node to die with its real owner.  A spuriously *low* reading,
                the dangerous one, cannot occur.

             2. What the bare count test does not give us, against an atomic
                control block, is *synchronization*.  [use_count] is a relaxed
                load, so on its own it establishes no happens-before with the
                release-decrement of the owner that just dropped the other
                reference: our writes into the node could formally race with
                that owner's last reads of it.  The fence supplies the missing
                acquire edge.

             The fence must come *after* the load, not before.  Per
             [atomics.fences]p4, a release operation A synchronizes with an
             acquire fence B only if some atomic operation X reads the value
             written by A and X is *sequenced before* B.  Here A is the other
             thread's release-decrement, X is our [use_count] load, and B is
             this fence -- so X has to precede B.  A fence hoisted above the
             load has no such X and is a no-op for this purpose.  The fence is
             retroactive: the load carries the value, and the fence upgrades it
             to an acquire.  (Rule of thumb: acquire fence after the load,
             release fence before the store.)  This mirrors shared_ptr's own
             destructor, which acquire-fences after observing the last
             reference and before running the deleter.

             With three or more owners we synchronize with every dropper, not
             just the last: refcount decrements are read-modify-writes and so
             form a release sequence, and reading its final value picks up the
             whole chain.  That is the same argument that makes refcounting
             work at all.

             Under [Crane NonAtomicRc] the control block is single-threaded --
             no atomics, no decrement to pair with -- so no fence is emitted,
             and <atomic>, which {!Cpp_passes.Demands} demands for the fence's text,
             is not included on its account. *)
          let unique_fence =
            if Lowering_state.non_atomic_rc cx then []
            else [S.Foreign_text Cpp_passes.Demands.acquire_fence]
          in
          let is_sole p =
            E.Binary (Equal, E.Access_call (Dot, p, Id.of_string "use_count", []), E.Literal (Int 1))
          in
          (* Generic mediator harvester.

             A constructor field whose type merely *contains* [Self] --
             [(Self * nat)], [option (option Self)], [list (nat * Self)],
             [cell Self], [w Self] where [w] holds a [list] -- reaches its
             nested [Self]s through an arbitrary composition of products,
             options, records and other inductives.  Giving each such shape
             its own case in [classify_core_self_ref] would leave every
             unrecognised one with no drain at all, so destroying a deep value
             would recurse once per level and overflow the stack (CWE-674).

             Instead of enumerating shapes, [harvest_val] walks the mediator's
             *type* and emits the C++ that walks the corresponding value,
             moving every [Self] it finds onto the destructor's worklist.  Two
             mutually recursive halves:

             - [harvest_val ty e]: [e] is a bare lvalue of [ty]'s value type.
             - [harvest_ptr ty p]: [p] is a [shared_ptr] to one, so it first
               establishes sole ownership ([p && p.use_count() == 1], plus the
               acquire fence -- see [unique_fence]) and resets [p] afterwards.

             The representation rule the two rely on is the one
             [compute_field_cpp_ty] implements: a constructor field is behind a
             [shared_ptr] exactly when its declared type names its own
             inductive or nests a reference to it; type *arguments* are always
             stored bare.  [field_is_ptr] mirrors that decision.

             A mediator that recurses into itself (a list spine, a tree) cannot
             be expanded inline -- generation would not terminate -- so it gets
             its own local worklist and a loop, which is also what keeps the
             generated code's stack depth bounded.  Ownership is re-established
             per cell inside that loop, not just at the head: cells share their
             tails, so a suffix may still belong to a live value.

             Anything the walk does not understand (custom containers other
             than [std::pair]/[std::optional], mutual blocks, non-uniform
             recursion, or a type nested deeper than [harvest_fuel]) raises
             [Harvest_bail] and the field is left undrained -- the same as
             having no drain for it, never something worse. *)
          let harvest_fuel = 12 in
          let hv_seq = ref 0 in
          let fresh_hv p =
            incr hv_seq;
            p ^ string_of_int !hv_seq
          in
          let cpp_of_core t =
            Types.cpp_ir_of_core_type cx (empty_env ()) vars t
          in

          (* Spelled as from outside the inductive's own scope, which is where
             the destructor's helper types are named. *)
          let outer_ty = q_destr in
          let outer_core t = outer_ty (cpp_of_core t) in
          (* [e.m()] -- the harvester only ever calls nullary members
             ([use_count], [reset], [has_value], [v_mut]) on a value. *)
          let dot0 e m = E.Access_call (Dot, e, Id.of_string m, []) in
          (* [p->m()], for a [p] that is a raw or smart pointer. *)
          let arrow0 e m = E.Access_call (Arrow, e, Id.of_string m, []) in
          (* Guard [body] on [p] being the sole owner of its pointee -- every
             drain moves a value out of one, so it must first establish that
             nobody else can see it.  The acquire fence follows the [use_count]
             test rather than preceding it; see [unique_fence]. *)
          let sole_owner p body =
            [S.If {condition = E.Binary (And, p,
                E.Binary (Equal, dot0 p "use_count", E.Literal (Int 1))); then_ = unique_fence @ body; else_ = []}]
          in
          (* [_stack.push_back(make_shared<Self>(std::move(e)))] -- hand one
             discovered [Self] to the destructor's worklist. *)
          let push_self_stmt e =
            S.Expression (E.Access_call (Dot, 
              E.Local _stack_id,
              Id.of_string "push_back",
              [ B.call
                  (E.Allocate (Heap, outer_ty self_ty))
                  [E.Move e] ]))
          in
          (* Substitute a mediator's actual type arguments into one of its
             declared constructor field types. *)
          let rec subst_targs args t =
            match t with
            | Core.Type.Meta {contents = Some t'} -> subst_targs args t'
            | Core.Type.Variable {variable = k; _} ->
              if k >= 1 && k <= List.length args then List.nth args (k - 1)
              else t
            | Core.Type.Global_app {head = g; type_arguments = ts; index_arguments = l} ->
              Core.Type.Global_app {head = g; type_arguments = List.map (subst_targs args) ts; index_arguments = l}
            | Core.Type.Arrow {parameter = a; result = b} ->
              Core.Type.Arrow {parameter = subst_targs args a; result = subst_targs args b}
            | _ -> t
          in
          (* [(ctor index (1-based), declared field types)] for every
             constructor of [g], or [None] if [g] is not an inductive we can
             enumerate. *)
          let ind_ctor_tys g =
            match g with
            | GlobRef.IndRef (kn, i) ->
              let rec go j acc =
                match
                  Base.Table.get_ctor_ip_types_opt (GlobRef.ConstructRef ((kn, i), j))
                with
                | None -> List.rev acc
                | Some ftys -> go (j + 1) ((j, ftys) :: acc)
              in
              (match go 1 [] with [] -> None | l -> Some l)
            | _ -> None
          in
          let mentions g t =
            let rec go t =
              match t with
              | Core.Type.Meta {contents = Some t'} -> go t'
              | Core.Type.Global_app {head = g'; type_arguments = args; _} ->
                globref_equal g' g || List.exists go args
              | Core.Type.Arrow {parameter = a; result = b} -> go a || go b
              | _ -> false
            in
            go t
          in
          (* Mirrors [compute_field_cpp_ty]: is field type [fty] of inductive
             [g] stored behind a smart pointer? *)
          let field_is_ptr g fty =
            let root_is_g =
              match Base.Type_util.resolve_meta fty with
              | Core.Type.Global_app {head = g'; _} -> globref_equal g' g
              | _ -> false
            in
            (root_is_g || core_type_has_nested_self_ref ~ind_ref:g fty)
            && not (core_type_recurses_through_boxed_container ~ind_ref:g fty)
          in
          let exception Harvest_bail in
          let starts_with p s =
            String.length s >= String.length p
            && String.equal (String.sub s 0 (String.length p)) p
          in
          let rec harvest_val fuel ty e =
            if fuel <= 0 then raise Harvest_bail;
            let ty = Base.Type_util.resolve_meta ty in
            if is_direct_self_ref ty then [push_self_stmt e]
            else
              match ty with
              | Core.Type.Global_app {head = g; type_arguments = args; _} when List.exists contains_self args ->
                (match Base.Table.find_custom_opt g with
                 | Some tmpl when starts_with "std::optional" tmpl ->
                   (match args with
                    | [a] ->
                      let body = harvest_val (fuel - 1) a (E.Dereference e) in
                      if body = [] then []
                      else [S.If {condition = dot0 e "has_value"; then_ = body; else_ = []}]
                    | _ -> raise Harvest_bail)
                 | Some tmpl when starts_with "std::pair" tmpl ->
                   (match args with
                    | [a; b] ->
                      let fld n = E.Access (Dot, e, Id.of_string n) in
                      (if contains_self a
                       then harvest_val (fuel - 1) a (fld "first")
                       else [])
                      @ (if contains_self b
                         then harvest_val (fuel - 1) b (fld "second")
                         else [])
                    | _ -> raise Harvest_bail)
                 | Some _ -> raise Harvest_bail
                 | None -> harvest_ind (fuel - 1) g args e)
              | _ -> raise Harvest_bail
          and harvest_ptr fuel ty p =
            let body = harvest_val fuel ty (E.Dereference p) in
            if body = [] then []
            else sole_owner p (body @ [S.Expression (dot0 p "reset")])
          and harvest_ind fuel g args e =
            (* Mutual blocks would need a heterogeneous worklist; the mutual
               drain further down handles those for [Self] itself, but not for
               a mediator, so bail. *)
            (match g with
             | GlobRef.IndRef (kn, _) ->
               let mib = Global.lookup_mind kn in
               if Array.length mib.Declarations.mind_packets > 1 then
                 raise Harvest_bail
             | _ -> raise Harvest_bail);
            let ctors =
              match ind_ctor_tys g with
              | None -> raise Harvest_bail
              | Some c -> c
            in
            let g_ty = Core.Type.Global_app {head = g; type_arguments = args; index_arguments = []} in
            let g_cpp = outer_core g_ty in
            let self_recursive =
              List.exists
                (fun (_, ftys) -> List.exists (mentions g) ftys)
                ctors
            in
            (* Statements for one bare value [x] of [g args].  [on_spine], when
               given, diverts the mediator's own recursive fields to a local
               worklist instead of expanding them inline. *)
            let body_for on_spine x =
              let ctor_ref j = GlobRef.ConstructRef (
                (match g with
                 | GlobRef.IndRef (kn, i) -> (kn, i)
                 | _ -> raise Harvest_bail), j)
              in
              let field_stmts cname_str access ftys =
                List.concat
                  (List.mapi
                     (fun k fty ->
                       let inst = subst_targs args fty in
                       if not (contains_self inst) then []
                       (* [Crane BoxedFields]: a type-parameter field holding
                          [Self] is a [crane::field_box], a shared block, and a
                          shared block freed while another is being freed is
                          queued rather than freed in place (shared_block.h):
                          its destruction cannot recurse, so there is nothing
                          to drain. *)
                       else if boxes_param_field ~owner:g fty then []
                       else
                         let fe =
                           access
                             (Base.Common.lookup_ctor_field_name ~owner:g cname_str k)
                         in
                         (* A field boxed for its own type is a pointer like a
                            recursive one. *)
                         let is_ptr = field_is_ptr g fty || boxes_field fty in
                         match on_spine with
                         | Some push
                           when is_ptr && outer_core inst = g_cpp ->
                           push fe
                         | _ ->
                           if is_ptr then harvest_ptr (fuel - 1) inst fe
                           else harvest_val (fuel - 1) inst fe)
                     ftys)
              in
              let record_field_names =
                (* Rocq [Record]s are emitted as a plain struct whose members
                   are named after the projections, not as a variant with
                   generic [aN] constructor fields. *)
                match (ctors, Base.Table.get_record_fields g) with
                | ([(_, ftys)], (_ :: _ as fs))
                  when List.length fs = List.length ftys ->
                  (try
                     Some (List.map
                             (function
                              | Some fr -> Base.Common.pp_global_name Base.Common.Term fr
                              | None -> raise Exit)
                             fs)
                   with Exit -> None)
                | _ -> None
              in
              match ctors with
              | [(_, ftys)] when record_field_names <> None ->
                let names = Option.get record_field_names in
                List.concat
                  (List.mapi
                     (fun k fty ->
                       let inst = subst_targs args fty in
                       if not (contains_self inst) then []
                       else
                         let fe =
                           E.Access
                             (Dot, x, Id.of_string_soft (List.nth names k))
                         in
                         if field_is_ptr g fty
                         then harvest_ptr (fuel - 1) inst fe
                         else harvest_val (fuel - 1) inst fe)
                     ftys)
              | [(j, ftys)] when Base.Table.is_flat_inductive g ->
                (* Single-constructor "flat" inductives and records are laid
                   out as a plain struct: no variant, direct member access. *)
                let cname_str =
                  ctor_struct_name_of_ref ~fallback_idx:0 (ctor_ref j)
                in
                field_stmts cname_str (fun f -> E.Access (Dot, x, f)) ftys
              | _ ->
                List.concat_map
                  (fun (j, ftys) ->
                    let cref = ctor_ref j in
                    let cname_str =
                      ctor_struct_name_of_ref ~fallback_idx:(j - 1) cref
                    in
                    let av = Id.of_string (fresh_hv "_ha") in
                    let inner =
                      field_stmts cname_str (fun f ->
                        E.Access (Arrow, E.Local av, f) )
                        ftys
                    in
                    if inner = [] then []
                    else
                      [S.If_declaration {name = av; type_ = T.Pointer T.Auto; init = E.Variant_get_if (
                           T.Member (g_cpp, Id.of_string_soft cname_str),
                           E.Unary (Address_of, dot0 x "v_mut")); then_ = inner; else_ = []}])
                  ctors
            in
            if not self_recursive then body_for None e
            else begin
              let wl = fresh_hv "_hw" in
              let wl_id = Id.of_string wl in
              let pv = Id.of_string (wl ^ "p")
              and ev = Id.of_string (wl ^ "e") in
              let wl_ty =
                T.External
                  (Cpp_ir.Crane_rt.small_vector, [T.Shared_pointer (outer_core g_ty)])
              in
              let push fe =
                [S.Expression (E.Access_call (Dot, 
                   E.Local wl_id, Id.of_string "push_back", [E.Move fe]))]
              in
              let on_spine = Some push in
              [S.Declare (wl_id, wl_ty, None)]
              @ body_for on_spine e
              @ [S.While (
                   E.Unary (Not, dot0 (E.Local wl_id) "empty"),
                   [ Cpp_ir.Typed.bind_deduced pv (E.Move (dot0 (E.Local wl_id) "back"));
                     S.Expression (dot0 (E.Local wl_id) "pop_back");
                     S.If {condition = E.Binary (Or, E.Unary (Not, E.Local pv),
                         E.Binary (Not_equal, dot0 (E.Local pv) "use_count",
                           E.Literal (Int 1))); then_ = [S.Continue]; else_ = []} ]
                   @ unique_fence
                   @
                     [S.Bind_variable
                       (ev, S.Binding.Declare (T.Reference (Lvalue, T.Auto), None), E.Dereference (E.Local pv))]
                   @ body_for on_spine (E.Local ev))]
            end
          in
          (* Drain statements for a nested-mediator field, or [None] if the
             shape is one the harvester does not handle. *)
          let harvest_field field_id core_ty =
            try
              let fe = E.Access (Arrow, E.Local _alt_id, field_id) in
              match harvest_ptr harvest_fuel core_ty fe with
              | [] -> None
              | stmts -> Some stmts
            with Harvest_bail | Not_found -> None
          in
          (* Build drain statements for classified fields.  [Direct] fields
             move onto the worklist where this node owns them alone.
             [Wrapper] fields move the [Self]s of a uniquely-owned wrapper
             cell.  [List g] fields walk the list: a custom mapping (e.g.
             std::deque) through its [Drain] template or a range-for, a
             list-shaped inductive along its cons spine.  [Stmts] are the
             harvester's own statements. *)
          let mk_classified_field_stmts classified_fields =
            List.concat_map (fun (field_id, cls) ->
              let fe = E.Access (Arrow, E.Local _alt_id, field_id) in
              match cls with
              | `Stmts stmts -> stmts
              | `Direct ->
                (* Only a child this node owns alone would be freed with it;
                   any other is a decrement, done by the member's own
                   destructor, and never touches the worklist. *)
                [S.If {condition = E.Binary (And, fe, is_sole fe); then_ = [S.Expression (E.Access_call (Dot, 
                     E.Local _stack_id,
                     Id.of_string "push_back",
                     [E.Move fe]))]; else_ = []}]
              | `Wrapper wfields ->
                (* Reach through a uniquely-owned wrapper cell and move each
                   nested [Self] onto the worklist, then drop the cell. *)
                sole_owner fe
                  (List.map
                     (fun wf -> push_self_stmt (E.Access (Arrow, fe, wf)))
                     wfields
                   @ [S.Expression (dot0 fe "reset")])
              | `List list_g ->
                (* This iterative drain stands in for the naive recursive
                   destructor, so cleanup of a deep deque-backed recursive
                   value does not overflow the call stack (the primary CWE-674
                   mitigation;
                   regression: tests/regression/deque_deep_tree_stackoverflow).
                   Residual tradeoff (CWE-400): the drain heap-allocates one
                   [make_shared] wrapper per element, so under extreme memory
                   pressure an allocation inside this (noexcept) destructor can
                   still terminate the process.  Eliminating that would require
                   an allocation-free intrusive worklist -- a larger redesign
                   deferred here; bounded call-stack depth is the property that
                   matters for the adversarial-depth attack. *)
                if Base.Table.is_custom list_g then
                  (* A [Drain "..."] clause on the custom container mapping spells
                     out how to iteratively yield children -- required for bare
                     value-type containers (deque, immer::flex_vector) that have
                     no [use_count]/[reset]. Without it we fall back to assuming a
                     smart-pointer-wrapped container. *)
                  begin match Base.Table.find_custom_drain_opt list_g with
                  | Some tmpl ->
                    expand_drain_template
                      ~scrut:(Id.to_string _alt_id ^ "->"
                              ^ Id.to_string field_id)
                      ~self:(q_destr self_ty) tmpl
                  | None ->
                    let elem = Id.of_string "_elem" in
                    sole_owner fe
                      [ S.For_range (elem, E.Dereference fe,
                          [push_self_stmt (E.Local elem)]);
                        S.Expression (dot0 fe "reset") ]
                  end
                else
                  let ls = outer_ty (T.Entity_application (list_g, [self_ty], [])) in
                  let (_nil_s, cons_s) = list_ctor_struct_names list_g in
                  let cons_id = Id.of_string_soft cons_s in
                  let elem_field =
                    Base.Common.lookup_ctor_field_name ~owner:list_g cons_s 0
                  in
                  let tail_field =
                    Base.Common.lookup_ctor_field_name ~owner:list_g cons_s 1
                  in
                  let lp = Id.of_string "_lp" and lc = Id.of_string "_lc" in
                  let tail = E.Access (Dot, E.Local lc, tail_field) in
                  (* Walk the cons spine, moving each element onto the
                     worklist.  Ownership must be re-established at every cell,
                     not just the head: list cells share their tails through
                     [shared_ptr], so a suffix reachable from here may still be
                     owned by a live value.  Moving out of such a cell would gut
                     a list someone else is holding, so stop the walk as soon as
                     a tail is not uniquely owned -- the remaining cells then
                     die with their real owner. *)
                  sole_owner fe
                    [ Cpp_ir.Typed.bind_deduced lp (dot0 fe "get");
                      S.While (
                        B.call
                          (E.Holds_alternative (T.Member (ls, cons_id)))
                          [arrow0 (E.Local lp) "v"],
                        [ S.Bind_variable (lc, S.Binding.Declare (T.Reference (Lvalue, T.Auto), None),
                            E.Variant_get (T.Member (ls, cons_id),
                              Some (arrow0 (E.Local lp) "v_mut")));
                          push_self_stmt
                            (E.Access (Dot, E.Local lc, elem_field));
                          S.If {condition = E.Binary (And, tail,
                              E.Binary (Equal, dot0 tail "use_count", E.Literal (Int 1)));
                               (* The fence follows the [use_count] test rather than
                                  preceding it -- see [unique_fence]. *)
                               then_ =
                            unique_fence
                            @ [S.Bind_variable (lp, S.Binding.Existing, dot0 tail "get")]; else_ = [S.Break]} ]);
                      S.Expression (dot0 fe "reset") ]
              | _ -> []) classified_fields
          in
          (* For each constructor, classify recursive fields and build an
             [If_declaration] that uses [get_if] to test the variant alternative
             and drain recursive fields onto the stack.  Returns [Some stmt]
             for constructors with recursive fields, [None] otherwise.

             [parent_ty]    type to qualify the constructor in [get_if]
             [ctor_opt]     [Some ctor_id] for qualified access
                            ([typename Parent::Ctor]), [None] for bare
             [variant_var]  identifier of the variant to test *)
          let mk_ctor_drain parent_ty ctor_opt variant_var i tys_list cnames_arr =
            let classified_fields =
              List.filter_map
                (fun (j, ty) ->
                  let cls = classify_core_self_ref ty in
                  let is_mutual = is_mutual_ref ty in
                  if cls <> `None || is_mutual then
                    let cname_str =
                      ctor_struct_name_of_ref ~fallback_idx:i cnames_arr.(i)
                    in
                    let field_id =
                      Base.Common.lookup_ctor_field_name ~owner:cnames_arr.(i)
                        cname_str j
                    in
                    let effective_cls =
                      if is_mutual then `Direct else cls
                    in
                    match effective_cls with
                    | `Direct -> Some (field_id, `Direct)
                    (* A container whose elements are boxed holds the field
                       by value, not behind the pointer the fallback walk
                       takes apart, and a box gives its element out only to
                       read: with no [Drain] to say otherwise, the container
                       frees its children itself. *)
                    | `List g
                      when Base.Table.is_custom g
                           && Base.Table.find_custom_drain_opt g = None
                           && Base.Table.find_boxed_wrapper_opt g <> None ->
                      None
                    | `List g -> Some (field_id, `List g)
                    | `Wrapper fs -> Some (field_id, `Wrapper fs)
                    | `Nested core_ty ->
                      Option.map
                        (fun stmts -> (field_id, `Stmts stmts))
                        (harvest_field field_id core_ty)
                    | _ -> None
                  else None)
                (List.mapi (fun j ty -> (j, ty)) tys_list)
            in
            match classified_fields with
            | [] -> None
            | _ ->
              let ctor_id =
                ctor_struct_id_of_ref ~fallback_idx:i cnames_arr.(i)
              in
              let ctor_arg = match ctor_opt with
                | None -> T.Named (ctor_id, [])
                | Some _ -> T.Member (parent_ty, ctor_id)
              in
              Some (S.If_declaration {name = _alt_id; type_ = T.Pointer T.Auto; init = E.Variant_get_if (ctor_arg,
                  E.Unary (Address_of, E.Local variant_var));
                    then_ = mk_classified_field_stmts classified_fields; else_ = []})
          in
          let drain_stmts =
            Array.to_list
              (Array.mapi
                 (fun i tys_list ->
                   mk_ctor_drain self_ty None _v_id i tys_list cnames)
                 tys)
            |> List.filter_map Fun.id
          in
          (* Each constructor holds at most one [Self] directly, and nothing
             else recursive: [Positive], [List], [Nat].  Destruction is a walk
             down one chain, with no worklist: take the child if this node
             owns it alone, let the node go, repeat.  A shared child is only
             a decrement and ends the walk. *)
          let linear_fields =
            let per_ctor =
              Array.to_list
                (Array.mapi
                   (fun i tys_list ->
                     let rec_fields =
                       List.filter_map
                         (fun (j, ty) ->
                           match classify_core_self_ref ty, is_mutual_ref ty with
                           | `None, false -> None
                           | `Direct, false ->
                             let cname_str =
                               ctor_struct_name_of_ref ~fallback_idx:i cnames.(i)
                             in
                             Some
                               (Some
                                  ( ctor_struct_id_of_ref ~fallback_idx:i cnames.(i),
                                    Base.Common.lookup_ctor_field_name ~owner:cnames.(i)
                                      cname_str j ))
                           | _ -> Some None )
                         (List.mapi (fun j ty -> (j, ty)) tys_list)
                     in
                     match rec_fields with
                     | [] -> Some []
                     | [Some f] -> Some [f]
                     | _ -> None )
                   tys)
            in
            if List.for_all Option.has_some per_ctor then
              Some (List.concat_map Option.get per_ctor)
            else None
          in
          match drain_stmts, linear_fields with
          | [], _ -> []
          | _, Some ((_ :: _) as fields) when not has_mutual ->
            let ptr_ty = T.Shared_pointer self_ty in
            let next_id = Id.of_string "_next" in
            let take (ctor_id, field_id) =
              let fe = E.Access (Arrow, E.Local _alt_id, field_id) in
              S.If_declaration {name = _alt_id;
                                type_ = T.Pointer T.Auto;
                                init = E.Variant_get_if (T.Named (ctor_id, []), E.Unary (Address_of, E.Local _v_id));
                                then_ = [ S.If {condition = E.Binary (And, fe, is_sole fe);
                                                then_ = unique_fence @ [S.Return (Some (E.Move fe))];
                                                else_ = []} ];
                                else_ = []}
            in
            let next_lambda =
              lambda
                [(T.Reference (Lvalue, variant_t_ty), Some _v_id)]
                (Some ptr_ty)
                (List.map take fields @ [S.Return (Some (E.Literal Null_pointer))])
                ~capture:Runs_in_place
            in
            let body =
              [ Cpp_ir.Typed.bind_deduced next_id (next_lambda);
                Cpp_ir.Typed.bind (_cur_id) (ptr_ty) (B.call (E.Local next_id) [B.call (E.Local (Id.of_string "v_mut")) []]);
                S.While (E.Local _cur_id,
                  [ S.Bind_variable (_cur_id, S.Binding.Existing,
                      B.call (E.Local next_id)
                        [E.Access_call (Arrow, E.Local _cur_id, Id.of_string "v_mut", [])]) ]) ]
            in
            [(iterative_teardown body, V.Public, Sec.Manipulators)]
          | _ when not has_mutual ->
            (* Self-recursive only: stack holds shared_ptr<Self> directly *)
            let stack_elem_ty = T.Shared_pointer self_ty in
            let stack_ty =
              T.External (Cpp_ir.Crane_rt.small_vector, [stack_elem_ty])
            in
            let _drain_id = Id.of_string "_drain" in
            let drain_lambda =
              lambda
                [(T.Reference (Lvalue, variant_t_ty), Some _v_id)]
                None drain_stmts ~capture:Runs_in_place
            in
            (* Most destroyed values own none of their children alone: they
               are temporaries that were moved from, or nodes whose children
               are shared with a newer version of the structure.  For a
               constructor whose recursive fields are all direct, such a value
               would push nothing onto the worklist, so it returns before the
               worklist is set up.  Constructors with other recursive fields
               always take the general path. *)
            let early_returns =
              Array.to_list
                (Array.mapi
                   (fun i tys_list ->
                     let fields =
                       List.filter_map
                         (fun (j, ty) ->
                           match classify_core_self_ref ty, is_mutual_ref ty with
                           | `None, false -> None
                           | `Direct, false ->
                             let cname_str =
                               ctor_struct_name_of_ref ~fallback_idx:i cnames.(i)
                             in
                             Some
                               (Some
                                  (Base.Common.lookup_ctor_field_name ~owner:cnames.(i)
                                     cname_str j))
                           | _ -> Some None)
                         (List.mapi (fun j ty -> (j, ty)) tys_list)
                     in
                     if not (List.for_all Option.has_some fields) then None
                     else
                       let owns_one =
                         List.fold_left
                           (fun acc f ->
                             let fe =
                               E.Access (Arrow, E.Local _alt_id, Option.get f)
                             in
                             let owned = E.Binary (And, fe, is_sole fe) in
                             match acc with
                             | None -> Some owned
                             | Some e -> Some (E.Binary (Or, e, owned)))
                           None fields
                       in
                       let ctor_id =
                         ctor_struct_id_of_ref ~fallback_idx:i cnames.(i)
                       in
                       let v_mut = B.call (E.Local (Id.of_string "v_mut")) [] in
                       match owns_one with
                       | None ->
                         Some
                           (S.If {condition = B.call
                                  (E.Holds_alternative (T.Named (ctor_id, [])))
                                  [v_mut]; then_ = [S.Return None]; else_ = []})
                       | Some e ->
                         Some
                           (S.If_declaration {name = _alt_id; type_ = T.Pointer T.Auto; init = E.Variant_get_if
                                  (T.Named (ctor_id, []), E.Unary (Address_of, v_mut));
                                    then_ =
                                      [S.If {condition = E.Unary (Not, e); then_ = [S.Return None]; else_ = []}];
                                        else_ = []}))
                   tys)
              |> List.filter_map Fun.id
            in
            let only_direct_edges =
              Array.for_all (List.for_all (fun ty ->
                match classify_core_self_ref ty with
                | `None | `Direct -> true
                | _ -> false)) tys
            in
            let setup, drain_root =
              let root = B.call (E.Local (Id.of_string "v_mut")) [] in
              if not only_direct_edges then
                (early_returns @ [Cpp_ir.Typed.bind _stack_id stack_ty (E.Braced [])],
                 [S.Expression (B.call (E.Local _drain_id) [root])])
              else
                (* The root scan already tests each child for sole ownership.
                   Only create the worklist when one of those tests succeeds.
                   Descendants use the ordinary worklist after it exists. *)
                let pending = Id.of_string "_pending" in
                let pending_expr = E.Local pending in
                let storage = T.External (Unit_plan.Cpp_state.std_namespace () ^ "::optional", [stack_ty]) in
                let rec expr (e : Cpp_ir.Lowered.Expr.t) =
                  match e with
                  | E.Local id when Id.equal id _stack_id ->
                    E.Conditional (pending_expr, E.Dereference pending_expr,
                      E.Access_call (Dot, pending_expr, Id.of_string "emplace", []))
                  | e -> Cpp_ir.Map.expr (mapper ()) e
                and stmt s = Cpp_ir.Map.stmt (mapper ()) s
                and mapper () = Cpp_ir.Map.make ~expr ~stmt ~type_:Fun.id () in
                ([S.Declare_value_initialized (pending, storage);
                  S.Bind_variable (_v_id, S.Binding.Declare (T.Reference (Lvalue, variant_t_ty), None), root)]
                 @ List.map stmt drain_stmts
                 @ [S.If {condition = E.Unary (Not, pending_expr); then_ = [S.Return None]; else_ = []};
                    S.Bind_variable (_stack_id, S.Binding.Declare (T.Reference (Lvalue, stack_ty), None),
                      E.Dereference pending_expr)],
                 [])
            in
            let body =
              setup @
              [ Cpp_ir.Typed.bind_deduced _drain_id drain_lambda]
              @ drain_root @
              [S.While (
                  E.Unary (Not,
                    E.Access_call (Dot, E.Local _stack_id,
                      Id.of_string "empty", [])),
                  [ Cpp_ir.Typed.bind_deduced _cur_id (E.Move (E.Access_call (Dot, E.Local _stack_id,
                        Id.of_string "back", [])));
                    S.Expression (E.Access_call (Dot, E.Local _stack_id,
                      Id.of_string "pop_back", []));
                    S.If {condition = E.Binary (Equal,
                        E.Access_call (Dot, E.Local _cur_id,
                          Id.of_string "use_count", []),
                        E.Literal (Int 1)); then_ = unique_fence
                      @ [S.Expression (B.call (E.Local _drain_id)
                        [E.Access_call (Arrow, E.Local _cur_id,
                          Id.of_string "v_mut", [])])]; else_ = []}
                  ])
              ]
            in
            [(iterative_teardown body, V.Public, Sec.Manipulators)]
          | _, _ ->
            let direct_fields constructors =
              Array.for_all (List.for_all (fun ty ->
                match classify_core_self_ref ty with
                | `None | `Direct -> true
                | _ -> false)) constructors
            in
            (* All pushes in this case move direct pointers to the current
               family or one of its partners. Nested drains can enqueue
               values through backend-specific adapters, so keep those erased. *)
            let typed_worklist =
              List.length mutual_partners <= 3
              && direct_fields tys
              && List.for_all (fun (pname, _, constructors, _) ->
                   not (Base.Table.is_shared_variant pname) && direct_fields constructors)
                   mutual_partners
            in
            let handle_types =
              T.Shared_pointer self_ty ::
              List.map (fun (pname, _, _, _) ->
                T.Shared_pointer (T.Entity_application (pname, ty_vars, []))) mutual_partners
            in
            let pending =
              if typed_worklist then T.Variant (Inline, handle_types) else T.Any
            in
            let stack_ty = T.External (Cpp_ir.Crane_rt.small_vector, [pending]) in
            let get_handle ty =
              let pointer = T.Shared_pointer ty in
              let entry = E.Unary (Address_of, E.Local _cur_id) in
              if typed_worklist then E.Variant_get_if (pointer, entry)
              else Coerce.unbox pointer entry
            in
            let _drain_self_id = Id.of_string "_drain_self" in
            let drain_self_lambda =
              lambda
                [(T.Reference (Lvalue, variant_t_ty), Some _v_id)]
                None drain_stmts ~capture:Runs_in_place
            in
            (* Build the per-partner drain logic used inside the while loop.
               For each partner type, generates an [If_declaration] that selects
               its handle from the stack entry, then drains
               the partner's recursive fields into the shared stack. *)
            let gen_partner_branch (pname, pcnames, ptys, _) =
              let partner_ty = T.Entity_application (pname, ty_vars, []) in
              let partner_drains =
                Array.to_list
                  (Array.mapi
                     (fun pi ptys_list ->
                       mk_ctor_drain partner_ty (Some ()) _pv_id
                         pi ptys_list pcnames)
                     ptys)
                |> List.filter_map Fun.id
              in
              (partner_ty, partner_drains)
            in
            let partner_branches =
              List.map gen_partner_branch mutual_partners
            in
            (* Dispatch on the pending handle. The self branch calls the shared
               drain helper, while the partner branches drain inline. *)
            let deref_sp = E.Dereference (E.Local _sp_id) in
            let sp_alive_and_unique =
              E.Binary (And, deref_sp,
                E.Binary (Equal,
                  E.Access_call (Dot, deref_sp,
                    Id.of_string "use_count", []),
                  E.Literal (Int 1)))
            in
            let self_branch_body =
              [S.If {condition = sp_alive_and_unique; then_ = unique_fence
                @ [S.Expression (B.call (E.Local _drain_self_id)
                  [E.Access_call (Arrow, deref_sp,
                    Id.of_string "v_mut", [])])]; else_ = []}]
            in
            let rec build_if_chain branches =
              match branches with
              | [] -> []
              | (partner_ty, partner_drains) :: rest ->
                let inner = build_if_chain rest in
                let partner_body =
                  [S.If
                    {condition = sp_alive_and_unique;
                      then_ = S.Bind_variable (_pv_id, S.Binding.Declare (T.Reference (Lvalue, T.Auto), None),
                      E.Access_call (Arrow, deref_sp,
                        Id.of_string "v_mut", []))
                    :: partner_drains; else_ = []}]
                in
                [S.If_declaration
                  {name = _sp_id; type_ = T.Pointer T.Auto; init = get_handle partner_ty; then_ = partner_body; else_ = inner}]
            in
            let loop_body_stmts =
              [S.If_declaration
                {name = _sp_id; type_ = T.Pointer T.Auto; init = get_handle self_ty; then_ = self_branch_body;
                    else_ = build_if_chain partner_branches}]
            in
            let body =
              [ Cpp_ir.Typed.bind (_stack_id) (stack_ty) (E.Braced []);
                Cpp_ir.Typed.bind_deduced _drain_self_id (drain_self_lambda);
                S.Expression (B.call (E.Local _drain_self_id)
                  [B.call (E.Local (Id.of_string "v_mut")) []]);
                S.While (
                  E.Unary (Not,
                    E.Access_call (Dot, E.Local _stack_id,
                      Id.of_string "empty", [])),
                  Cpp_ir.Typed.bind_deduced _cur_id (E.Move (E.Access_call (Dot, E.Local _stack_id,
                      Id.of_string "back", [])))
                  :: S.Expression (E.Access_call (Dot, E.Local _stack_id,
                       Id.of_string "pop_back", []))
                  :: loop_body_stmts)
              ]
            in
            [(iterative_teardown body, V.Public, Sec.Manipulators)]
      in

      (* For coinductive types, add public constructor accepting
         std::function<variant_t()> (public so make_shared can access it) *)
      let lazy_ctor =
        if is_coinductive then
          let param_name = Id.of_string "_thunk" in
          let param_ty = T.Function ([], variant_alias_ty) in
          let init_expr =
            B.call
              (E.Local
                 (Id.of_string_soft
                    (Cpp_ir.Crane_rt.lazy_ ^ "<" ^ variant_alias_name ^ ">") ))
              [E.Move (E.Local param_name)]
          in
          let init_list = [(vmn_id, init_expr)] in
          [
            constructor [(param_name, param_ty)] init_list;
          ]
        else
          []
      in

      (* 5. Static factory methods.  Each constructor gets one factory
         method as a direct static member of the struct, returning by value.

         Factory names are the lowercase of the constructor struct name
         (e.g., Cons → cons).  If this collides with a C++ keyword, the
         type's own name or a type its module declares, the factory falls
         back to PascalCase with trailing underscore (e.g., Char → Char_).
         See {!Naming.factory_name_of_ctor}.

         Move semantics: parameters use the "sink parameter" idiom (passed by
         value, std::move'd into the struct initializer unless trivially
         copyable).  Non-coinductive fields stored behind a pointer take the
         inner type by value and are allocated internally (make_shared, or
         the arena-aware factory); a coinductive's take the value type by
         [const &]. *)
      let mk_factory_methods ret_ty build i tys_list =
        let c = cnames.(i) in
        let cname = ctor_struct_name_of_ref ~fallback_idx:i c in
        let fname = Naming.factory_name_of_ctor ~fallback_idx:i c in
        let factory_name = Id.of_string fname in
        (* Convert Core types both as public API types and constructor storage
           types.  Public APIs remain value-shaped (empty ns); storage uses
           [name] in ns so non-coinductive recursive occurrences are
           [shared_ptr]-wrapped. *)
        let cpp_tys =
          List.mapi
            (fun j ty ->
              (* The field as the struct declares it. *)
              let storage_ty = compute_field_cpp_ty ty in
              let api_ty =
                Types.cpp_ir_of_core_type cx
                  (empty_env ())
                  vars
                  ty
              in
              let api_ty : Cpp_ir.Lowered.Type.t =
                if vars = [] then
                  match api_ty with
                  | Shared_pointer _ ->
                    tvar_erase_type api_ty
                  | _ when has_unnamed_tvar api_ty -> Any
                  | _ -> api_ty
                else api_ty
              in
              (j, storage_ty, api_ty) )
            tys_list
        in
        (* Derive factory parameter name from the registered field name.
           Factory params use the bare binder name (e.g. [left]) rather than
           the prefixed field name (e.g. [d_left]), since they are function
           parameters, not struct members.  Falls back to the full field id
           if stripping the [d_] prefix fails. *)
        let param_name_of j =
          let field_id = lookup_ctor_field_name ~owner:name cname j in
          let s = Id.to_string field_id in
          if String.length s > 2 && s.[0] = 'd' && s.[1] = '_' then
            Id.of_string (String.sub s 2 (String.length s - 2))
          else field_id
        in
        (* For owned recursive fields in value-type inductives, factory
           params take the inner value by value (sink parameter) so callers
           can move in.  A coinductive's pointer fields take the value type
           by const reference. *)
        let params =
          List.map
            (fun (j, storage_ty, api_ty) ->
              let param_ty =
                match (storage_ty : Cpp_ir.Lowered.Type.t) with
                | Shared_pointer _ ->
                  if is_coinductive then T.Reference (Lvalue, T.Const api_ty)
                  else api_ty
                | _ -> api_ty
              in
              (param_name_of j, param_ty) )
            cpp_tys
        in
        (* A conversion between the parameter and its field reads the
           parameter for the last time, and takes it by move where it reads
           it once, outside any closure. *)
        let sink_converted api_ty (var : Cpp_ir.Lowered.Expr.t) (e : Cpp_ir.Lowered.Expr.t) =
          (* [on_expr] and [on_stmts] folded over what {!Cpp_ir.Subterms}
             visits, in its order. *)
          let fold visit ~on_expr ~on_stmts acc t =
            let acc = ref acc in
            visit ~expr:(fun e -> acc := on_expr !acc e) ~stmts:(fun ss -> acc := on_stmts !acc ss) t;
            !acc
          in
          (* The parameter's reads in [e], each in a closure or a statement
             counting as two. *)
          let rec reads ~weight n (e : Cpp_ir.Lowered.Expr.t) =
            match e with
            | Local _ when e = var -> n + weight
            | Lambda _ -> fold Cpp_ir.Subterms.expr ~on_expr:(reads ~weight:2) ~on_stmts:(stmt_reads ~weight:2) n e
            | _ -> fold Cpp_ir.Subterms.expr ~on_expr:(reads ~weight) ~on_stmts:(stmt_reads ~weight:2) n e
          and stmt_reads ~weight n ss =
            List.fold_left
              (fun n s -> fold Cpp_ir.Subterms.stmt ~on_expr:(reads ~weight) ~on_stmts:(stmt_reads ~weight) n s)
              n ss
          in
          if is_trivially_copyable_type api_ty || reads ~weight:1 0 e <> 1 then e
          else
            let rec moved (e : Cpp_ir.Lowered.Expr.t) : Cpp_ir.Lowered.Expr.t =
              match e with
              | Local _ when e = var -> Move var
              | _ -> Cpp_ir.Map.expr (Cpp_ir.Map.make ~expr:moved ~stmt:Fun.id ~type_:Fun.id ()) e
            in
            moved e
        in
        (* The argument each field is built from.  A conversion is a
           translation result, converted where the argument takes it. *)
        let ctor_args =
          List.map
            (fun (j, storage_ty, api_ty) : Cpp_ir.Lowered.Expr.t ->
              let var : Cpp_ir.Lowered.Expr.t = E.Local (param_name_of j) in
              let local : Cpp_ir.Lowered.Expr.t = E.Local (param_name_of j) in
              match (storage_ty : Cpp_ir.Lowered.Type.t) with
              | Function (storage_args, storage_ret) -> begin
                match (api_ty : Cpp_ir.Lowered.Type.t) with
                | Function (api_args, api_ret) when List.length storage_args = List.length api_args
                  && storage_ty <> api_ty ->
                  let lambda_params =
                    List.mapi
                      (fun k storage_arg ->
                        (storage_arg, Some (Id.of_string ("x" ^ string_of_int k)))
                      )
                      storage_args
                  in
                  let call_args =
                    List.mapi
                      (fun k (_storage_arg, api_arg) ->
                        let arg_var : Cpp_ir.Lowered.Expr.t = Local (Id.of_string ("x" ^ string_of_int k)) in
                        if _storage_arg = api_arg then arg_var
                        else
                          Cpp_passes.Convert.gen_type_conversion_expr ~src_ty:_storage_arg ~dst_ty:api_arg
                            arg_var )
                      (List.combine storage_args api_args)
                  in
                  let call = B.call var call_args in
                  let ret =
                    if storage_ret = api_ret then call
                    else Cpp_passes.Convert.gen_type_conversion_expr ~src_ty:api_ret ~dst_ty:storage_ret call
                  in
                  (* The lambda's result is the storage-side type by
                     construction -- [ret] is the call converted into it.  Say
                     so, rather than leaving a later pass to read it back off
                     the body. *)
                  lambda lambda_params (Some storage_ret)
                    [S.Return (Some ret)] ~capture:Stored
                | _ when storage_ty = api_ty -> E.Move local
                | _ ->
                  sink_converted api_ty var
                    (Cpp_passes.Convert.gen_type_conversion_expr ~src_ty:api_ty ~dst_ty:storage_ty var)
              end
              | Shared_pointer inner ->
                let arg = if is_coinductive then var else E.Move var in
                let converted =
                  if inner = api_ty then arg
                  else Cpp_passes.Convert.gen_type_conversion_expr ~src_ty:api_ty ~dst_ty:inner arg
                in
                (* A single factory call.  For arena-eligible types this is
                   the runtime-arena-aware factory ([Arena_scoped]:
                   crane::rc<T>::make / crane::arena_make_shared), which
                   bump-allocates only when a scope is open and otherwise is
                   exactly make_shared/make_rc; NoArena / coinductive / mutual
                   types keep the plain factory. *)
                if arena_runtime_ok then
                  B.call (E.Allocate (Arena_scoped, inner)) [converted]
                else B.call (E.Allocate (Heap, inner)) [converted]
              | _ when storage_ty = api_ty ->
                if is_trivially_copyable_type api_ty then local
                else E.Move local
              | _ ->
                sink_converted api_ty var
                  (Cpp_passes.Convert.gen_type_conversion_expr ~src_ty:api_ty ~dst_ty:storage_ty var) )
            cpp_tys
        in
        (* A field holding the inductive itself takes a [crane::child_slot]
           ([crane::shared_child_slot] over [std::shared_ptr],
           {!Lowering_state.child_slots}): a value, which it boxes, sharing one
           cell between all values of a constructor without fields, or a
           [crane::child] reference to the cell of a field read out of a
           matched value, which the new node shares.  Rebuilding a path in a
           persistent tree then allocates only the nodes on the path.  Not
           for arena allocation, nor for coinductive or shared-variant types,
           whose cells are made differently. *)
        let child_slots = Lowering_state.child_slots cx in
        let child_field (_, storage_ty, _) ty =
          Option.has_some child_slots && (not is_coinductive) && (not arena_runtime_ok)
          && (not (Base.Table.is_shared_variant name))
          && is_ref_to name vars ty
          && (match (storage_ty : Cpp_ir.Lowered.Type.t) with Shared_pointer _ -> true | _ -> false)
        in
        let fields = List.combine cpp_tys tys_list in
        let primary_params =
          List.map2
            (fun ((_, storage_ty, _) as f, ty) (pname, pty) ->
              match (storage_ty : Cpp_ir.Lowered.Type.t) with
              | Shared_pointer inner when child_field f ty ->
                let slot =
                  match child_slots with
                  | Some Lowering_state.Shared_child_slots -> Cpp_ir.Crane_rt.shared_child_slot
                  | _ -> Cpp_ir.Crane_rt.child_slot
                in
                (pname, T.External (slot, [inner]))
              | _ -> (pname, pty) )
            fields params
        in
        let primary_ctor_args =
          List.map2
            (fun (((j, _, _) as f), ty) arg : Cpp_ir.Lowered.Expr.t ->
              if child_field f ty then
                E.Access_call (Dot, E.Local (param_name_of j), Id.of_string "take", [])
              else arg )
            fields ctor_args
        in
        let body = [S.Return (Some (build i cname primary_ctor_args))] in
        let primary : Cpp_ir.Lowered.phase F.member =
          ( Method
              (static_method ~name:factory_name ~ret:ret_ty ~params:primary_params ~body),
            V.Public,
            Sec.Creators )
        in
        (* Perceus reuse factory (Crane Reuse): a variant [<ctor>__reuse] that
           takes a leading reuse-token parameter [_tok] and, for the first
           field holding the inductive itself, allocates via
           [crane::make_rc_reusing(_tok, ...)] instead of make_shared/arena_make
           -- recycling the token's cell in place when it is uniquely owned.
           The other boxed fields allocate as before.  Only for NonAtomicRc
           (crane::rc carries the reusable control block) and non-coinductive
           constructors with such a field; the caller (a reuse-eligible match
           arm) threads a matched, uniquely-owned recursive child as the
           token. *)
        let token_field =
          List.find_map
            (fun ((j, storage_ty, _), ty) ->
              match ((storage_ty : Cpp_ir.Lowered.Type.t), Base.Core_util.core_resolve ty) with
              | Shared_pointer inner, Core.Type.Global_app {head = r; _}
                when GlobRef.CanOrd.equal r name ->
                Some (j, inner)
              | _ -> None )
            (List.combine cpp_tys tys_list)
        in
        (* A shared variant's reuse factory takes the matched value itself as
           the token: where its block is unique and holds this alternative,
           the new fields are written into it ([shared_variant::try_reuse]);
           otherwise the value is built as [<ctor>] builds it.  The test is
           the factory's, so a match arm needs no path of its own. *)
        let shared_reuse_factory () : Cpp_ir.Lowered.phase F.member list =
          let tok_id = Id.of_string "_tok" and alt_id = Id.of_string "_alt" in
          let reused : Cpp_ir.Lowered.Expr.t =
            E.Access_call
              ( Dot,
                E.Access (Dot, E.Local tok_id, Id.of_string "v_"),
                Id.of_string "try_reuse",
                [E.Move (E.Local alt_id)] )
          in
          let body =
            [ Cpp_ir.Typed.bind_deduced alt_id (E.Local_aggregate {struct_ = Id.of_string cname; type_args = []; values = ctor_args} );
              S.If {condition = reused; then_ = [S.Return (Some (E.Local tok_id))]; else_ = []};
              S.Return (Some (build i cname [E.Move (E.Local alt_id)])) ]
          in
          [ ( Method
                (static_method
                   ~name:(Base.Generated_name.companion (Id.of_string fname) "reuse")
                   ~ret:ret_ty ~params:((tok_id, ret_ty) :: params) ~body),
              V.Public,
              Sec.Creators ) ]
        in
        let reuse_factory : Cpp_ir.Lowered.phase F.member list =
          if Base.Table.reuse_anywhere () && (not is_coinductive) && Base.Table.is_shared_variant name then
            (* A constructor with no fields has no block to write into. *)
            if tys_list = [] then [] else shared_reuse_factory ()
          else
          match token_field with
          | Some (tok_j, rec_inner)
            when Base.Table.reuse_anywhere () && Lowering_state.non_atomic_rc cx && (not is_coinductive)
                 (* A shared variant's slot holds no cell to recycle. *)
                 && not (Base.Table.is_shared_variant name) ->
              let tok_id = Id.of_string "_tok" in
              let reuse_params =
                (tok_id, T.Shared_pointer rec_inner) :: params
              in
              let reuse_ctor_args =
                List.map2
                  (fun (j, _, _) (a : Cpp_ir.Lowered.Expr.t) ->
                    match a with
                    | Call (_, Allocate (Heap, inner), cargs)
                    | Call (_, Allocate (Arena_scoped, inner), cargs)
                      when j = tok_j ->
                      (* make_rc_reusing takes the token first. *)
                      B.call (E.Allocate (Reusing, inner))
                        (E.Move (E.Local tok_id) :: cargs)
                    | other -> other )
                  cpp_tys ctor_args
              in
              let reuse_body = [S.Return (Some (build i cname reuse_ctor_args))] in
              [ ( Method
                    (static_method
                       ~name:(Base.Generated_name.companion (Id.of_string fname) "reuse")
                       ~ret:ret_ty ~params:reuse_params ~body:reuse_body),
                  V.Public,
                  Sec.Creators ) ]
          | _ -> []
        in
        primary :: reuse_factory
      in
      let factory_methods =
        List.flatten
          (Array.to_list
             (Array.mapi
                (mk_factory_methods self_ty
                   (* Build alternative [i] from the factory's arguments, in
                      the parent type's explicit constructor: O{} → Nat(O{}).
                      A coinductive's alternative is built inside its new
                      lazy cell, from the arguments themselves: no move
                      through the alternative, the variant and the cell on
                      the way in.  Use an [Entity] with the inductive ref so
                      the printer emits the correct name (handles both
                      top-level and module-nested inductives).  The type
                      arguments must be spelled out: when the inductive is
                      not merged into its wrapper struct, the name reached
                      through the wrapper ([List::list]) is no longer the
                      injected-class-name, so class template argument
                      deduction is not available. *)
                   (fun i cname args : Cpp_ir.Lowered.Expr.t ->
                     let self = Base.Type_util.global_entity name (List.map B.named_variable vars) in
                     if is_coinductive then
                       B.call self
                         [B.call lazy_cell (E.In_place :: E.In_place_index i :: args)]
                     else
                       B.call self
                         [E.Local_aggregate {struct_ = Id.of_string cname; type_args = []; values = args}] ) )
                tys ) )
      in

      (* A list-shaped inductive's list factory: the value of the elements
         [xs], in the order the constructors are written, built from the
         end of the list without recursion.  Kept only where the unit
         builds a list with it ({!Cpp_passes.Unit_program}). *)
      let list_factory =
        match Core_plan.List_shape.of_inductive name with
        | None -> []
        | Some {nil; cons; tail_first} ->
          let factory c = Id.of_string (Naming.factory_name_of_ctor c) in
          let element_ty =
            List.find_map
              (function
                | (F.Method {name = n; params = [a; b]; _}, _, _) when Id.equal n (factory cons) ->
                  Some (snd (if tail_first then b else a))
                | _ -> None )
              factory_methods
          in
          match element_ty with
          | None -> []
          | Some element_ty ->
            let xs = Id.of_string "xs" and x = Id.of_string "x" and l = Id.of_string "l" in
            let build c args = B.call (E.Type_member (self_ty, factory c)) args in
            let elements : Cpp_ir.Lowered.Expr.t =
              if tail_first then E.Local xs else E.Named_call ("std::views::reverse", [], [E.Local xs])
            in
            let rest : Cpp_ir.Lowered.Expr.t = E.Move (E.Local l) in
            let body =
              [ Cpp_ir.Typed.bind l self_ty (build nil []);
                S.For_range
                  (x, elements, [S.Assign (E.Local l, build cons (if tail_first then [rest; E.Local x] else [E.Local x; rest]))]);
                S.Return (Some (E.Local l)) ]
            in
            [ ( F.Method
                  (static_method ~name:Base.Common.list_factory ~ret:self_ty
                     ~params:[(xs, T.External ("std::initializer_list", [element_ty]))] ~body),
                V.Public,
                Sec.Creators ) ]
      in

      (* For coinductive types, the [lazy_] factory: the value [thunk]
         returns, once it is asked for.  The thunk yields a whole coinductive
         value, so the new cell delegates to that value's cell rather than
         copying its variant out, and the callable goes into the one closure
         block as it is: [F] is the caller's own closure type, not a
         [crane::fn] wrapped around it. *)
      let lazy_factory =
        if is_coinductive then
          let f = Id.of_string "F" in
          let thunk = Id.of_string "thunk" in
          let cell_ty = T.External (Cpp_ir.Crane_rt.lazy_, [variant_alias_ty]) in
          let delegate =
            B.call
              (E.Scope (lazy_cell, Id.of_string "delegate", []))
              [E.Forward (B.named_variable f, E.Local thunk)]
          in
          let body =
            [S.Return (Some (B.call (Base.Type_util.global_entity name (List.map B.named_variable vars)) [delegate]))]
          in
          let m =
            { (static_method ~name:(Id.of_string "lazy_") ~ret:self_ty
                 ~params:[(thunk, T.Reference (Forwarding, B.named_variable f))] ~body)
              with type_params = [(Typename, f)] }
          in
          (* The cell the factory builds a value around. *)
          let cell_ctor =
            let c = Id.of_string "_cell" in
            constructor [(c, cell_ty)] [(vmn_id, E.Move (E.Local c))]
          in
          [cell_ctor; (Method m, V.Public, Sec.Creators)]

        else
          []
      in

      (* No deep-copy constructor: recursive fields, arena-backed or not, are
         ordinary refcounted smart pointers, so the implicit copy is correct
         and O(1) per node.  What remains is the converting constructor from
         another instantiation of the same template. *)
      let value_copy_clone_methods =
          let converting_ctor =
            let all_fields_empty =
              Array.for_all (fun tys_list -> tys_list = []) tys
            in
            (* Arena-backed types are ordinary recursive smart-pointer types,
               so the cross-instantiation converting constructor is generated
               for them exactly as for any other polymorphic type. *)
            if vars = [] || all_fields_empty then []
            else
              let n_vars = List.length vars in
              let u_var_names =
                List.mapi (fun i _ -> Base.Generated_name.member "U" ~of_:n_vars i) vars
              in
              let u_tys =
                List.map B.named_variable u_var_names
              in
              let source_ty = T.Entity_application (name, u_tys, []) in
              let n_ctors = Array.length cnames in
              let other_id = Id.of_string "_other" in
              let vmn_id = Id.of_string variant_member_name in
              (* The inductives of the block whose conversion is split into one
                 node's and its children's: every one with a converting
                 constructor. *)
              let split =
                if is_coinductive then []
                else
                  name
                  :: List.filter_map
                       (fun (pname, _, ptys, _) ->
                         if Array.for_all (fun tys_list -> tys_list = []) ptys then None else Some pname )
                       mutual_partners
              in
              (* The inductive of [split] a field of the types [src] and [dst]
                 holds itself, at the instantiations converted between. *)
              let own_child src dst =
                let at names (t : Cpp_ir.Lowered.Type.t) =
                  let names_variable (t : Cpp_ir.Lowered.Type.t) x =
                    match t with
                    | Variable (Named y | Index (_, Some y)) | Promoted_member y -> Id.equal x y
                    | _ -> false
                  in
                  match t with
                  | Shared_pointer (Entity_application (g, ts, _) | In_namespace (_, Entity_application (g, ts, _)))
                    when List.compare_lengths ts names = 0 && List.for_all2 names_variable ts names ->
                    List.find_opt (GlobRef.CanOrd.equal g) split
                  | _ -> None
                in
                match (at u_var_names src, at vars dst) with
                | Some g, Some g' when GlobRef.CanOrd.equal g g' -> Some g
                | _ -> None
              in
              (* A promoted parameter -- [ptr] in [Dvalue_base<ptr, iptr>],
                 from the instance in scope where the inductive was declared
                 -- leads [vars], and a field of its type is spelled by its own
                 name whatever the names given for the variables.  It is a
                 template parameter here like any other: the variable in its
                 position, [_U0] on the source side. *)
              let promoted_as var_names t =
                let promoted =
                  match name with
                  | GlobRef.IndRef (kn, _) -> Base.Table.ind_promoted_params kn
                  | _ -> []
                in
                let name_at id =
                  let rec find k = function
                    | [] -> None
                    | p :: rest ->
                      if Id.equal p id then List.nth_opt var_names k
                      else find (k + 1) rest
                  in
                  find 0 promoted
                in
                Cpp_ir.Types.map
                  (fun (t : Cpp_ir.Lowered.Type.t) : Cpp_ir.Lowered.Type.t ->
                    match t with
                    | (Variable (Index (_, Some id) | Named id) | Promoted_member id) as t -> (
                      match name_at id with
                      | Some u -> Variable (Named u)
                      | None -> t )
                    | t -> t )
                  t
              in
              (* The fields of [c], the [i]th constructor of [owner], an
                 inductive of the block, taking [tys_list]: each with its
                 storage type in the source and here. *)
              let constructor_fields owner c i tys_list =
                let ctor_struct_name = ctor_struct_name_of_ref ~fallback_idx:i c in
                List.mapi
                  (fun j ty ->
                    let stored var_names =
                      promoted_as var_names
                        (deapply_families owner var_names
                           (constructor_field_storage cx ~name:owner ~is_coinductive var_names ty) )
                    in
                    (lookup_ctor_field_name ~owner:c ctor_struct_name j, stored u_var_names, stored vars) )
                  tys_list
              in
              let gen_branch i tys_list =
                let c = cnames.(i) in
                let cname_id = ctor_struct_id_of_ref ~fallback_idx:i c in
                let field_info = constructor_fields name c i tys_list in
                let converted =
                  List.map
                    (fun (field_id, src_fty, dst_fty) ->
                      if own_child src_fty dst_fty <> None then E.Literal Null_pointer
                      else
                      (* A [crane::field] converts as what it holds: read it
                         unboxed, and the struct's constructor boxes the
                         result again where that pays. *)
                      let src_expr, src_fty, dst_fty =
                        let unboxed : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t option = function
                          | External (f, [t]) when String.equal f Cpp_ir.Crane_rt.field -> Some t
                          | _ -> None
                        in
                        match (unboxed src_fty, unboxed dst_fty) with
                        | Some s, Some d ->
                          ( B.call (E.Runtime Cpp_ir.Crane_rt.Unbox_field) [E.Local field_id],
                            s, d )
                        | _ -> ((E.Local field_id : Cpp_ir.Lowered.Expr.t), src_fty, dst_fty)
                      in
                      (* A translation result, converted where the branch
                         takes it. *)
                      Cpp_passes.Convert.gen_type_conversion_expr

                        (* Every inductive generated into this same scope --
                           the type itself, its mutual siblings, and any other
                           module-local inductive -- is spelled bare here, so
                           it must not be namespace-qualified. *)
                        ~skip:(fun g ->
                          GlobRef.CanOrd.equal g name
                          || Base.Table.same_mutual_block g name
                          || spells_bare cx g)
                        ~src_ty:src_fty ~dst_ty:dst_fty
                        src_expr)
                    field_info
                in
                (cname_id, field_info, converted)
              in
              let branches =
                List.init n_ctors (fun i -> gen_branch i tys.(i))
              in
              (* Each branch returns the source's alternative read at this
                 instantiation; see [init] below. *)
              let make_branch_body cname_id field_info converted =
                match field_info with
                | _ when List.for_all (fun (_, src, dst) -> own_child src dst <> None) field_info -> [S.Return (Some (E.Local_aggregate {struct_ = cname_id; type_args = []; values = converted}))]
                | _ ->
                  (* The alternative is named exactly as the
                     [std::holds_alternative] guard names it. *)
                  [ S.Structured_binding
                      ( Borrowed,
                        List.map (fun (id, _, _) -> id) field_info,
                        E.Variant_get
                          ( T.Member (source_ty, cname_id),
                            Some (E.Access_call (Dot, E.Local other_id, Id.of_string "v", [])) ) );
                    S.Return (Some (E.Local_aggregate {struct_ = cname_id; type_args = []; values = converted})) ]
              in
              let body =
                if n_ctors = 1 then
                  let cname_id, field_info, converted =
                    List.hd branches
                  in
                  make_branch_body cname_id field_info converted
                else
                  (* Build if/else if/else chain *)
                  let other_v =
                    E.Access_call (Dot, E.Local other_id,
                                       Id.of_string "v", [])
                  in
                  let rec build_if_chain = function
                    | [] -> CErrors.anomaly (Pp.str "converting constructor: empty constructor list")
                    | [(cname_id, field_info, converted)] ->
                      (* Last branch: no guard *)
                      make_branch_body cname_id field_info converted
                    | (cname_id, field_info, converted) :: rest ->
                      let guard =
                        B.call
                          (E.Holds_alternative
                             (T.Member (source_ty, cname_id)))
                          [other_v]
                      in
                      let body =
                        make_branch_body cname_id field_info converted
                      in
                      [S.If {condition = guard; then_ = body; else_ = build_if_chain rest}]
                  in
                  build_if_chain branches
              in
              (* The source instantiation is the same template as the
                 destination, so its arguments have the same kinds: a
                 [template <typename> class] parameter cannot be stood in for
                 by a plain [typename]. *)
              let tparams =
                List.mapi
                  (fun i u ->
                    let tt : Cpp_ir.Lowered.phase Cpp_ir.Template.Parameter_kind.t =
                      match List.nth_opt type_params i with
                      | Some (tt, _) -> tt
                      | None -> Typename
                    in
                    (tt, u) )
                  u_var_names
              in
              let ctor_params =
                [(other_id,
                  T.Reference (Lvalue, T.Const source_ty))]
              in
              (* The variant is initialised, not assigned: default-constructing
                 it first needs the first alternative's fields to have a
                 default, and a field that is a tree does not.  A coinductive
                 value converts when it is forced, so the conversion is its
                 thunk, holding a copy of the source. *)
              let convert_variant ~capture =
                lambda [] (Some variant_alias_ty) body ~capture
              in
              let init =
                if is_coinductive then
                  (* Through [converted_from]: a conversion back to the type
                     the source came from is the source's own cell. *)
                  B.call
                    (E.Local
                       (Id.of_string_soft
                          (Cpp_ir.Crane_rt.lazy_ ^ "<" ^ variant_alias_name
                          ^ ">::converted_from") ))
                    [ B.call (E.Access (Dot, E.Local other_id, Id.of_string "lazy_cell")) [];
                      convert_variant ~capture:Stored ]
                else B.call (convert_variant ~capture:Runs_in_place) []
              in
              (* Non-explicit: erased grammar actions produce a [List<std::any>]
                 that must implicitly recover to the concrete-element list at
                 return/assignment sites (e.g. [nt_semty] = [list (string *
                 json_value)]).  An [explicit] converting ctor makes those sites
                 fail with "no viable conversion".  Element recovery is a guarded
                 per-element [any_cast], so allowing the implicit conversion is
                 safe for well-typed extracted code. *)
              let converting ?delegate ?body inits =
                constructor ~tparams ~explicit:false ~from_instantiation:true ?delegate ?body ctor_params inits
              in
              (* The children that are values of the inductive itself, or of
                 another of its block, are converted in a loop, whatever the
                 shape they make, so a deep value cannot overflow the stack:
                 one constructor converts a node and leaves them empty, and
                 the converting constructor fills them in, node by node
                 ([crane::convert_children]). *)
              let children (owner, owner_cnames, owner_tys) =
                List.filter_map Fun.id
                  (List.mapi
                     (fun i tys_list ->
                       let c = owner_cnames.(i) in
                       let own =
                         List.filter_map
                           (fun (f, src, dst) -> Option.map (fun g -> (f, g)) (own_child src dst))
                           (constructor_fields owner c i tys_list)
                       in
                       if own = [] then None else Some (ctor_struct_id_of_ref ~fallback_idx:i c, own) )
                     (Array.to_list owner_tys))
              in
              let own_children = children (name, cnames, tys) in
              let siblings =
                List.filter_map
                  (fun (pname, pcnames, ptys, _) ->
                    if List.exists (GlobRef.CanOrd.equal pname) split then
                      match children (pname, pcnames, ptys) with [] -> None | cs -> Some (pname, cs)
                    else None )
                  mutual_partners
              in
              if own_children = [] && List.length split <= 1 then [converting [(vmn_id, init)]]
              else
                let to_id = Id.of_string "_to" and from_id = Id.of_string "_from" in
                let pending_id = Id.of_string "_pending" and src_id = Id.of_string "_src" in
                let at names g : Cpp_ir.Lowered.Type.t =
                  T.Entity_application (g, List.map B.named_variable names, [])
                in
                let node e = E.Named_call (Cpp_ir.Crane_rt.node_of, [], [e]) in
                (* Fills in the children of a node of [owner], whose
                   constructors holding some are [cs]. *)
                let filler (owner, cs) =
                  let alternative cname_id =
                    if GlobRef.CanOrd.equal owner name then T.Named (cname_id, []) else T.Member (at vars owner, cname_id)
                  in
                  let fill cname_id (field, g) =
                    let source = E.Access (Arrow, E.Local src_id, field) in
                    let slot =
                      E.Access
                        ( Dot,
                          E.Variant_get
                            (alternative cname_id, Some (E.Access_call (Dot, E.Local to_id, Id.of_string "v_mut", []))),
                          field )
                    in
                    S.If
                      { condition = source;
                        then_ =
                          [ S.Assign (slot, B.call (E.Allocate (Heap, at vars g)) [node (E.Dereference source)]);
                            S.Expression (E.Access_call (Dot, E.Local pending_id, Id.of_string "add", [slot; source])) ];
                        else_ = [] }
                  in
                  let fill_children =
                    List.map
                      (fun (cname_id, fields) ->
                        S.If_declaration
                          { name = src_id;
                            type_ = T.Pointer T.Auto;
                            init =
                              E.Variant_get_if
                                ( T.Member (at u_var_names owner, cname_id),
                                  E.Unary (Address_of, E.Access_call (Dot, E.Local from_id, Id.of_string "v", [])) );
                            then_ = List.map (fill cname_id) fields;
                            else_ = [] } )
                      cs
                  in
                  lambda
                    [ (T.Reference (Lvalue, at vars owner), Some to_id);
                      (T.Reference (Lvalue, T.Const (at u_var_names owner)), Some from_id);
                      (T.Reference (Lvalue, T.Auto), Some pending_id) ]
                    None fill_children ~capture:Runs_in_place
                in
                let node_param = Id.of_string "_node" in
                (* Only the inductive itself, or others of its block too. *)
                let convert_children, fillers =
                  if List.length split <= 1 then (Cpp_ir.Crane_rt.convert_children, [filler (name, own_children)])
                  else
                    ( Cpp_ir.Crane_rt.convert_block_children,
                      if own_children = [] then [] else List.map filler ((name, own_children) :: siblings) )
                in
                [ constructor ~tparams ~from_instantiation:true
                    [(node_param, T.External (Cpp_ir.Crane_rt.source_node, [source_ty]))]
                    [ ( vmn_id,
                        B.call
                          (lambda
                             [(T.Reference (Lvalue, T.Const source_ty), Some other_id)]
                             (Some variant_alias_ty) body ~capture:Runs_in_place)
                          [E.Access (Dot, E.Local node_param, Id.of_string "value")] ) ];
                  converting ~delegate:(node (E.Local other_id))
                    ~body:
                      (if fillers = [] then []
                       else
                         [ S.Expression
                             (E.Named_call (convert_children, [], E.Dereference E.This :: E.Local other_id :: fillers)) ])
                    [] ]
          in
          converting_ctor
      in

      (* A coinductive's lazy cell, for the converting constructor of another
         instantiation of the same template: a conversion that returns to the
         type its source was itself converted from reuses the source's cell
         ([crane::lazy::converted_from]) rather than wrapping it again. *)
      let lazy_cell_accessor =
        if not is_coinductive then []
        else
          [ accessor ~no_pure:false "lazy_cell"
              (T.Reference (Lvalue, T.Const (T.External (Cpp_ir.Crane_rt.lazy_, [variant_alias_ty]))))
              [S.Return (Some (E.Local vmn_id))] ]
      in
      (* Add public accessor for v_ to enable pattern matching from outside *)
      let v_accessor =
        if is_coinductive then
          (* For coinductive: const variant_t& v() const { return
             lazy_v_.force(); } *)
          accessor ~no_pure:false "v"
            (T.Reference (Lvalue, T.Const variant_alias_ty))
            [ S.Return
                (Some (B.call (E.Access (Dot, E.Local vmn_id, Id.of_string "force")) [])) ]
        else (* For inductive: const variant_t& v() const { return v_; } *)
          accessor ~no_pure:false "v"
            (T.Reference (Lvalue, T.Const variant_alias_ty))
            [S.Return (Some (E.Local vmn_id))]
      in

      (* Mutable accessor, for in-place reuse of a uniquely-owned value and
         for the iterative destructor's drains.  For non-coinductive types:
         variant_t& v_mut() { return v_; }.  Not generated for coinductive
         types (lazy evaluation complicates reuse). *)
      let v_mut_accessor =
        if is_coinductive then
          []
        else
          [ accessor ~is_const:false ~is_inline:true ~section:Manipulators ~no_pure:true "v_mut"
              (T.Reference (Lvalue, variant_alias_ty))
              [S.Return (Some (E.Local vmn_id))] ]
      in

      (* 6. Generate methods from method candidates using shared helper *)
      let method_fields =
        gen_methods cx name vars method_candidates
      in

      (* Detect if any method contains shared_from_this (i.e., returns 'this').
         If so, the struct needs to inherit from
         std::enable_shared_from_this. *)
      let needs_shared_from_this =
        List.exists
          (fun ((fld : Cpp_ir.Lowered.phase F.t), _vis, _tag) ->
            match fld with
            | Method {body; _} ->
              List.exists stmt_has_shared_from_this body
            | _ -> false )
          method_fields
      in

      (* Categorize user methods: const methods are ACCESSORS, non-const are
         MANIPULATORS *)
      let method_fields =
        List.map
          (fun ((fld : Cpp_ir.Lowered.phase F.t), vis, _tag) ->
            match fld with
            | Method {receiver = Instance {is_const = true; _}; _} ->
              (fld, vis, Sec.Accessors)
            | Method _ -> (fld, vis, Sec.Manipulators)
            | _ -> (fld, vis, Sec.Untagged) )
          method_fields
      in
      (* Split methods into manipulators and accessors *)
      let method_manipulators =
        List.filter (fun (_, _, tag) -> tag = Sec.Manipulators) method_fields
      in
      let method_accessors =
        List.filter (fun (_, _, tag) -> tag <> Sec.Manipulators) method_fields
      in

      (* BDE field ordering: public: constructor structs, variant_using,
         element_using (TYPES)
         private: variant_member (DATA)
         public: default_ctor + public_ctors + converting ctor + lazy_ctor +
         factory methods + lazy_factory (CREATORS),
         destructor + defaulted special members + v_mut + manipulators
         (MANIPULATORS),
         v_accessor + lazy_cell_accessor + const methods (ACCESSORS) *)
      let all_fields =
        constructor_structs
        @ [variant_using]
        @ element_using
        @ [variant_member]
        @ default_ctor
        @ public_ctors
        @ value_copy_clone_methods
        @ lazy_ctor
        @ factory_methods
        @ list_factory
        @ lazy_factory
        @ iterative_destructor
        (* A user-declared destructor (the iterative drain above) suppresses the
           implicit move ctor/assign, which silently turns every [std::move] of
           this value into a refcount-bumping copy.  Re-default all copy/move
           special members so moves stay cheap (and Perceus reuse can observe
           [use_count()==1]).  Emitted whenever we declare a custom destructor,
           for every extraction: the suppression is a property of the *type*,
           so reuse-off code pays the same needless refcount traffic that reuse
           needs eliminated.  Real moves expose code that reads a value after
           moving from it, which a copy fallback would hide: the loop
           lowering therefore never moves from invariant parameters,
           prvalues or borrowed cells. *)
        @ (match iterative_destructor with
           | _ :: _ -> [(F.Defaulted_special_members, V.Public, Sec.Manipulators)]
           | [] -> [])
        @ v_mut_accessor
        @ method_manipulators
        @ [v_accessor]
        @ lazy_cell_accessor
        @ method_accessors
      in

      (* Just the struct itself - no extra namespace wrapper *)
      (Struct
         { ref_ = name;
           fields = all_fields;
           type_params;
           constraint_ = None;
           needs_shared_from_this }
        : Cpp_ir.Lowered.Decl.t)


(** Generate methods for eponymous records: the record's fields are merged
    into its module's struct, and the functions taking the record become
    instance methods of that struct ({!gen_methods} with [~merged:true]).
    @param name the record's [GlobRef] (e.g. the [IndRef] of [CHT])
    @param vars the record's type variables (e.g. [[K; V]] for [CHT<K, V>])
    @param method_candidates
      functions to generate as methods: [(func_ref, body, type, this_pos)] *)
let gen_record_methods cx (name : GlobRef.t) (vars : Id.t list) method_candidates =
  gen_methods cx ~merged:true name vars method_candidates
 
