(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether a binder holds a box, planned from Core.  See
    [representation_plan.mli]. *)

open Util
open Lowering_state
open Base.Type_util
open Core_plan.Query

(* What decided a binder's C++ type, as {!Lowering_state.Binder_origin}
   says for the recorded one: the conversion of its Core type where it is
   bound, or the instantiation a match pinned down for a pattern binder. *)
type origin =
  | Binding
  | Pattern

(* The C++ type a binder in scope is planned to have, if one is: innermost
   first, beside the binder's Core type in {!Core.Lexenv}. *)
type scope = {
  lex : Core.Lexenv.t;
  planned : (Cpp_ir.Lowered.Type.t * origin) option list;
  kinds : Binder_kind.t list;
}

(* Whether a planned type is a box. *)
let boxed cx : (Cpp_ir.Lowered.Type.t * origin) option -> bool = function
  | Some (Obligation Opaque_type, _) | None -> false
  | Some (t, _) -> Types.resolves_to_any_type cx t

(* The type a binder of Core type [ty] is given where it is bound
   ({!Binders.assign_binder_types}): none where the conversion is
   [Obligation Opaque_type], a dummy, or fails. *)
let at_binding cx ty =
  match Types.cpp_of_core cx (Base.Common.empty_env ()) ty with
  | Obligation Opaque_type -> None
  | t when not (is_cpp_dummy_type t) -> Some (t, Binding)
  | _ -> None
  | exception _ -> None

(* [scope] under the binders [ids], innermost first, each planned at the
   conversion of its Core type. *)
let push cx kind ids scope =
  { lex = Core.Lexenv.push (List.map (fun (x, ty) -> {Core.Lexenv.id = Base.Core_util.id_of_binder_name x;
                                                 type_ = ty;
                                                 role = Core.Lexenv.Value}) ids) scope.lex;
    planned = List.map (fun (_, ty) -> at_binding cx ty) ids @ scope.planned;
    kinds = List.map (fun _ -> kind) ids @ scope.kinds }

(* The domains a slot of C++ type [t] declares, where it declares a
   signature ({!Lambda.gen_lambda}). *)
let rec slot_domains cx (t : Cpp_ir.Lowered.Type.t) =
  match t with
  | Non_deduced t | Const t | Reference (Lvalue, t) -> slot_domains cx t
  | Function (doms, _) -> Some doms
  | t -> (
    match Types.unfold_cpp_typedef cx (Base.Common.empty_env ()) t with
    | Function (doms, _) as f when f <> t -> Some doms
    | _ -> None )

(* What a lambda's parameters [ids] (innermost first, over [body]) are read
   at in its body ({!Lambda.gen_lambda}): each emitted one at
   the type it is declared ({!Lambda_params.lambda_param_cpp_type}) and
   then assigned ({!Lambda_params.lambda_param_assigned}) against the
   slot's domains [slot], in source order, where the slot declares a
   signature; one not emitted at the conversion of its Core type. *)
let push_parameters cx ?slot_ty ~ns ~tvars ~reified ~body ids scope =
  let scope = push cx Binder_kind.Parameter ids scope in
  let n = List.length ids in
  let slot = Option.bind slot_ty (slot_domains cx) in
  let emitted i ty =
    Lambda_params.lambda_binder_emitted cx (Base.Common.empty_env ()) ~expected_ty:slot_ty ~body ids i ty
  in
  let emitted_ids = List.filteri (fun i (_, ty) -> emitted i ty) ids in
  let n_emitted = List.length emitted_ids in
  let rank2_carrier =
    if slot = None && List.exists (fun (_, ty) -> Rank2.quantifies_erased_type ty) emitted_ids then
      Some Rank2.carrier_name
    else None
  in
  let declared =
    let k = ref 0 in
    List.mapi
      (fun i (x, ty) ->
        if not (emitted i ty) then at_binding cx ty
        else
          let j = !k in
          incr k;
          let slot_dom = Option.bind slot (fun doms -> List.nth_opt doms (n_emitted - 1 - j)) in
          match
            Lambda_params.lambda_param_cpp_type cx (Base.Common.empty_env ()) ~ns ~tvars ~rank2_carrier ~reified
              ~n_params:n ~body
              ~unused:(not (Base.Core_util.ast_occurs (i + 1) body))
              ~slot_dom
              (Base.Core_util.id_of_binder_name x, ty, false)
          with
          | decl, _, _ -> (
            match
              Binders.strip_param_wrappers
                (Lambda_params.lambda_param_assigned ~slot_dom ty decl)
            with
            | Obligation Opaque_type -> None
            | t when not (is_cpp_dummy_type t) -> Some (t, Binding)
            | _ -> None )
          | exception _ -> at_binding cx ty )
      ids
  in
  {scope with planned = declared @ List.filteri (fun i _ -> i >= n) scope.planned}

(* The type the binder at de Bruijn index [i] is planned to have. *)
let planned scope i = if i >= 1 then Option.flatten (List.nth_opt scope.planned (i - 1)) else None

(* {!Match_types.scrutinee_binder}, with the binder's Core type read in
   [lex]. *)
let rec scrutinee_binder lex = function
  | Core.Expr.Bound_variable {index = i; _} -> Some i
  | Core.Expr.Coerce {value = e; _}
  | Core.Expr.Boxed_value {value = e; _}
  | Core.Expr.Lambda_group_barrier {value = e; _} ->
    scrutinee_binder lex e
  | Core.Expr.Apply {callee = h; _} when not (head_is_callable lex h) -> scrutinee_binder lex h
  | _ -> None

and head_is_callable lex h =
  match scrutinee_binder lex h with
  | Some i -> (
    let rec is_arrow =
      function Core.Type.Meta {contents = Some t} -> is_arrow t | Core.Type.Arrow _ -> true | _ -> false in
    match Core.Lexenv.type_opt lex i with Some t -> is_arrow t | None -> true )
  | None -> true

(* {!Binders.record_binder_type}: a match pins [t] down for a
   binder planned [cur], unless a match already pinned a box there. *)
let pin cx cur (t : Cpp_ir.Lowered.Type.t) =
  match cur with
  | Some (Cpp_ir.Type.Obligation Opaque_type, Pattern) -> Some (t, Pattern)
  | Some (t', Pattern) when Types.resolves_to_any_type cx t' -> cur
  | _ -> Some (t, Pattern)

let scrutinee_pinned scope scrut =
  match Option.bind (scrutinee_binder scope.lex scrut) (fun i -> List.nth_opt scope.planned (i - 1)) with
  | Some (Some (t, Pattern)) -> Some t
  | _ -> None

(* What the branch pins down about each field ({!Match_types.populate_erased_field_env}):
   [planned], in field order, the types the binders are given where they are
   bound. *)
let pinned_fields cx scope ~typ ~scrut cname planned =
  let pins =
    Match_types.pattern_field_pins cx ~scrut_pinned:(scrutinee_pinned scope scrut) ~cname ~typ
      ~env:(Base.Common.empty_env ())
      ~n_fields:(List.length planned) ~non_erased_def_site_field_tys:(Ctor_fields.of_ctor cname).types
  in
  List.map2
    (fun p (stored_as_any, arg) ->
      let p = if stored_as_any then pin cx p Any else p in
      match arg with Some t -> pin cx p t | None -> p )
    planned pins

(* The pattern variables [ids], in field order, of a branch matching [cname]
   in a match over [scrut] generated at [typ] ({!Match.gen_cpp_case}). *)
let pattern_binders cx scope ~typ ~scrut cname ids =
  pinned_fields cx scope ~typ ~scrut cname
    (List.map (fun (_, ty) -> at_binding cx ty) (Match_types.retype_dependent_params typ ids))

(* The same for a custom match annotated [ty] ({!Match.gen_custom_cpp_case}):
   bound at the types {!Match_types.custom_branch_binders} gives them,
   every field a box where the pair is read back as [pair<any, any>], then
   what the branch pins down, then every field a box that is not a list where
   the scrutinee is a boxed custom list. *)
let custom_pattern_binders cx scope ~(cs : Match_types.custom_scrutinee) ~ty ~scrut cname ids =
  let fix_a_fired = cs.Match_types.pair_any_cast in
  let scrut_core_typ =
    match Option.bind (scrutinee_binder scope.lex scrut) (Core.Lexenv.type_opt scope.lex) with
    | Some t when not (core_type_contains_erased t) -> t
    | _ -> ty
  in
  let bound =
    Match_types.custom_branch_binders cx (Base.Common.empty_env ()) ~fix_a_fired ~scrut_core_typ
      ~core_typ:ty cname
      (List.rev_map (fun (x, ty) -> (Base.Core_util.id_of_binder_name x, ty)) ids)
  in
  let planned = List.rev_map (fun (_, ty) -> at_binding cx ty) bound in
  let planned = if fix_a_fired then List.map (fun p -> pin cx p Any) planned else planned in
  let planned = pinned_fields cx scope ~typ:ty ~scrut cname planned in
  let elems_are_any =
    (cs.Match_types.wrapped || cs.Match_types.magic)
    && match ty with Core.Type.Global_app {head = g;
                                           type_arguments = _ :: _; _} -> Base.Type_util.is_custom_list_global g | _ -> false
  in
  if elems_are_any then
    let def_tys = (Ctor_fields.of_ctor cname).types in
    List.mapi
      (fun i p ->
        match List.nth_opt def_tys i with
        | Some (Core.Type.Global_app {head = g; _}) when is_list_global g -> p
        | _ -> pin cx p Any )
      planned
  else planned

(* Whether [a] projects a component out of a pair read from a binder that
   holds a box ({!Application.eta_fun}'s pair-accessor case): the
   pair is recovered as [pair<any, any>], and its components are boxes. *)
let reads_boxed_component cx scope a =
  Match_types.projects_boxed_component cx ~var_type:(Core.Lexenv.type_opt scope.lex) a

let region cx ~ret body =
  let ctx = cx.ctx in
  let outer = ctx.lexical.env_types in
  let found = ref [] in
  let reads = ref [] in
  let promoted_active = ctx.lexical.promoted_var_map <> [] in
  let return = ret in
  let type_vars = ctx.lexical.current_type_vars in
  let ns = ctx.input.method_self_ns in
  let reified = ctx.input.itree_mode = Reified in
  let parameters ?slot_ty ~body ids scope = push_parameters cx ?slot_ty ~ns ~tvars:type_vars ~reified ~body ids scope in
  let is_lambda a = match strip_magic a with Core.Expr.Lambda _ -> true | _ -> false in
  (* A call of a global, perhaps under [let]s, which a reduced call binds
     its arguments by: generated where the enclosing call's position says,
     the [let]s inside the lambda computing it. *)
  let rec is_global_call a =
    match strip_magic a with
    | Core.Expr.Apply {callee = Core.Expr.Global _; _} -> true
    | Core.Expr.Let {body; _} -> is_global_call body
    | _ -> false
  in
  (* A lambda stored in a constructor's field is written against [slot]
     where the constructor's lowering says what it is, otherwise against the
     field's type: its Core type converted. *)
  (* The type a constructor of type [ty] in the position [pos] stores the
     field declared at [ft] at, where the position groups a function type in
     [ty]'s arguments otherwise: the elements of a list a call takes, as the
     call writes them ({!Constructors}). *)
  let field_at_position pos ty ft =
    let env = Base.Common.empty_env () in
    match (Option.map (Types.unfold_cpp_typedef cx env) pos, resolve_meta ty) with
    | Some (Entity_application (g, slots, _)), Core.Type.Global_app {head; type_arguments = tys; _}
      when Names.GlobRef.CanOrd.equal g head && List.compare_lengths slots tys = 0 -> (
      match
        List.map2
          (fun t slot ->
            let local = Types.cpp_of_core cx env t in
            if local <> slot && Types.same_through_aliases cx env local slot then (true, Cpp_ir.Types.regroup_as local slot)
            else (false, local) )
          tys slots
      with
      | args when List.exists fst args ->
        Some (Cpp_ir.Types.substitute (fun j -> if j >= 1 then Option.map snd (List.nth_opt args (j - 1)) else None) (Types.cpp_of_core cx env ft))
      | _ -> None
      | exception e when CErrors.noncritical e -> None )
    | _ -> None
  in
  let is_construct a = match strip_magic a with Core.Expr.Construct {arguments = _ :: _; _} -> true | _ -> false in
  let rec walk_field_lambda ?slot scope field_ty lam =
    let ids, body = Base.Core_util.collect_lams lam in
    let slot_ty =
      match (slot, field_ty) with
      | Some s, _ -> s
      | None, Some t -> ( try Some (Types.cpp_of_core cx (Base.Common.empty_env ()) t) with _ -> None )
      | None, None -> None
    in
    walk (parameters ?slot_ty ~body ids scope) body
  and walk ?pos scope = function
    (* A record projection ({!Match.gen_record_projection}, {!Match.gen_record_match_stmts}:
       after a custom match, before any other) declares its fields at the
       types they are bound at, pinned by nothing: as statements, with a
       dependent parameter's field retyped as erased; in an expression, not
       ([bound_boxed]).  The body is planned at the statement form's. *)
    | Core.Expr.Match {scrutinee_type = ty;
                       scrutinee = scrut;
                       branches = ([|{Core.Match.Branch.binders = ids; body = body; _}|] as branches);
                       occurrence = occ}
      when Core_plan.Match_kind.is_record (Core_plan.Match_kind.classify ty branches) ->
      walk scope scrut;
      let bound = List.map (fun (_, t) -> at_binding cx t) ids in
      let retyped = List.map (fun (_, t) -> at_binding cx t) (Match_types.retype_dependent_params ty ids) in
      List.iteri
        (fun i (r, b) ->
          found :=
            (Core.Binder.Branch (occ, 0), i, {boxed = boxed cx r; bound_boxed = boxed cx b})
            :: !found )
        (List.combine retyped bound);
      let inner = push cx Binder_kind.Pattern (List.rev ids) scope in
      walk {inner with planned = List.rev retyped @ scope.planned} body
    | Core.Expr.Match {scrutinee_type = ty; scrutinee = scrut; branches; occurrence = occ} ->
      walk scope scrut;
      let var_type = Core.Lexenv.type_opt scope.lex in
      let fields =
        if Core_plan.Match_kind.classify ty branches = Core_plan.Match_kind.Custom then
          let cs =
            Match_types.custom_match_scrutinee cx (Base.Common.empty_env ()) ty scrut branches
              ~var_boxed:(fun i _ -> boxed cx (planned scope i)) ~var_type
          in
          custom_pattern_binders cx scope ~cs ~ty ~scrut
        else
          let typ =
            Match_types.match_scrutinee_type cx (Base.Common.empty_env ()) ty scrut branches ~var_type
              ~var_cpp_type:(fun i -> Option.map fst (planned scope i))
          in
          (* As lowering reads it ({!Match.gen_cpp_case_once}). *)
          let typ =
            if reads_boxed_component cx scope scrut then Match_types.boxed_component_match_type typ else typ
          in
          pattern_binders cx scope ~typ ~scrut
      in
      Array.iteri
        (fun bi {Core.Match.Branch.binders = ids; pattern = pat; body = body; _} ->
          let inner = push cx Binder_kind.Pattern (List.rev ids) scope in
          let inner =
            match pat with
            | Core.Pattern.Constructor {constructor = r; _} when ids <> [] ->
              let field_planned = fields r ids in
              List.iteri
                (fun i p ->
                  let bound_boxed =
                    match List.nth_opt ids i with Some (_, t) -> boxed cx (at_binding cx t) | None -> false
                  in
                  found :=
                    (Core.Binder.Branch (occ, bi), i, {boxed = boxed cx p; bound_boxed})
                    :: !found )
                field_planned;
              {inner with planned = List.rev field_planned @ scope.planned}
            | _ -> inner
          in
          walk inner body )
        branches
    (* A lambda a custom constructor stores via [crane_erase_fn] is generated
       rewritten ({!Ctor_args.erased_fn_lambda}): a custom match on its
       parameter reads it boxed.  Decided at the constructor's own drafted
       instantiation, which is lowering's wherever the destination states no
       more than the annotation. *)
    | Core.Expr.Construct {result_type = ty; constructor = r; arguments = args; _} when Base.Table.is_custom r ->
      let env = Base.Common.empty_env () in
      let field_tys =
        match Base.Table.get_ctor_ip_types_opt r with
        | Some ft -> List.filter (fun t -> not (Base.Core_util.is_erased_type t)) ft
        | None -> []
      in
      let temps = Ctor_args.ctor_draft_temps cx env ~promoted_active ~return ty in
      List.iteri
        (fun i e ->
          match strip_magic e with
          | Core.Expr.Lambda _ when Ctor_args.stores_erased_fn cx env r ~field_tys ~temps i e ->
            walk scope (Ctor_args.erased_fn_lambda cx env e)
          | Core.Expr.Lambda _ as lam ->
            (* The slot's own signature where it erased only its domain
               ({!Construction.gen_expr_custom_cons}'s [erased_fn_slot]). *)
            let erased_fn_slot =
              if Ctor_args.ctor_arg_is_passthrough r i
                 || not (Erasure.core_expr_is_function_value cx e)
              then None
              else
                match List.nth_opt field_tys i with
                | Some (Core.Type.Variable {variable = j; _}) -> (
                  match Option.map tvar_erase_type (List.nth_opt temps (j - 1)) with
                  | Some t when partially_erased_fun_ty t -> Some t
                  | _ -> None )
                | _ -> None
            in
            let slot =
              match Option.bind (List.nth_opt field_tys i) (field_at_position pos ty) with
              | Some _ as grouped -> grouped
              | None -> erased_fn_slot
            in
            walk_field_lambda ?slot:(Option.map (fun t -> Some t) slot) scope (List.nth_opt field_tys i) lam
          | _ -> walk ?pos:(Option.bind (List.nth_opt field_tys i) (field_at_position pos ty)) scope e )
        args
    (* A record's field is written against the field's type at the record's
       arguments only where that type returns a function
       ({!Construction.gen_construction}'s [expected_for_field]). *)
    | Core.Expr.Construct {result_type = ty;
                           constructor = r;
                           arguments = args; _} when List.exists is_lambda args
                             && Base.Table.record_fields_of_type ty <> [] ->
      let field_tys =
        match Base.Table.get_ctor_ip_types_opt r with
        | Some ft -> List.filter (fun t -> not (Base.Core_util.is_erased_type t)) ft
        | None -> []
      in
      let env = Base.Common.empty_env () in
      let rec codomain (t : Cpp_ir.Lowered.Type.t) =
        match t with
        | Const t | Reference (_, t) -> codomain t
        | Function (_, cod) -> Some cod
        | t -> (
          match Types.unfold_cpp_typedef cx env t with
          | Function _ as f when f <> t -> codomain f
          | _ -> None )
      in
      let slot ft =
        match (ft, ty) with
        | Core.Type.Variable _, _ -> None
        | _, Core.Type.Global_app {type_arguments = tys; _} -> (
          match Types.cpp_of_core cx env (Base.Core_util.type_subst_list tys ft) with
          | ct -> (
            match codomain ct with
            | Some cod
              when Option.has_some (codomain cod) && (not (Cpp_ir.Types.prints_as_any ct))
                && Types.names_only_scoped_tvars cx ct ->
              Some ct
            | _ -> None )
          | exception _ -> None )
        | _ -> None
      in
      List.iteri
        (fun i e ->
          match (strip_magic e, List.nth_opt field_tys i) with
          | (Core.Expr.Lambda _ as lam), Some ft -> walk_field_lambda ~slot:(slot ft) scope (Some ft) lam
          | (Core.Expr.Lambda _ as lam), None -> walk_field_lambda ~slot:None scope None lam
          | _ -> walk scope e )
        args
    | Core.Expr.Construct {result_type = ty; constructor = r; arguments = args; _}
      when List.exists is_lambda args || (Option.has_some pos && Base.Table.record_fields_of_type ty = []) ->
      let field_tys =
        match Base.Table.get_ctor_ip_types_opt r with
        | Some ft -> List.filter (fun t -> not (Base.Core_util.is_erased_type t)) ft
        | None -> []
      in
      let type_arguments =
        match resolve_meta ty with Core.Type.Global_app {type_arguments = tys; _} -> tys | _ -> []
      in
      List.iteri
        (fun i e ->
          match strip_magic e with
          | Core.Expr.Lambda _ as lam ->
            (* As lowering writes it ({!Ctor_args.function_field_slot}). *)
            let slot =
              Option.bind (List.nth_opt field_tys i) (fun ft ->
                  Option.map (fun t -> Some t)
                    ( match field_at_position pos ty ft with
                    | Some _ as grouped -> grouped
                    | None -> Ctor_args.function_field_slot cx (Base.Common.empty_env ()) ~type_arguments ft lam ))
            in
            walk_field_lambda ?slot scope (List.nth_opt field_tys i) lam
          | _ -> walk ?pos:(Option.bind (List.nth_opt field_tys i) (field_at_position pos ty)) scope e )
        args
    (* A lambda passed to a global is generated in the slot of the parameter
       it is passed at, its binders refined against that parameter's Core type
       ({!Lambda_params.slot_refined_lambda}): the callee's declared
       type at the call's reading ({!Core_plan.Elaborate.instantiate}), where it
       erases nothing, its arrows grouped as the call writes its type
       arguments ({!Calls.grouped_instantiation}), which may follow the
       grouping of the position the call is in ([pos], as the call
       enclosing it groups its parameter there). *)
    | Core.Expr.Apply {callee = Core.Expr.Global (use : Core.Global_use.t);
                       arguments = args} when List.exists (fun a -> is_lambda a || is_global_call a || is_construct a) args ->
      let call = Core_plan.Elaborate.elaborate_arguments ~lex:scope.lex use args in
      let inst =
        Core_plan.Elaborate.instantiate ~lex:scope.lex ~expected_core:None ~stated_core:None ~caller:ctx.input.body_owner
          ~scope:type_vars call
      in
      let param_core_ty = Core_plan.Elaborate.regular_parameter inst in
      let regular_index a =
        let rec go i = function [] -> None | r :: rest -> if r == a then Some i else go (i + 1) rest in
        go 0 call.regular
      in
      let env = Base.Common.empty_env () in
      let grouping = lazy (Calls.grouped_instantiation cx env ?expected:pos inst) in
      let orig_param i = Core_plan.Param_pos.nth inst.params_orig (Core_plan.Elaborated_call.regular_param call i) in
      (* The parameter at the call's grouping, where it is that grouping of
         [e]; [e] otherwise ({!Calls.argument_position}). *)
      let grouped i (e : Cpp_ir.Lowered.Type.t option) =
        let grouping = Lazy.force grouping in
        match (Option.bind (orig_param i) (Calls.grouped_parameter cx env grouping), e) with
        | Some s, Some e
          when s <> e
               && Cpp_ir.Types.same_arrows s
                    (Cpp_ir.Types.substitute (fun j -> Core.Scheme.Var.assoc_tvar j grouping) e) ->
          Some s
        | _ -> e
      in
      List.iter
        (fun a ->
          match (strip_magic a, regular_index a) with
          | a', Some i when is_global_call a' || is_construct a' ->
            let pos =
              match param_core_ty i with
              | Some t -> (
                match Types.cpp_of_core cx env t with
                | c when Cpp_ir.Types.prints_as_any c -> None
                | c -> grouped i (Some c)
                | exception _ -> None )
              | None -> None
            in
            walk ?pos scope a
          | (Core.Expr.Lambda _ as lam), Some i ->
            let expected_core_ty =
              match param_core_ty i with Some t when not (core_type_contains_erased t) -> Some t | _ -> None
            in
            let ids, body = Base.Core_util.collect_lams lam in
            let ids, body =
              Lambda_params.slot_refined_lambda cx (Base.Common.empty_env ()) ~expected_core_ty ids body
            in
            (* A callable the callee deduces is written against
               [const auto &] where the slot's domain is a box
               ({!Calls.deduce_erased_domains}). *)
            let deduced =
              Core_plan.Callable_abi.deduces_callable ctx.input.unit.context.callables use.callee
                (Core_plan.Elaborated_call.regular_param call i)
            in
            (* Its arrows grouped as the declaration groups them
               ({!Calls.spell_as_declared}), as lowering expects it. *)
            let declared c =
              match Core_plan.Param_pos.nth inst.params_orig (Core_plan.Elaborated_call.regular_param call i) with
              | Some orig -> Calls.spell_as_declared orig c
              | None -> c
            in
            let slot_ty =
              match param_core_ty i with
              | Some t -> (
                match Types.cpp_of_core cx (Base.Common.empty_env ()) t with
                | c when Cpp_ir.Types.prints_as_any c -> None
                | c -> Some (declared (if deduced then Calls.deduce_erased_domains c else c))
                | exception _ -> None )
              | None -> None
            in
            let slot_ty = grouped i slot_ty in
            walk (parameters ?slot_ty ~body ids scope) body
          (* One past the callee's parameters is taken by what it answers. *)
          | (Core.Expr.Lambda _ as lam), None when List.memq a call.excess ->
            let slot_ty =
              Option.bind (callee_core_type cx use.callee) (fun declared ->
                  let codomain = Base.Core_util.Var_types.apply inst.tys (core_codomain declared) in
                  let i = Option.default 0 (List.find_index (fun x -> x == a) call.excess) in
                  Calls.excess_function_domain cx env ~grouping:(Lazy.force grouping) ~declared ~codomain i )
            in
            let ids, body = Base.Core_util.collect_lams lam in
            walk (parameters ?slot_ty ~body ids scope) body
          | _ -> walk scope a )
        args
    (* A lambda passed to a local function is written against that
       function's declared domain at its position, where the binding site
       declared one with no erased position ({!Application.eta_fun}'s
       [declared_dom]). *)
    | Core.Expr.Apply {callee = ( ( Core.Expr.Bound_variable {index = h; _}
            | Core.Expr.Coerce {value = Core.Expr.Bound_variable {index = h; _}; _}
            | Core.Expr.Boxed_value {value = Core.Expr.Bound_variable {index = h; _}; _}
            | Core.Expr.Lambda_group_barrier {value = Core.Expr.Bound_variable {index = h; _}; _} ) as f );
              arguments = args}
      when List.exists (function Core.Expr.Lambda _ -> true | _ -> false) args ->
      walk scope f;
      let dom = match planned scope h with Some (Function (dom, _), _) -> dom | _ -> [] in
      List.iteri
        (fun k a ->
          match a with
          | Core.Expr.Lambda _ as lam ->
            let slot_ty =
              match List.nth_opt dom k with
              | Some t when not (Cpp_ir.Types.exists Cpp_ir.Types.prints_as_any t) -> Some t
              | _ -> None
            in
            let ids, body = Base.Core_util.collect_lams lam in
            walk (parameters ?slot_ty ~body ids scope) body
          | _ -> walk scope a )
        (List.filter (function Core.Expr.Erased_value _ -> false | _ -> true) args)
    | Core.Expr.Let {binder = x; binder_type = ty; value = a; body; _} ->
      walk scope a;
      (* A component read out of a boxed pair is a box, however concrete its
         Core type looks; lowering binds it at a dummy type, with no C++ type
         recorded, so an accessor reading it again sees the erasure
         ({!Erasure.stmts_yield_boxed}). *)
      let ty =
        if x <> Core.Binder_name.Anonymous && reads_boxed_component cx scope a then
          Core.Type.Erased Core.Erasure_reason.Type_argument else ty in
      walk ?pos (push cx Binder_kind.Let [(x, ty)] scope) body
    (* Any other lambda's binders at the types they are annotated with.
       Lowering also declares a parameter by the C++ slot the lambda fills --
       [const auto &], or [std::any] where the slot's domain is a box --
       which the check holds to the same answer for every pattern binder
       rooted at one, and counts for every read of one. *)
    | Core.Expr.Lambda _ as e ->
      let ids, body = Base.Core_util.collect_lams e in
      walk (parameters ~body ids scope) body
    (* A type abstraction's lambda is written against the abstraction's body
       type ({!Lambda.gen_type_lambda}). *)
    | Core.Expr.Type_lambda {quantifier; body = Core.Expr.Lambda _ as e} ->
      let ids, body = Base.Core_util.collect_lams e in
      let opened = Base.Type_util.open_type_lambda quantifier in
      let slot_ty = try Some (Types.cpp_of_core cx (Base.Common.empty_env ()) opened) with _ -> None in
      walk (parameters ?slot_ty ~body ids scope) body
    (* A fixpoint with type variables of its own is lifted to a function of
       its own ({!Stmts.gen_stmts}), its parameters bound at the
       conversion of their Core types ({!Local_functions.gen_fix}), not declared
       as a lambda's. *)
    | Core.Expr.Fixpoint rec_group | Core.Expr.Cofixpoint rec_group ->
      let fs = Core.Recursion.Group.functions rec_group and defs = Core.Recursion.Group.bodies rec_group in
      let fixes = List.rev_map (fun (f, ty) -> (Core.Binder_name.Source f, ty)) (Array.to_list fs) in
      let scope = push cx Binder_kind.Fix fixes scope in
      if
        Base.Type_util.own_type_variables ~n_outer:(List.length ctx.lexical.current_type_vars)
          (List.map snd (Array.to_list fs))
      then
        Array.iter
          (fun d ->
            let ids, body = Base.Core_util.collect_lams d in
            walk (push cx Binder_kind.Parameter ids scope) body )
          defs
      else Array.iter (walk scope) defs
    (* A read: whatever its binder is planned. *)
    | Core.Expr.Bound_variable {index = i; occurrence = occ} ->
      let kind = Option.default Binder_kind.Outer (List.nth_opt scope.kinds (i - 1)) in
      reads := (occ, {boxed = boxed cx (planned scope i);
                      Lowering_state.Planned_read.kind;
                      type_ = Option.map fst (planned scope i)}) :: !reads
    | e -> Base.Core_util.ast_iter (walk scope) e
  in
  let depth = Core.Lexenv.depth outer in
  (* The outer binders a declaration's head declares, at the types it
     declares them, as {!Binders.assign_binder_types} records a
     declared type; the rest at the conversion of their Core types. *)
  let declared =
    match ctx.lexical.declared_outer with
    | Some (d, tys) when Int.equal d depth -> tys
    | _ -> []
  in
  let outer_planned =
    List.init depth (fun i ->
        match List.nth_opt declared i with
        | Some (Some t) -> (
          match Binders.strip_param_wrappers t with
          | Obligation Opaque_type -> None
          | t when not (is_cpp_dummy_type t) -> Some (t, Binding)
          | _ -> None )
        | _ -> Option.bind (Core.Lexenv.type_opt outer (i + 1)) (at_binding cx) )
  in
  let scope = {lex = outer; planned = outer_planned; kinds = List.init depth (fun _ -> Binder_kind.Outer)} in
  (* A lambda the region returns is written against the region's return
     type. *)
  ( match (strip_magic body, return) with
  | (Core.Expr.Lambda _ as e), Some t when slot_domains cx t <> None ->
    let ids, body = Base.Core_util.collect_lams e in
    walk (parameters ~slot_ty:t ~body ids scope) body
  | _ -> walk scope body );
  (!found, List.rev !reads)

let check ?(as_bound = false) (ctx : translation_ctx) ~site ~field ~live () =
  let describe planned =
    Pp.(
      str "field " ++ int field
      ++ str (if as_bound then " of a pattern, declared as bound" else " of a pattern")
      ++ (match ctx.input.body_owner with Some r -> str " in " ++ Names.GlobRef.print r | None -> mt ())
      ++ str ": lowering "
      ++ str (if live then "boxes" else "does not box")
      ++ str ", the plan " ++ str planned)
  in
  match List.find_opt (fun (s, f, _) -> Int.equal f field && Core.Binder.equal_site s site)
    ctx.lexical.representation with
  | Some (_, _, {boxed = pr_boxed; bound_boxed = pr_bound_boxed}) ->
    let pr_boxed = if as_bound then pr_bound_boxed else pr_boxed in
    let agrees = pr_boxed = live in
    Base.Probe.hit "repr-plan" (fun () ->
        (if as_bound then "bound " else "")
        ^ (if agrees then "agree " else "disagree ")
        ^ if agrees then if live then "boxed" else "value" else Pp.string_of_ppcmds (describe ""));
    if not agrees then
      Base.Probe.violation "pattern binder representation" (describe (if pr_boxed then "boxes" else "does not"))
  | None -> Base.Probe.violation "pattern binder representation" (describe "has no answer")
