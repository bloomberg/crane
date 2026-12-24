(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Records and type classes: a record's struct, a class's concept and the
    constraint a class-typed parameter states.  Part of declaration
    generation (Core to CppIR), re-exported by {!Lower_decl}: {!Emit.Entities}
    asks it for a record's struct and a class's concept, {!Functions}
    and {!Instances} for the constraint on a class-typed parameter.
    The declarations it returns are {!Cpp_ir.Lowered.Decl.t}. *)

open Base.Common
open Names
open Util
open Base.Type_util
open Decl_state

module IntSet = Core_plan.Escape.IntSet

(** Generate C++ struct for a record type.

    Only actual type parameters ([Core.Signature.Argument.Runtime] in [signature]) become C++ template
    parameters.  Promoted Type-valued fields (present in [type_variables] but past
    the [Core.Signature.Argument.Runtime] entries) are erased to [std::any]: they have no C++ template
    counterpart in a plain struct (unlike typeclasses, which turn them into
    [typename I::field] requirements).  The promoted variables the fields
    {e mention} without the record declaring them are the exception: those
    lead the template parameter list, see {!Base.Table.promoted_type_params}.
    The struct also carries a conversion to every other instantiation of
    its parameters, from {!Decl_state.conversion_to_other_instantiation}. *)
let gen_record_cpp cx name fields (ind : Core.Inductive.Packet.t) =
  let nb_keep = count_keep_params ind.signature in
  let param_ip_vars = List.filteri (fun i _ -> i < nb_keep) ind.type_variables in
  let vars = List.map Base.Common.tparam_name param_ip_vars in
  (* Use full type_variables for type name resolution so Tvars resolve to names,
     then replace promoted Tvars (not in template params) with std::any. *)
  let all_vars = List.map Base.Common.tparam_name ind.type_variables in
  let promoted_var_names =
    List.filteri (fun i _ -> i >= nb_keep) ind.type_variables
    |> List.map (fun id -> Id.to_string (Base.Common.tparam_name id))
  in
  let replace_promoted : Cpp_ir.Lowered.Type.t -> Cpp_ir.Lowered.Type.t = function
    | (Promoted_member id | Variable (Index (_, Some id) | Named id))
      when List.mem (Id.to_string id) promoted_var_names ->
      Any
    (* Any record's or class's promoted field: a plain struct has no
       instance to name it through, whoever owns it. *)
    | Entity_application (g, _, _) when Base.Table.is_promoted_type_var g -> Any
    | ty -> ty
  in
  (* A field's type at a given spelling of the template parameters.  The
     promoted tail is not a template parameter and keeps its own name; only
     the [Core.Signature.Argument.Runtime] prefix is respelled, which is what the conversion function
     below needs. *)
  let field_cpp_ty param_names t =
    let spelling =
      List.mapi
        (fun i x -> match List.nth_opt param_names i with Some u -> u | None -> x)
        all_vars
    in
    let ct =
      Types.cpp_ir_of_core_type cx (empty_env ()) ~ns:(Core.Ref.User.Set.singleton name)
        spelling t
    in
    let ct = Cpp_ir.Types.map replace_promoted ct in
    (* A record's parameters are plain [typename]s, so one of them cannot
       be applied: a higher-kinded parameter ([F A]) is given as the carrier
       at the erased element -- [FnD<std::optional<crane::obj>>] -- and its
       application is that carrier read at the argument,
       [crane::rebind_t<F, A>], as an inductive's payload reads it
       ({!Core_plan.Head_relaxation.rebind_plain_var_lowered}).  Only a class
       demotes such a parameter to an associated type it can apply. *)
    Cpp_ir.Types.map
      (function
        | Apply ((Variable (Index (_, Some v) | Named v) as head), args)
          when List.exists (fun x -> Id.equal x v) spelling ->
          Core_plan.Head_relaxation.rebind_plain_var_lowered ~in_scope:spelling head args
        | ty -> ty )
      ct
  in
  let field_name i x =
    match x with
    | Some n -> n
    | None -> GlobRef.VarRef (Id.of_string ("_field" ^ string_of_int i))
  in
  let l : Cpp_ir.Lowered.phase Cpp_ir.Field.member list =
    List.mapi
      (fun i {Core.Record.Field.projection = x; type_ = t} : Cpp_ir.Lowered.phase Cpp_ir.Field.member ->
        (Entity_data (field_name i x, field_cpp_ty vars t), Public, Untagged) )
      fields
  in
  (* A record's fields are payloads like any other, so the promoted variables
     they name are template parameters here too -- see
     {!Base.Table.promoted_type_params} and its use for the other inductive
     kinds. *)
  let ty_vars = Cpp_ir.Build.typenames (Base.Table.promoted_type_params name @ vars) in
  let conversion_field =
    conversion_to_other_instantiation cx ~leading:(mentioned_promoted_args name)
      ~name ~templates:(Cpp_ir.Build.typenames vars) ~vars
      ~fields:
        (List.mapi
           (fun i {Core.Record.Field.projection = x; type_ = t} ->
             ( Id.of_string_soft
                 (Base.Common.pp_global_name Type (field_name i x)),
               fun param_names -> field_cpp_ty param_names t ) )
           fields)
  in
  ( Struct
      { ref_ = name;
        fields = l @ conversion_field;
        type_params = ty_vars;
        constraint_ = None;
        needs_shared_from_this = false }
    : Cpp_ir.Lowered.Decl.t )

(** The concept constraint an instance parameter of type [ty] carries, as a
    template-parameter kind ([Concept]); [None] when [ty] is not an applied
    global.

    Three things go into the argument list, and the only reason this is a
    function is that two call sites -- {!Instances.instance_layers} for an
    instance's dictionary binder and {!Functions.promote_typeclass_params}
    for a declared one -- have
    to agree on all three or the constraint does not match the concept:

    {ul
    {- the instance itself, which the printer supplies as the first argument;}
    {- the class's kept type arguments, for a multi-parameter concept;}
    {- the promoted variables the class {e mentions} without declaring, which
      {!gen_typeclass_cpp} makes template parameters of the concept.  They are
      written as the bare names the class spells, so the pass that resolves a
      bare promoted name against the instance owning it reaches them the way it
      reaches every other position in the signature.}} *)
let concept_constraint_of_class_type cx ty : Cpp_ir.Lowered.phase Cpp_ir.Template.Parameter_kind.t option =
  match ty with
  | Core.Type.Global_app {head = class_ref; type_arguments = type_args; _} ->
    let kept =
      if Base.Table.get_ind_nb_tparams class_ref = 0 then []
      else List.map (Types.cpp_ir_of_core_type cx (empty_env ()) []) (Base.Table.drop_hkt_args class_ref
        type_args)
    in
    let mentioned =
      List.map (fun v : Cpp_ir.Lowered.Type.t -> Promoted_member v) (Base.Table.promoted_type_params class_ref)
    in
    Some (Concept (class_ref, kept @ mentioned))
  | _ -> None

(** Generate a C++ concept from a type class.
   Type class Eq(A) with method eqb : A -> A -> bool becomes:
   {v
   template<typename I, typename A>
   concept Eq = requires {
     { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
   };
   v}

   The instance [I] is the first template parameter, followed by the kept
   type parameters and the promoted variables the class mentions.  Promoted
   Type-valued fields and superclass fields become [typename I::field]
   requirements; every other field becomes a call requirement whose result
   is checked with a CppIR [Convertible_to], which the printer renders.
*)
let gen_typeclass_cpp cx name fields =
  let ip_vars = Base.Table.get_ind_ip_vars name in
  let nb_keep = Base.Table.get_ind_nb_sign_keeps name in
  let inst_id =
    let param_names =
      List.mapi (fun i x -> if i < nb_keep
                            then Id.to_string (Base.Common.tparam_name x)
                            else "") ip_vars
    in
    if List.mem "I" param_names then Base.Generated_name.id "Inst"
    else Id.of_string "I"
  in
  (* Split type_variables into param vars (real type params) and promoted vars
     (associated types).  Param vars go through {!Base.Common.tparam_name}, which
     prefixes them with t_ under the BDE convention. *)
  (* A parameter that is itself a type constructor ([M : Type -> Type]) is not
     a C++ template type parameter but an associated type of the instance
     ([typename I::M]), the same treatment promoted Type-valued fields get. *)
  let is_tparam i = is_class_tparam name i in
  let prefixed_ip_vars =
    List.mapi (fun i x -> if is_tparam i then Base.Common.tparam_name x else x)
      ip_vars
  in
  let param_vars = List.filteri (fun i _ -> is_tparam i) prefixed_ip_vars in
  (* Read the promoted half off {!Decl_state.class_promoted_vars} rather than re-deriving
     it here: the two must agree element for element, because [type_reqs]
     below pairs them up. *)
  let promoted_vars = class_promoted_vars name in
  (* Only param vars become concept template parameters; promoted vars become
     typename requirements inside the requires block *)
  (* The promoted variables the class {e mentions} without declaring them --
     [ptr] and [iptr], reached through a field whose type is a section
     inductive.  They are template parameters here for the same reason they
     are on {!gen_record_cpp}'s struct: the text spells them bare, and bare is
     what a template parameter of that name makes correct. *)
  let all_params =
    Cpp_ir.Build.typenames ((inst_id :: param_vars) @ Base.Table.promoted_type_params name)
  in
  (* Build typename requirements for promoted vars: typename I::field; *)
  (* A higher-kinded carrier is an alias template, so the concept cannot ask
     for it bare: it is probed at [std::any], the same erased element type the
     method requirements below are stated at. *)
  let type_reqs : Cpp_ir.Lowered.Type.t list =
    List.map2
      (fun var_id arity : Cpp_ir.Lowered.Type.t ->
        let assoc : Cpp_ir.Lowered.Type.t = Member (Instance (inst_id, name), var_id) in
        if arity = 0 then assoc
        else Apply (assoc, List.init arity (fun _ : Cpp_ir.Lowered.Type.t -> Any)) )
      promoted_vars
      (List.map snd (class_promoted_vars_arities name))
  in
  let promoted_map =
    promoted_resolutions ~fields name (Instance (inst_id, name))
  in
  (* Substitute promoted Tvars in cpp_type trees.  After conversion, a promoted
     var appears as [Core.Type.Variable (Tv_index (_, Some name) | Tv_named name)]; [promoted_map] says which qualified
     type that bare name really denotes ([typename I::Obj], or
     [typename I::base_category::Obj] when it comes from a typeclass-typed
     promoted field).  A name with no entry is left as a plain type variable. *)
  let subst_promoted_in_cpp_type =
    Cpp_ir.Types.rewrite (function
      | Cpp_ir.Type.Promoted_member vname | Variable (Index (_, Some vname) | Named vname) -> (
        match List.find_opt (fun (n, _) -> Id.equal n vname) promoted_map with
        | Some (_, replacement) -> Some replacement
        | None -> Some (Cpp_ir.Build.named_variable vname) )
      | _ -> None )
  in
  (* A type translation converted, with the promoted variables it names
     respelled, in CppIR. *)
  let converted core_ty =
    subst_promoted_in_cpp_type
      (Types.cpp_ir_of_core_type cx (empty_env ()) prefixed_ip_vars core_ty)
  in
  let inst_scope method_name type_args : Cpp_ir.Lowered.Expr.t =
    Scope (Local inst_id, Id.of_string method_name, type_args)
  in
  (* Check if a type is a bare promoted Core.Type.Variable: a Core.Type.Variable whose index is beyond the
     real type parameters. This indicates the field's type is entirely
     determined by a promoted associated type, so we can't decompose it into
     args and return type at concept time (the concrete type might be a
     function).  A field type is read off the class's declaration, never
     rigidified; rigidity says nothing here either way. *)
  let is_bare_promoted_tvar ty =
    match ty with
    | Core.Type.Variable {variable = n; _} -> not (is_tparam (n - 1))
    | _ -> false
  in
  (* Check if a field type is a typeclass-typed promoted field.  Such
     fields become [typename I::field] requirements (already in type_reqs)
     and should NOT generate method requirements in the concept body. *)
  let is_typeclass_field_type ty =
    match ty with
    | Core.Type.Global_app {head = r; _} -> Base.Table.is_typeclass r
    | _ -> false
  in
  (* This is the same question {!Decl_state.promoted_var_is_associated_type} asks, so the
     two lists partition the fields and no name can reach both.  They are
     computed in different places and could drift apart again; a concept that
     wants one name as a type and as a function is satisfied by no instance at
     all, and nothing downstream of it instantiates, so the failure is silent
     everywhere except in the error count of whatever used it. *)
  if Sys.getenv_opt "CRANE_CHECK_IR" <> None then
    List.iter
      (fun {Core.Record.Field.projection = field_opt; type_ = field_ty} ->
        match field_opt with
        | Some fr when not (is_typeclass_field_type field_ty) ->
          let fid = Base.Common.id_of_global Term fr in
          if List.exists (Id.equal fid) promoted_vars then
            CErrors.user_err
              Pp.(
                str "Crane: concept '"
                ++ Id.print (Base.Common.id_of_global Type name)
                ++ str "' requires '" ++ Id.print fid
                ++ str "' both as a type and as a method." )
        | _ -> () )
      fields;
  (* Generate a single field's requirement: [None] for an anonymous field,
     [`Type t] for a superclass field (a [typename I::field] requirement),
     [`Disjunctive e] for a field whose type is a bare promoted Core.Type.Variable, and
     [`Normal (params, (call, constraint))] for every other method. *)
  let gen_method_req {Core.Record.Field.projection = field_opt; type_ = field_ty} =
    match field_opt with
    | None -> None (* Anonymous field, skip *)
    | Some field_ref ->
      let method_name = Base.Common.pp_global_name Term field_ref in
      if is_typeclass_field_type field_ty then
        (* Type_class-typed field (a superclass instance).  It carries no
           method of its own: the instance exposes it as a nested type, so
           the concept asks for [typename I::field;] rather than a call.  A
           method requirement would try to use the concept name as a concrete
           type (e.g. [std::shared_ptr<PreCategory>]), which is invalid. *)
        Some
          (`Type
            (Member (Instance (inst_id, name), Base.Common.id_of_global Term field_ref)
              : Cpp_ir.Lowered.Type.t))
      else if is_bare_promoted_tvar field_ty then
        (* Field type is a bare promoted Core.Type.Variable (e.g., fun_ind_prf :
           fun_ind_prf_ty). The concrete type could be a plain value or a
           function with any arity. Generate a disjunctive concept requirement:
           requires { { I::method() } -> std::convertible_to<T>; } || requires {
           { I::method } -> std::convertible_to<T>; } The first clause handles
           nullary accessors (Meyers singleton pattern). The second handles
           functions (pointer converts to std::function) and static data members
           (direct value). *)
        let constraint_expr : Cpp_ir.Lowered.Expr.t = Convertible_to (converted field_ty) in
        let qualified = inst_scope method_name [] in
        let call_form : Cpp_ir.Lowered.Expr.t =
          Requires
            { params = [];
              constraints = [(Cpp_ir.Build.call qualified [], constraint_expr)];
              type_requirements = [] }
        in
        let value_form : Cpp_ir.Lowered.Expr.t =
          Requires {params = []; constraints = [(qualified, constraint_expr)]; type_requirements = []}
        in
        Some (`Disjunctive (Binary (Or, call_form, value_form) : Cpp_ir.Lowered.Expr.t))
      else
        let args, ret = get_args_and_ret [] field_ty in
        (* Filter out type class instance arguments (they're passed via
           template) *)
        let args =
          List.filter (fun t ->
            not (Base.Table.is_typeclass_type t)
            && not (erased_by_extraction t)
            && not (Base.Type_util.declaration_drops_binder t)) args
        in
        (* An instance declares its methods as definitions are declared. *)
        let ret_cpp : Cpp_ir.Lowered.Type.t =
          if Base.Type_util.core_type_is_unit ret || Monadic.core_type_is_void_call ret then Void else converted ret
        in
        (* Emit each argument inline as [std::declval<ArgType>()] rather than
           binding it to a shared [requires(...)] parameter.  A requires-
           expression has a single parameter list shared across all its
           requirement lines, so naming arguments positionally (a0, a1, ...)
           and deduplicating by name aliases parameters of different types
           across methods (e.g. [g : T -> T] would reuse [a0 : pair<T,T>]
           left over from [f : T*T -> T]).  Using [declval] gives each method
           its own correctly-typed arguments, matching the module-type concept
           idiom ({!Emit.Concepts.pp_requirement}). *)
        let arg_declvals =
          List.map (fun arg_ty : Cpp_ir.Lowered.Expr.t -> Declval (converted arg_ty)) args
        in
        (* Method call: I::method_name(std::declval<...>(), ...). *)
        (* A method of a higher-kinded class is a member template, and the
           probe states its requirement at the erased element type, so the
           arguments are spelled out rather than deduced: a nullary method
           ([I::empty()]) offers nothing to deduce from, and defaulting the
           parameters instead would let a call that fails to deduce silently
           fall back to [std::any].  {!Base.Type_util.method_tvar_count} is the same count
           the instance binds. *)
        let ntv =
          method_tvar_count
            name
            (recover_method_quantifier name field_ref field_ty)
          (* A class-typed argument is a template parameter of the method, not
             a value: the instance declares one per such argument, after its
             own type variables. *)
          + List.length
              (List.filter
                 Base.Table.is_typeclass_type
                 (fst (get_args_and_ret [] field_ty)) )
        in
        let callee = inst_scope method_name (List.init ntv (fun _ : Cpp_ir.Lowered.Type.t -> Any)) in
        let call = Cpp_ir.Build.call callee arg_declvals in
        (* Constraint: the converted CppIR return type; the printer renders
           it. *)
        let constraint_expr : Cpp_ir.Lowered.Expr.t = Convertible_to ret_cpp in
        Some (`Normal ([], (call, constraint_expr)))
  in
  let all_reqs =
    List.filter_map gen_method_req fields
  in
  (* Superclass fields contribute [typename I::field;] alongside the promoted
     associated types.  Without them a class made purely of superclasses would
     yield an empty (and therefore ill-formed) requires-expression. *)
  let type_reqs =
    List.fold_left
      (fun acc req ->
        match req with
        | `Type t when not (List.exists (fun t' -> t' = t) acc) -> acc @ [t]
        | _ -> acc )
      type_reqs all_reqs
  in
  (* Separate normal requirements from disjunctive ones *)
  let normal_reqs =
    List.filter_map
      (function
        | `Normal r -> Some r
        | _ -> None )
      all_reqs
  in
  let disjunctive_exprs =
    List.filter_map
      (function
        | `Disjunctive e -> Some e
        | _ -> None )
      all_reqs
  in
  (* Build the concept body. Normal requirements go in a single requires{}
     block. Disjunctive requirements (for bare-Core.Type.Variable fields) are &&-ed
     separately, each wrapped in parentheses via the || rendering. *)
  let requires constraints type_requirements : Cpp_ir.Lowered.Expr.t =
    Requires {params = []; constraints; type_requirements}
  in
  let conj a b : Cpp_ir.Lowered.Expr.t = Binary (And, a, b) in
  let concept_body =
    let normal_part =
      if normal_reqs = [] then
        None
      else
        (* Arguments are emitted inline as [std::declval<...>()], so the
           requires-expression needs no parameter list. *)
        let constraints = List.map snd normal_reqs in
        Some (requires constraints type_reqs)
    in
    match (normal_part, disjunctive_exprs) with
    | Some np, [] -> np
    | None, [d] -> if type_reqs <> [] then conj (requires [] type_reqs) d else d
    | None, d :: rest ->
      let base = if type_reqs <> [] then conj (requires [] type_reqs) d else d in
      List.fold_left conj base rest
    | Some np, ds -> List.fold_left conj np ds
    (* degenerate when [type_reqs] is empty too: no requirements *)
    | None, [] -> requires [] type_reqs
  in
  (Template (all_params, None, Concept (name, concept_body)) : Cpp_ir.Lowered.Decl.t)


(** What becomes of one of an instance method's binders in the C++ signature.

    [`Value] is an ordinary parameter; [`Instance] is a class-typed binder,
    which leaves the value list for the template one because the instance
    satisfying a concept is a type; [`Erased] is a binder with no
    computational content, which is no parameter at all but still occupies a
    de Bruijn slot the body counts through. *)
type binder_kind = [`Value | `Instance | `Erased]

(** One binder an instance method's body opens with, as {!binder_kind}
    classified it.  The Core type is the one the body spells it by and the C++
    type the one the accessor declares: the three travel together, and reading
    the kind of the [i]th binder out of a list beside them is how they come
    apart. *)
type method_binder = {
  name : Id.t;
  core_ty : Core.Type.t;
  cpp_ty : Cpp_ir.Lowered.Type.t;
  kind : binder_kind;
}
