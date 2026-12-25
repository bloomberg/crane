(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Which C++ declarations a Core declaration becomes.

    This module contains:
    {ul
    {- {!ind_header_decls}: what an inductive block becomes;}
    {- {!generate}: what a Core declaration becomes, whichever file is
       being written;}
    {- generating once ({!ahead_once}): everything is generated ahead of
       both files ({!generate_ahead}), finished in the unit's program
       ({!Cpp_passes.Unit_program}), and taken from there by each file's pass;}
    {- {!impl_decls} and {!header_decls}, which pick what the [.cpp] and the
       [.h] write of a declaration, and the [_ahead] readers, which read the
       same without taking it;}
    {- the header's plan of a module's body: its scope ({!header_scope}),
       its concepts ({!plan_concepts}), and the position and name resolution
       of a declaration as written ({!spelling_position}, {!resolver_at}).}}

    Every entry point answers with finished CppIR declarations rather than
    with rendered text; {!pp_decls} is where they are printed. *)

open Util
open Names
open Base.Table
open Base.Common
open Core_to_cpp.Lower_decl
open Unit_plan.Cpp_state
open Unit_plan.Cpp_names

(** Declarations as generated, each with the name environment it is printed
    in. *)
type generated = (Base.Common.env * Cpp_ir.Lowered.Decl.t) list

(** Declarations finished for the printer. *)
type rendered = (Base.Common.env * Cpp_ir.Resolved.Decl.t) list


(** Print the declarations an entry point answered with. *)
let pp_decls ctx (ds : rendered) =
  Cpp_ast.concat Pp.fnl (List.map (fun (env, d) -> Leaf_plan.write_decl ctx env d) ds)

(** The struct a module's declarations are written inside of, when the module is
    written as a struct at all.

    An imported module's wrapper is recorded, because the name it is given is
    not always its own.  A module declared in the unit being extracted is not:
    it is emitted as a struct named after itself, and nothing records that,
    because nothing has to -- its body's visibility is still entered where its
    members are spelled.  Both kinds are emitted after every datatype, so a
    datatype's member naming either one is naming something still to come. *)
let module_struct_name cx (mp : ModPath.t) : string option =
  match Core_plan.Module_plan.wrapper_struct (Core_to_cpp.Lowering_state.unit_context cx).modules mp with
  | Some name -> Some name
  | None -> (
    match mp with
    | MPdot (_, lbl) -> Some (String.capitalize_ascii (Id.to_string lbl))
    | MPfile _ | MPbound _ -> None )

(** The kinds of the template parameters of the inductive [kn]'s packets,
    as {!ind_header_decls} gives them. *)
let ind_template_kinds kn (ind : Core.Inductive.t) =
  match ind.kind with
  | Core.Inductive.Kind.Type_class _ | Core.Inductive.Kind.Record _ -> []
  | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive ->
    List.filter_map
      (fun (i, (p : Core.Inductive.Packet.t)) ->
        let r = GlobRef.IndRef (kn, i) in
        if p.logical || is_custom r || is_monad r then None
        else
          Some
            ( r,
              snd
                (Core_plan.Plan_templates.template_kinds
                   (Base.Common.ind_struct_tparams kn ind p)
                   (List.concat (Array.to_list p.constructor_argument_types)) ) ) )
      (List.mapi (fun i p -> (i, p)) (Array.to_list ind.packets))

(* The same for a type alias [generate] writes: its kinds come out of its
   rendered right-hand side, and only the alias's own generation renders it. *)
let alias_template_kinds cx r l t =
  let written =
    match t with
    | Core.Type.Erased Core.Erasure_reason.Type_argument -> false
    | t ->
      not
        ( is_any_inline_custom r
        || Base.Table.singleton_class_method r <> None
        || Base.Type_util.has_no_cpp_spelling (Core_to_cpp.Types.cpp_ir_of_core_type cx (empty_env ()) l t) )
  in
  if written then [(r, type_alias_kinds cx r l t)] else []

let template_kinds cx struc =
  Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
  let kinds = ref [] in
  let decide l =
    List.iter (fun (r, k) -> Cpp_ir.Tparam_kinds.record r k) l;
    kinds := List.rev_append l !kinds
  in
  Core_passes.Modutil.struct_iter
    (function
      | Core.Decl.Inductive {entity = kn; definition = ind} -> decide (ind_template_kinds kn ind)
      | Core.Decl.Type_alias {entity = r; parameters = l; body = t} -> decide (alias_template_kinds cx r l t)
      | _ -> () )
    (fun _ -> ())
    (fun _ -> ())
    struc;
  List.rev !kinds

(** What a declaration whose types the header alone writes generates: its
    declarations; the member definitions that cross a cycle at namespace
    scope, written after the whole group ({!Member_hoist}); the member
    definitions the implementation file writes instead
    ({!Member_hoist.split_apart}); and, for an inductive promoted to its module's struct, whether that struct derives
    from [enable_shared_from_this]. *)
type header_generation = {
  decls : generated;
  member_defs : generated;
  apart : generated;
  promoted_sft : bool option;
}

(** A header generation of [decls] alone. *)
let declarations_only decls = {decls; member_defs = []; apart = []; promoted_sft = None}

(** How the header writes a module's body: inside a struct or not, and with
    the module's class concepts already declared ahead of its struct or not,
    which is all generating a declaration asks of where it is written
    ({!Files.walk_as_rendered} works both out from the module's frame).
    Planned for every module ahead of the files, by the module. *)
type header_scope = {
  in_struct : bool;
  concepts_hoisted : bool;
}

(* The header scope the position [ctx] is in. *)
let scope_at (ctx : render_ctx) = {in_struct = ctx.in_struct; concepts_hoisted = ctx.concepts_hoisted}

(** Render inductive type header (.h file).
    TypeClasses become C++ concepts, Records become structs,
    other inductives become variant-like structs with constructors.
    @param kn mutual inductive kernel name identifying the inductive block
    @param ind miniml representation of the mutual inductive type block
    @return the block's {!header_generation}: forward declarations followed
            by full struct/concept/enum definitions (none when every packet
            is custom or a monad), the member definitions moved after the
            group, and whether a promoted struct needs
            [enable_shared_from_this]

    DESIGN: Mutual inductive support with forward declarations
    Rocq supports mutually recursive inductive types. In C++, this requires:
    1. Forward declarations so each struct can reference the others
    2. Full definitions immediately after

    Non-parameterized example:
      struct Tree;  // forward decl
      struct Node;  // forward decl
      struct Tree { ... Node usage ... };
      struct Node { ... Tree usage ... };

    Parameterized example (tree A / forest A):
      template <typename A> struct tree;    // forward decl
      template <typename A> struct forest;  // forward decl
      template <typename A> struct tree { ... forest<A> usage ... };
      template <typename A> struct forest { ... tree<A> usage ... };

    The forward declaration must carry the same template parameters as the
    full definition; a plain [struct tree;] followed by
    [template <typename A> struct tree { ... }] is a C++ error
    ("redefinition as different kind of symbol").

    Written in the header scope [scope]. *)
let ind_header_decls cx scope kn (ind : Core.Inductive.t) =
  let names = Array.mapi (fun i p -> GlobRef.IndRef (kn, i)) ind.packets in
  (* Written at namespace scope: outside every struct, or moved out of the
     collision struct holding it ahead of the concepts
     ({!Files.plan_concept_prerequisites}), which is planned. *)
  let at_namespace_scope =
    (not scope.in_struct)
    || Array.for_all (Core_plan.Module_plan.is_namespace_scope_ref (Core_to_cpp.Lowering_state.unit_context cx).modules) names
  in
  let cnames =
    Array.mapi
      (fun i (p : Core.Inductive.Packet.t) ->
        Array.mapi (fun j _ -> GlobRef.ConstructRef ((kn, i), j + 1)) p.constructor_argument_types )
      ind.packets
  in
  match ind.kind with
  | Core.Inductive.Kind.Type_class fields ->
    (* Type classes become C++ concepts *)
    (* Skip if concepts have been hoisted or we're inside a struct *)
    declarations_only
      ( if scope.in_struct || scope.concepts_hoisted then []
        else [(empty_env (), gen_typeclass_cpp cx names.(0) fields)] )
  | Core.Inductive.Kind.Record fields ->
    (* Check if this is an eponymous record being merged into module struct *)
    let ind_ref = names.(0) in
    declarations_only
      ( match !eponymous_record with
      | Some (epon_ref, _, _) when globref_equal ind_ref epon_ref ->
        [] (* Skip - merged into module struct *)
      | _ -> [(empty_env (), gen_record_cpp cx names.(0) fields ind.packets.(0))] )
  | _ ->
    let is_mutual = Array.length ind.packets > 1 in
    let forward_decls =
      if is_mutual then
        let rec fwd i =
          if i >= Array.length ind.packets then
            []
          else
            let ip = (kn, i) in
            if is_custom (GlobRef.IndRef ip)
               || is_monad (GlobRef.IndRef ip) then
              fwd (i + 1)
            else
              let p = ind.packets.(i) in
              (* Compute template parameters the same way as the full definition
                 (see param_vars below at the struct gen site). Parameters
                 (before the colon) become template params; indices (after the
                 colon) are erased. *)
              let param_vars = Base.Common.ind_struct_tparams kn ind p in
              (* The forward declaration carries the same name and the same
                 template parameters as the full definition below; both are
                 built from [param_vars] and printed by the same node. *)
              let fwd_decl : Cpp_ir.Lowered.Decl.t =
                Struct_forward_declaration (Cpp_ir.Build.typenames param_vars, names.(i))
              in
              (empty_env (), fwd_decl) :: fwd (i + 1)
        in
        fwd 0
      else
        []
    in
    (* Helper to find method candidates from current_structure_decls for a given
       inductive. IMPORTANT: Skip functions whose signatures reference type
       aliases (Core.Decl.Type_alias) from the same module. This prevents issues like
       `heap_delete_max : tree -> priqueue` becoming a method on `tree`, where
       `priqueue` is a type alias not visible from inside `tree`. *)
    let find_methods_for_inductive ind_ref =
      (* Enum inductives are rendered as [enum class] in C++, which cannot have
         member functions. Skip method registration entirely so that functions
         like [negb : bool -> bool] are not registered as methods of [Bool0],
         which would produce invalid [a0->negb()] or [this->negb()] calls. *)
      if Base.Table.is_enum_inductive ind_ref then []
      else
      let ind_modpath = modpath_of_r ind_ref in
      let module_type_aliases =
        ref (Core_plan.Method_registry.collect_module_type_aliases
               ~extract_decl:(fun (_l, se) ->
                 match se with Core.Module.Structure_item.Declaration d -> Some d | _ -> None)
               ind_modpath !current_structure_decls)
      in
      (* Collect all inductives that come AFTER ind_ref in declaration order.
         Methods that reference these would cause forward declaration issues
         since the method body pattern-matches on variants that aren't defined
         yet. *)
      let forward_inductives = ref [] in
      let seen_current = ref false in
      List.iter
        (fun (_l, se) ->
          match se with
          | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = fwd_kn; definition = fwd_ind}) ->
            Array.iteri
              (fun j _p ->
                let fwd_ref = GlobRef.IndRef (fwd_kn, j) in
                if globref_equal fwd_ref ind_ref then
                  seen_current := true
                else if !seen_current then
                  forward_inductives := fwd_ref :: !forward_inductives )
              fwd_ind.packets
          | _ -> () )
        !current_structure_decls;
      (* Check if a type references any of the excluded references (type aliases
         or forward inductives) *)
      let excluded_refs = !module_type_aliases @ !forward_inductives in
      let rec refs_excluded ty =
        match ty with
        | Core.Type.Global_app {head = r; type_arguments = args; _} ->
          List.exists (globref_equal r) excluded_refs
          || List.exists refs_excluded args
        | Core.Type.Arrow {parameter = t1; result = t2} -> refs_excluded t1 || refs_excluded t2
        | Core.Type.Meta {contents = Some t} -> refs_excluded t
        | _ -> false
      in
      (* Check if function comes from the same Rocq module as the inductive *)
      let same_module r = ModPath.equal (modpath_of_r r) ind_modpath in
      (* Collect the candidates first, then keep only those the rule about
         calls keeps ([Core_plan.Method_registry.settle_file_calls]). *)
      let eligible = ref [] in
      let consider r body ty =
        if
          same_module r
          && (not (refs_excluded ty))
          && Core_plan.Method_registry.would_register ~func:r ind_ref body ty
        then eligible := (r, body, ty) :: !eligible
      in
      List.iter
        (fun (_l, se) ->
          match se with
          | Core.Module.Structure_item.Declaration d ->
            List.iter
              (fun (fd : Core.Recursion.Definition.t) -> consider fd.entity fd.body fd.type_)
              (Base.Core_util.term_defs d)
          | _ -> () )
        !current_structure_decls;
      (* A call to a method of any type is rendered on its receiver, so only
         a callee that is a method of nothing is left for the rule. *)
      let already_method c =
        Core_plan.Method_registry.lookup (get_method_registry ()) c <> None
      in
      let calls =
        Core_plan.Method_registry.file_calls ind_modpath !current_structure_decls
      in
      let kept =
        Core_plan.Method_registry.settle_file_calls ~already_method
          ~calls:(fun (_, body, _) -> calls body)
          ~ref_of:(fun (r, _, _) -> r)
          (List.rev !eligible)
      in
      (* Newest first: the caller reverses the list it hands
         [gen_ind_header_v2]. *)
      List.rev
        (List.filter_map
           (fun (r, body, ty) -> planned_method_candidate ind_ref r body ty)
           kept)
    in
    let promoted_sft = ref None in
    let rec pp i =
      if i >= Array.length ind.packets then
        []
      else
        let ip = (kn, i) in
        let p = ind.packets.(i) in
        if is_custom (GlobRef.IndRef ip)
           || is_monad (GlobRef.IndRef ip) then
          pp (i + 1)
        else
          (* Get method candidates: first check if set via Core.Module.Structure_item.Module processing,
             otherwise find from sibling declarations in
             current_structure_decls. IMPORTANT: Only use
             find_methods_for_inductive for top-level inductives. For inductives
             nested inside modules, only the eponymous type gets methods. This
             prevents issues like tree inside Priqueue getting methods that
             return priqueue (a sibling type alias not visible from inside
             tree). *)
          let ind_ref = GlobRef.IndRef ip in
          (* Check if ind_ref appears inside any Core.Module.Structure_item.Module in
             current_structure_decls. This detects when an inductive is declared
             inside a submodule. *)
          let is_inside_submodule_decl =
            let rec find_in_module_expr = function
              | Core.Module.Expr.Structure {items = sel'; _} ->
                List.exists
                  (fun (_l', se') ->
                    match se' with
                    | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn'; definition = ind'}) ->
                      let rec check_packets i' =
                        if i' >= Array.length ind'.packets then
                          false
                        else
                          let r = GlobRef.IndRef (kn', i') in
                          globref_equal r ind_ref
                          || check_packets (i' + 1)
                      in
                      check_packets 0
                    | _ -> false )
                  sel'
              | Core.Module.Expr.Functor {body = me; _} -> find_in_module_expr me
              | Core.Module.Expr.Apply {functor_ = me; _} -> find_in_module_expr me
              | Core.Module.Expr.Path _ -> false
            in
            List.exists
              (fun (_l, se) ->
                match se with
                | Core.Module.Structure_item.Module m -> find_in_module_expr m.expr
                | _ -> false )
              !current_structure_decls
          in
          let methods =
            match !eponymous_type_ref with
            | Some epon_ref
              when globref_equal ind_ref epon_ref ->
              !method_candidates
            | _
              when (not scope.in_struct) && not is_inside_submodule_decl
              ->
              (* For top-level inductives only, find methods from sibling
                 declarations *)
              find_methods_for_inductive ind_ref
            | _ ->
              (* Inside a module, non-eponymous inductives: the registry
                 lookup below handles these with proper forward-ref
                 filtering. *)
              []
          in
          (* Also include method candidates from the registry (e.g., Nat::add
             from Corelib.Init.Nat for nat defined in Corelib.Init.Datatypes).
             Deduplicate: skip any that are already in the methods list. Filter
             out methods whose type references forward inductives to avoid
             forward reference errors in C++. *)
          let methods =
            let reg_candidates =
              Core_plan.Method_registry.get_candidates (get_method_registry ()) ind_ref
            in
            if reg_candidates = [] then
              methods
            else
              (* Compute forward inductives relative to this inductive. Use the
                 current structure decls to find inductives defined after this
                 one. *)
              let fwd_inds = ref [] in
              let seen_self = ref false in
              let decl_source = !current_structure_decls in
              List.iter
                (fun (_l, se) ->
                  match se with
                  | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = fwd_kn;
                                                                                 definition = fwd_ind}) ->
                    Array.iteri
                      (fun j _p ->
                        let fwd_ref = GlobRef.IndRef (fwd_kn, j) in
                        if
                          Environ.QGlobRef.equal
                            Environ.empty_env
                            fwd_ref
                            ind_ref
                        then
                          seen_self := true
                        else if !seen_self then
                          fwd_inds := fwd_ref :: !fwd_inds )
                      fwd_ind.packets
                  | _ -> () )
                decl_source;
              let fwd_refs = !fwd_inds in
              let rec candidate_refs_fwd ty =
                match ty with
                | Core.Type.Global_app {head = r; type_arguments = args; _} ->
                  List.exists
                    (globref_equal r)
                    fwd_refs
                  || List.exists candidate_refs_fwd args
                | Core.Type.Arrow {parameter = t1; result = t2} ->
                  candidate_refs_fwd t1 || candidate_refs_fwd t2
                | Core.Type.Meta {contents = Some t} -> candidate_refs_fwd t
                | _ -> false
              in
              let existing = List.map (fun (r, _, _, _) -> r) methods in
              let new_methods =
                List.filter
                  (fun (r, _, ty, _) ->
                    (not
                       (List.exists
                          (globref_equal r)
                          existing ) )
                    && not (candidate_refs_fwd ty) )
                  reg_candidates
              in
              methods @ new_methods
          in
          (* The template parameters: the kept Rocq parameters (before the
             colon).  Indices (after the colon) are erased. *)
          let param_vars = Base.Common.ind_struct_tparams kn ind p in
          let mutual_partners =
            if is_mutual then
              let partners = ref [] in
              for j = Array.length ind.packets - 1 downto 0 do
                if j <> i then begin
                  let pj = ind.packets.(j) in
                  partners :=
                    (names.(j), cnames.(j), pj.constructor_argument_types,
                     pj.constructor_argument_names) :: !partners
                end
              done;
              !partners
            else []
          in
          let decl =
            gen_ind_header_v2 cx
              ~is_mutual
              ~consarg_names:p.constructor_argument_names
              ~mutual_partners
              param_vars
              names.(i)
              cnames.(i)
              p.constructor_argument_types
              (List.rev methods)
              ind.kind
            |> Core_plan.Plan_templates.deapply_plain_struct_tvars
          in
          (* Check if this inductive is being promoted into its module struct.
             When promoted, render fields flat (no wrapping struct) since the
             module struct provides the wrapper. *)
          let is_promoted =
            match !eponymous_promote_ref with
            | Some r -> globref_equal r names.(i)
            | None -> false
          in
          if is_promoted then
            (* A promoted inductive has no struct of its own: the module
               struct it was merged into is its wrapper, so it contributes
               members rather than a nested type. *)
            match decl with
            | Struct s ->
              promoted_sft := Some s.needs_shared_from_this;
              (empty_env (), (Merged_struct_members s : Cpp_ir.Lowered.Decl.t)) :: pp (i + 1)
            | _ ->
              (* Only an enum generates something else, and an enum is never
                 promoted ({!Unit_plan.Module_frame.promoted}). *)
              CErrors.anomaly
                Pp.(str "Crane: the promoted inductive " ++ GlobRef.print names.(i)
                    ++ str " generated no struct.")
          else
            (* DESIGN: Contextual wrapping for inductive definitions - If inside
               a struct/module: generate the inductive directly (no namespace
               wrapper) - If at module scope: wrap in a namespace struct (which
               becomes a struct via Dnspace)

               This allows inductives to nest naturally inside modules while
               maintaining proper scoping at the module level. *)
            let wrapped_decl : Cpp_ir.Lowered.Decl.t =
              match decl with
              | Enum _ -> decl (* Enums don't need namespace wrapper *)
              | _ ->
                if at_namespace_scope then
                  (* Written as one struct with the wrapper when it is the
                     wrapper's sole struct and nothing else of the module was
                     planned into the wrapper. *)
                  let merges =
                    (match decl with Struct _ -> true | _ -> false)
                    && not (Unit_plan.Cpp_state.in_unmerged_wrapper (Core_to_cpp.Lowering_state.unit_context cx) names.(i))
                  in
                  Namespace (Some {ref_ = names.(i); merges}, [decl])
                else decl
            in
            (empty_env (), wrapped_decl) :: pp (i + 1)
    in
    let group = pp 0 in
    (* Inside a struct the cycle does not bite: a nested class's member bodies
       are only compiled once the enclosing class is complete, which is after
       every sibling has been written.  At namespace scope nothing defers
       them, so the members that cross the cycle are written after the whole
       group. *)
    let group, member_defs =
      if not at_namespace_scope then
        (group, [])
      else
        let group = if is_mutual then Member_hoist.split_group group else group in
        (* The other cycle a struct at namespace scope can be in, and the one
           its own layout says nothing about.  A function promoted to a method
           here may have come from a module, and its body may still call that
           module's other functions -- but a module's struct is emitted after
           every datatype, and cannot be moved in front of one it holds by
           value.  Only the body: out-lining leaves the signature where it
           was.

           Not the datatype's own home module, though.  Its wrapper is where
           the datatype itself was hoisted out of, so a member naming a
           sibling there is naming something already written -- and moving
           such a member out costs more than it buys, because the definition
           then has to repeat a return type that named the struct's own
           nested types in class scope. *)
        let home = MutInd.modpath kn in
        let own_nspace_names =
          Array.to_list
            (Array.map
               (fun r -> Some (String.capitalize_ascii (declared_spelling Type r)))
               names )
        in
        let group, defs =
          Member_hoist.split_named ~body_only:true
            ~names:(fun r ->
              let mp = modpath_of_r r in
              (not (ModPath.equal mp home))
              && module_struct_name cx mp <> None
              (* A module path in the table says where the name was written in
                 Rocq, not which struct it ends up in: a function promoted onto
                 a datatype is emitted with that datatype, among the structs
                 this one is already sitting between.  Reaching for the modpath
                 to answer "which struct holds this" is the same mistake the
                 collision wrappers made, where registration and rendering
                 disagreed about where a declaration belonged; it is worth
                 distrusting the modpath here for the same reason. *)
              && is_registered_method r = None
              (* And not the struct this datatype is written inside of.  At
                 namespace scope the inductive is wrapped in a struct named
                 after itself, and a module of that same name is merged into
                 it -- so the callee is a sibling already above us, not a
                 struct still to come. *)
              && not (List.mem (module_struct_name cx mp) own_nspace_names) )
            group
        in
        (group, defs)
    in
    (* Only in a separate extraction, where a type has one unit: two units
       extracted each on its own may both write it, and its members, defined
       [inline] in each header, are then one definition to the linker. *)
    let group, member_defs, apart =
      if not (at_namespace_scope && Base.Table.modular ()) then (group, member_defs, [])
      else
        let group, apart = Member_hoist.split_apart group in
        let member_defs, hoisted_apart = Member_hoist.split_apart member_defs in
        (group, member_defs, apart @ hoisted_apart)
    in
    {decls = forward_decls @ group; member_defs; apart; promoted_sft = !promoted_sft}

(** The step an instance's struct takes before its methods are planned
    and generated, the same in both. *)
let finish_instance_struct = Core_plan.Plan_templates.deapply_plain_struct_tvars

let plan_instance_methods cx r a t =
  Core_to_cpp.Lower_decl.plan_instance_methods cx ~finish:finish_instance_struct r a t

(* Each method of the struct of the instance [r] declared with the head its
   plan gives it, which was made before anything was generated; under
   [CRANE_CHECK_IR] the head it was generated with is checked against it. *)
let planned_methods cx ~minted r (decl : Cpp_ir.Lowered.Decl.t) =
  let planned (m : Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t) : Cpp_ir.Lowered.phase Cpp_ir.Field.Method.t =
    if Base.Probe.checking () then
      Core_plan.Callable_abi.check_instance_method (Core_to_cpp.Lowering_state.callables cx) ~instance:r m.name
        (Core_plan.Callable_abi.of_instance_method ?minted:(List.assoc_opt m.name minted) ~instance:r m);
    let abi = Core_plan.Callable_abi.planned_instance_method (Core_to_cpp.Lowering_state.callables cx) ~instance:r m.name in
    match Core_plan.Callable_abi.receiver abi with
    | Some {params; ret; _} when List.length params = List.length m.params ->
      { m with
        type_params = Core_plan.Callable_abi.declared_head abi;
        return_type = ret;
        params = List.map2 (fun (id, _) t -> (id, t)) m.params params }
    | Some _ | None ->
      CErrors.anomaly
        Pp.(str "the method " ++ Id.print m.name ++ str " of " ++ GlobRef.print r
            ++ str " is generated with other parameters than planned.")
  in
  let rec on_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t = function
    | Struct s ->
      Struct
        { s with
          fields =
            List.map
              (function
                | (Cpp_ir.Field.Method m : Cpp_ir.Lowered.phase Cpp_ir.Field.t), vis, tag ->
                  ((Method (planned m) : Cpp_ir.Lowered.phase Cpp_ir.Field.t), vis, tag)
                | f -> f )
              s.fields }
    | Template (temps, c, d) -> Template (temps, c, on_decl d)
    | d -> d
  in
  on_decl decl

(** What a type class instance becomes: the struct carrying its methods, and
    the [static_assert] that checks the struct against the class's concept.

    An instance is named from wherever the class is used, and a concept check
    cannot be written for a struct that is still a template, so the assert is
    only worth emitting for a ground instance.  Both declarations go to
    namespace scope; an instance declared inside a module is lifted out of the
    module's struct rather than emitted as a member of it. *)
let instance_decls cx r a t =
  let ds_opt, class_ref_opt, concept_args, minted =
    Core_to_cpp.Lower_decl.gen_instance_struct cx r a t
  in
  let ds_opt = Option.map (fun d -> planned_methods cx ~minted r (finish_instance_struct d)) ds_opt in
  let struct_decl =
    match ds_opt with
    | Some ds -> [(empty_env (), ds)]
    | None -> []
  in
  let is_template =
    match (ds_opt : Cpp_ir.Lowered.Decl.t option) with
    | Some (Template _) -> true
    | Some (Struct {type_params = _ :: _; _}) -> true
    | _ -> false
  in
  let static_assert_decl : generated =
    match class_ref_opt with
    | Some class_ref when not is_template ->
      [(empty_env (), Static_assert (Concept_application (class_ref, r, concept_args), None))]
    | _ -> []
  in
  struct_decl @ static_assert_decl

(** What one Core declaration generates, before the file being written
    picks what it writes. *)
type generation =
  | Functions of {
      funs : Core_to_cpp.Lower_decl.generated_fun list;
      lifted : lifted_placement;
    }
  | Header_only of (unit -> header_generation)
      (** Written in the header alone, generated ahead of the files in the
          scope the header writes it in ({!header_entity}). *)
  | Instance of GlobRef.t * Core.Expr.t * Core.Type.t
      (** A type-class instance, written in the header alone and generated
          ahead of both files ({!instance_entity}). *)
  | Nothing

(** Where the helpers lifted out of generated functions are written. *)
and lifted_placement =
  | Inline  (** The header writes each function's helpers in front of it. *)
  | By_element of Cpp_ir.Lowered.Decl.t list
      (** The element places them, as a constant's or a function's are. *)
  | Unwritten  (** A fixpoint inside a template struct writes none. *)

(** Whether the module [module_] is one whose members the header defines
    in a class template ({!Core_plan.Scope_plan.templated}).  Asked of the
    plan, not of the render context: the implementation writes no template,
    and generates what the header does all the same. *)
let in_template cx ~module_ = Core_plan.Scope_plan.templated (Core_to_cpp.Lowering_state.unit_context cx).scopes module_

(** [functions ~module_ ~lifted funs], generated in [module_], with every
    definition filed in the header inside a template struct, which has no
    implementation file. *)
let functions cx ~module_ ~lifted (funs : Core_to_cpp.Lower_decl.generated_fun list) =
  let in_header (g : Core_to_cpp.Lower_decl.generated_fun) =
    match g.entity with
    | Defined (d, _) -> {g with entity = Defined (d, Header)}
    | Declared _ -> g
  in
  let funs = if in_template cx ~module_ then List.map in_header funs else funs in
  Functions {funs; lifted}

(** {2 Generating once}

    The functions generated at a declaration in a module are the same
    whichever file is being written: emission decides nothing the plan has
    not -- {!Driver.Extract_env} checks that no table grows -- and what a
    generation reads beyond its declaration and module is planned
    ({!in_template}, {!Base.Common.end_planning}).  So every function is
    generated once, ahead of both files ({!generating_ahead}), and each
    file's pass takes it from here.  Under [CRANE_CHECK_IR] a pass
    translates it again anyway and checks the two agree. *)

module Node_table = Hashtbl.Make (struct
  type t = Obj.t

  let equal = ( == )
  let hash = Hashtbl.hash
end)

(** What was generated ahead of the files, by the Core node it was
    generated from, with the module it was generated in. *)
let generated : (ModPath.t * Core_to_cpp.Lower_decl.generated_fun list) list Node_table.t =
  Node_table.create 64

let () = Base.State.on_reset Base.State.Unit (fun () -> Node_table.reset generated)

(** What an emission pass over the unit's declarations does with what is
    generated ahead of the files. *)
type mode =
  | Generating  (** generates it, and records it ({!generating_ahead}) *)
  | Regenerating
      (** generates it again, in the reverse order, to check it
          ({!regenerating}): nothing is recorded or claimed *)
  | Peeking
      (** reads it, to plan what the files will write of it ({!peeking}):
          nothing is generated, recorded or claimed *)
  | Rendering  (** a file takes it *)

let mode = ref Rendering

let in_mode m f =
  let outer = !mode in
  mode := m;
  Fun.protect ~finally:(fun () -> mode := outer) f

let generating_ahead f = in_mode Generating f
let regenerating f = in_mode Regenerating f
let peeking f = in_mode Peeking f

(* [compare] rather than [=]: [compare] takes a NaN literal to be equal to
   itself, [=] does not. *)
let same_generation (a : Core_to_cpp.Lower_decl.generated_fun) (b : Core_to_cpp.Lower_decl.generated_fun) =
  compare a.entity b.entity = 0
  && List.equal Id.equal (fst a.env) (fst b.env)
  && Id.Set.equal (snd a.env) (snd b.env)

(** [ahead_once ~module_ ~what ~recorded ~record ~same ?planned ?take ?peek gen]
    is [gen ()] ahead of the files ({!generating_ahead}), recorded
    ([record]) with [module_], the module whose element it is generated as,
    and handed to [planned] to plan what taking it will need.  A file's pass
    takes what was recorded ([recorded ()]) in the same module, handing it
    to [take] -- to claim the
    helpers lifted out of it, or record its entity -- unless it is only
    generating it again to check it ({!regenerating}); under
    [CRANE_CHECK_IR] it generates it again and compares the two with
    [same].  That nothing was recorded there is a walk ahead that missed a
    declaration a render reaches, an anomaly about [what].  While planning,
    it is [gen ()].  Read while {!peeking}, it is what was recorded, handed
    to [peek] for what taking it would give without taking it. *)
let ahead_once cx ~module_ ~what ~recorded ~record ~same ?(planned = ignore) ?(take = Fun.id) ?(peek = Fun.id) gen =
  let generated () = Core_to_cpp.Lowering_state.generating_in cx module_ gen in
  let check v ~again =
    if Sys.getenv_opt "CRANE_CHECK_IR" <> None
      && not (same v (fst (Core_to_cpp.Lowering_state.collecting_lifted cx generated))) then
      CErrors.anomaly
        Pp.(str "Crane: " ++ what () ++ str " was generated differently ahead of the files and " ++ str again)
  in
  let recorded_here () =
    match List.find_map (fun (mp, v) -> if ModPath.equal mp module_ then Some v else None) (recorded ()) with
    | Some v -> v
    | None ->
      CErrors.anomaly
        Pp.(str "Crane: " ++ what () ++ str " was reached while rendering in the module "
            ++ str (ModPath.to_string module_) ++ str " that was not generated ahead of the files there.")
  in
  match (get_phase (), !mode) with
  | Plan, _ -> gen ()
  | Emit, Generating ->
    let v = generated () in
    record ((module_, v) :: recorded ());
    planned v;
    v
  | Emit, Peeking -> peek (recorded_here ())
  | Emit, Regenerating ->
    let v = recorded_here () in
    check v ~again:"again in the reverse order.";
    v
  | Emit, Rendering ->
    let v = recorded_here () in
    let taken = take v in
    check v ~again:"in one of them.";
    taken

(** [in_node_table table node] is the [~recorded] and [~record] of
    {!ahead_once} for what is recorded in [table] by the physical node
    [node]. *)
let in_node_table table node =
  let key = Obj.repr node in
  ( (fun () -> Option.default [] (Node_table.find_opt table key)),
    fun l -> Node_table.replace table key l )

(** {2 Which element of the header places a lifted helper}

    A helper lifted out of several generations is placed by the first of
    them the header writes.  Which one that is is planned in the walk ahead
    of the files, which reaches the header's elements in the order the
    header writes them ({!plan_header_claim}), rather than claimed against
    the helpers the header has placed so far as it reaches them; under
    [CRANE_CHECK_IR] the header still claims them that way and must agree
    ({!header_claim}).  Only the header places an element's helpers. *)

(** The helpers some element of the header places, as planned so far. *)
let header_placed : GlobRef.t list ref = Base.State.cell Base.State.Unit []

(** The helpers the header has placed so far as it takes its elements, under
    [CRANE_CHECK_IR]; emptied as each render begins ({!start_render}). *)
let header_took : GlobRef.t list ref = Base.State.cell Base.State.Unit []

(** The file the render begun last writes ({!start_render}): the header's
    claims are checked as it takes its elements. *)
let rendering : Base.Common.file option ref = Base.State.cell Base.State.Unit None

let start_render ~file =
  header_took := [];
  rendering := Some file

(** [newly_placed placed d] is whether [d] is a helper no element counted in
    [placed] places, counting it placed by this one. *)
let newly_placed placed d =
  match Cpp_ir.Globrefs.declared d with
  | None -> true
  | Some r ->
    (not (List.exists (globref_equal r) !placed)) && (placed := r :: !placed; true)

(** The helpers each generation the header takes places, by the physical
    identity of the generation. *)
let header_claims : Cpp_ir.Lowered.Decl.t list Node_table.t = Node_table.create 64

let () = Base.State.on_reset Base.State.Unit (fun () -> Node_table.reset header_claims)

(** [plan_header_claim key lifted] plans that the generation [key], whose
    bodies lifted [lifted], places those of them no earlier element of the
    header places. *)
let plan_header_claim key lifted =
  Node_table.replace header_claims (Obj.repr key) (List.filter (newly_placed header_placed) lifted)

(* What {!plan_header_claim} planned the generation [key] places, read
   while peeking: nothing is claimed. *)
let planned_claim key =
  match Node_table.find_opt header_claims (Obj.repr key) with
  | Some planned -> planned
  | None -> CErrors.anomaly Pp.(str "Crane: a generation was read whose helpers' placement was not planned.")

(** [header_claim key lifted] is what {!plan_header_claim} planned the
    generation [key] places of [lifted]. *)
let header_claim key lifted =
  match Node_table.find_opt header_claims (Obj.repr key) with
  | Some planned ->
    if Base.Probe.checking () && !rendering = Some Base.Common.Intf then begin
      let claimed = List.filter (newly_placed header_took) lifted in
      if not (List.equal ( == ) planned claimed) then
        Base.Probe.violation "header claims"
          Pp.(str "the header places other helpers at a generation than planned: "
              ++ prlist_with_sep (fun () -> str ", ")
                   (fun d -> Option.cata GlobRef.print (str "?") (Cpp_ir.Globrefs.declared d))
                   claimed
              ++ str " where the plan says "
              ++ prlist_with_sep (fun () -> str ", ")
                   (fun d -> Option.cata GlobRef.print (str "?") (Cpp_ir.Globrefs.declared d))
                   planned )
    end;
    planned
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: a generation was taken whose helpers' placement was not planned.")

(** [generated_once ~module_ ?on_reuse ?on_peek ?planned node gen] is
    {!ahead_once} for the functions generated at the Core node [node] in
    [module_]: a file's pass hands them to [on_reuse] to replay any effect
    generating them had, and a peek hands them to [on_peek]. *)
let generated_once cx ~module_ ?(on_reuse = ignore) ?(on_peek = ignore) ?planned node gen =
  let recorded, record = in_node_table generated node in
  ahead_once cx ~module_ ~what:(fun () -> Pp.str "a function") ~recorded ~record
    ~same:(List.equal same_generation)
    ?planned
    ~take:(fun funs -> on_reuse funs; funs)
    ~peek:(fun funs -> on_peek funs; funs)
    gen

(** Whether the type an alias abbreviates is written in C++, decided ahead
    of the files, by the Core node of the alias. *)
let aliases_written : (ModPath.t * bool) list Node_table.t = Node_table.create 16

let () = Base.State.on_reset Base.State.Unit (fun () -> Node_table.reset aliases_written)

(** [alias_written ~module_ d l t] is {!ahead_once} for whether the type [t]
    over [l] the alias [d] abbreviates is written in C++, asked of the type
    as it would be printed.  Translating the type is generating: a file
    takes the answer. *)
let alias_written cx ~module_ d l t =
  let recorded, record = in_node_table aliases_written d in
  ahead_once cx ~module_ ~what:(fun () -> Pp.str "an alias") ~recorded ~record ~same:Bool.equal (fun () ->
      not (Base.Type_util.has_no_cpp_spelling (Core_to_cpp.Types.cpp_ir_of_core_type cx (empty_env ()) l t)) )

(** [generate scope ~module_ d] is what the Core declaration [d], an
    element of [module_] written in the header scope [scope], generates, for
    whichever file is being written: functions translated once, with their file
    recorded, or declarations only the header writes.  Inline customs,
    projections merged into a struct, and functions emitted as methods
    generate nothing. *)
let generate cx scope ~module_ d =
  (* A method candidate is a registered method
     ({!Core_plan.Method_registry.planned_candidate}). *)
  let skipped r =
    is_eponymous_record_projection r
    || is_suppressed_projection ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) r
    || is_registered_method r <> None
  in
  let group fds =
    match filter_dfix ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) fds with
    | [] -> Nothing
    | fds ->
      functions cx ~module_
        ~lifted:(if in_template cx ~module_ then Unwritten else Inline)
        (generated_once cx ~module_ d (fun () -> gen_dfuns_dual cx fds))
  in
  match d with
  | (Core.Decl.Type_alias {entity = r; _} | Core.Decl.Value {entity = r; _}) when is_any_inline_custom r -> Nothing
  | Core.Decl.Value {entity = r; _} when skipped r -> Nothing
  | Core.Decl.Inductive {entity = kn; definition = ind} -> Header_only (fun () -> ind_header_decls cx scope kn ind)
  (* A singleton class is a concept, declared where concepts are. *)
  | Core.Decl.Type_alias {entity = r; _} when Base.Table.singleton_class_method r <> None ->
    if scope.in_struct || scope.concepts_hoisted then Nothing
    else
      Header_only
        (fun () ->
          declarations_only
            [(empty_env (), gen_typeclass_cpp cx r (Base.Table.get_record_field_bindings r))] )
  | Core.Decl.Type_alias {entity = r; parameters = l; body = t} ->
    ( match t with
    | Core.Type.Erased Core.Erasure_reason.Type_argument -> Nothing (* erased Type aliases *)
    | t when not (alias_written cx ~module_ d l t) ->
      (* An abbreviation for a type that is not written in C++ is not written
         either, asked of the type as it would be printed: [Definition bigE :=
         ioE +' envE] is a [Sum1] of event families that have no C++ name, and
         would give [using bigE = Sum1<, >].  What names the abbreviation was
         for -- an event family -- is erased at every use, so nothing looks
         for it. *)
      Nothing
    | t ->
      Header_only
        (fun () -> declarations_only [(empty_env (), gen_type_alias cx r l (Some t))]) )
  | Core.Decl.Value {entity = r; body = a; type_ = (Core.Type.Global_app {head = ty; _} as t)} when is_monad ty ->
    group (Core.Nonempty.singleton {Core.Recursion.Definition.entity = r; body = a; type_ = t})
  | Core.Decl.Value {entity = r; body = a; type_ = t} when is_typeclass_instance t -> Instance (r, a, t)
  | Core.Decl.Value {entity = r; body = a; type_ = t} ->
    (* The helpers lifted out of the body are the element's to place: those
       no earlier element of the header places ({!plan_header_claim}). *)
    let gen () =
      let (gf_entity, gf_env), gf_lifted =
        Core_to_cpp.Lowering_state.collecting_lifted cx @@ fun () ->
        match gen_decl_for_pp cx r a t with
        | Some ds, env, _ -> (Core_to_cpp.Lower_decl.defined ds, env)
        | None, _, _ when in_template cx ~module_ ->
          let ds, env, _ = gen_decl cx r a t in
          (Defined (ds, Header), env)
        | None, _, _ ->
          (* Not a function: a declaration, and no definition anywhere. *)
          let ds, env = gen_spec cx r a t in
          (Declared ds, env)
      in
      [{Core_to_cpp.Lower_decl.entity = gf_entity; env = gf_env; lifted = gf_lifted}]
    in
    let lifted funs = List.concat_map (fun g -> g.Core_to_cpp.Lower_decl.lifted) funs in
    let claimed = ref None in
    let reuse funs = claimed := Some (header_claim funs (lifted funs)) in
    let peek funs = claimed := Some (planned_claim funs) in
    let funs =
      generated_once cx ~module_ ~planned:(fun funs -> plan_header_claim funs (lifted funs)) ~on_reuse:reuse
        ~on_peek:peek d gen
    in
    let helpers =
      match !claimed with
      | Some helpers -> helpers
      | None -> List.concat_map (fun g -> g.Core_to_cpp.Lower_decl.lifted) funs
    in
    functions cx ~module_ ~lifted:(By_element helpers) funs
  | Core.Decl.Recursive_group fds -> group fds

(** {2 The finished program}

    What a file writes is read from the unit's finished program
    ({!Cpp_passes.Unit_program}), finished ahead of the files; a file's pass
    finishes a declaration again under [CRANE_CHECK_IR] to compare, and
    finds one missing only as an anomaly. *)

let source r = Cpp_passes.Unit_program.Source (Base.Entity_id.of_ref r)

(** [declaration owner n] is the [n]th declaration of [owner]'s generation. *)
let declaration owner n = {Cpp_passes.Unit_program.owner; part = Declaration n}

(** The id of the lifted helper [d] in the unit's program: its own
    generation's only declaration. *)
let helper_id d =
  match Cpp_passes.Unit_program.helper d with
  | Some h -> declaration (Cpp_passes.Unit_program.Generated h.helper_id) 0
  | None -> CErrors.anomaly Pp.(str "Crane: a declaration placed as a lifted helper is not one.")

(** The declaration a generated function finishes. *)
let function_decl (g : Core_to_cpp.Lower_decl.generated_fun) = match g.entity with Defined (d, _) | Declared d -> d

(** The source entity the generated function [g] is: what its declaration is
    about, [fallback] where it says none. *)
let function_ref ~fallback g = Option.default fallback (Cpp_ir.Globrefs.declared (function_decl g))

(** The id of the generated function [g] in the unit's program: its
    entity's ({!function_ref}) only declaration. *)
let function_id ~fallback g = declaration (source (function_ref ~fallback g)) 0

(** The ids of the declarations [ds] of [owner]'s generation, numbered from
    [from]. *)
let numbered ?(from = 0) owner ds = List.mapi (fun i _ -> declaration owner (from + i)) ds

(** [finished_of ~what id d] is the declaration [id] of the unit's
    program ({!Cpp_passes.Unit_program.find_declaration}), finished from [d]. *)
let finished_of cx ~what id d =
  if get_phase () = Plan then
    CErrors.anomaly Pp.(str "Crane: " ++ str what ++ str " was finished while planning.");
  let program = Core_to_cpp.Lowering_state.finished_program cx in
  match Cpp_passes.Unit_program.find_declaration program id with
  | Some f ->
    let ahead = match !mode with Generating | Regenerating -> true | Peeking | Rendering -> false in
    if
      (not ahead)
      && Sys.getenv_opt "CRANE_CHECK_IR" <> None
      && not (Cpp_passes.Unit_program.finishes_as ~check_control:Control_to_cpp.Lower.check_lowered (Core_to_cpp.Lowering_state.unit_context cx) program d
           f.finished)
    then
      CErrors.anomaly
        Pp.(str "Crane: " ++ str what
            ++ str " was finished differently ahead of the files and in one of them.");
    f.finished
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: " ++ str what ++ str " was rendered that was not finished ahead of \
                                         the files.")

(** The function entity of the declaration [id] of the unit's program,
    finished from [d]. *)
let entity_of cx ~what id d = Function_entity.of_finished (finished_of cx ~what id d)

let finished_placed cx (id, d) = finished_of cx ~what:"a lifted declaration" id d

(** The lifted helper [d] under its {!helper_id}. *)
let helper_placed d = (helper_id d, d)

let finished_helper cx d = finished_placed cx (helper_placed d)

let entity_placed cx (id, d) = entity_of cx ~what:"a lifted declaration" id d

let helper_entity cx d = entity_placed cx (helper_placed d)

let helpers_placed ds = List.map helper_placed ds

(** [finished_group ~what ids ds] is [ds], each finished ahead of the files
    under its id in [ids]. *)
let finished_group cx ~what ids (ds : generated) : rendered =
  List.map2 (fun id (env, d) -> (env, finished_of cx ~what id d)) ids ds

(** The ids of the declarations [ds] of the instance [r]. *)
let instance_ids r ds = numbered (source r) ds

(** The instance [r], generated as [ds], finished ahead of the files. *)
let finished_instance cx r ds = finished_group cx ~what:"an instance" (instance_ids r ds) ds

let instance_jobs r (ds : generated) =
  List.map2 (fun id (_, d) -> Cpp_passes.Unit_program.job id d) (instance_ids r ds) ds

let instance_placed r (ds : generated) helpers =
  helpers_placed helpers @ List.combine (instance_ids r ds) (List.map snd ds)

(** The id of the concept of the class [r]. *)
let concept_id r = declaration (source r) 0

let finished_concept cx r d = finished_of cx ~what:"a class concept" (concept_id r) d

(** What finishing [elements], the functions generated for each of a group
    of elements with the entity each falls back to, takes: every definition
    among them, then every declaration. *)
let functions_finishing elements =
  let funs = List.concat_map (fun (fallback, gs) -> List.map (fun g -> (fallback, g)) gs) elements in
  let job (fallback, g) = Cpp_passes.Unit_program.job (function_id ~fallback g) (function_decl g) in
  List.filter_map
    (fun ((_, (g : Core_to_cpp.Lower_decl.generated_fun)) as f) ->
      match g.entity with Defined _ -> Some (job f) | Declared _ -> None )
    funs
  @ List.filter_map
      (fun ((_, (g : Core_to_cpp.Lower_decl.generated_fun)) as f) ->
        match g.entity with Declared _ -> Some (job f) | Defined _ -> None )
      funs

type finished_fun =
  | Finished_definition of Core_to_cpp.Lower_decl.definition_file * Function_entity.t
  | Finished_declaration of Cpp_ir.Lowered.Decl.t

let finalized cx ~fallback (funs : Core_to_cpp.Lower_decl.generated_fun list) =
  List.map
    (fun (g : Core_to_cpp.Lower_decl.generated_fun) ->
      match g.entity with
      | Declared d -> (g, Finished_declaration d)
      | Defined (d, file) ->
        (g, Finished_definition (file, entity_of cx ~what:"a function" (function_id ~fallback g) d)) )
    funs

let finished_declared cx ~fallback g d = finished_of cx ~what:"a declaration" (function_id ~fallback g) d

(** The views of [funs] a file writes, finished: a definition in the file
    that holds it, and in the header a declaration of a definition the
    implementation file holds. *)
let function_views cx ~is_header ~in_struct ~lifted_inline ~fallback scope funs =
  let paired = finalized cx ~fallback funs in
  (* Functions of one group the header defines may call one another, and at
     namespace scope a call is looked up where it is written: a struct sees
     its later members, a namespace does not, and an explicit template
     argument list -- [fmap<T1, T2>(f, fs)] -- rules out finding the callee
     by argument-dependent lookup at instantiation.  So the group is declared
     before its first definition. *)
  let in_header = function Finished_definition (Header, _) -> true | _ -> false in
  let forward =
    is_header
    && (not scope.in_struct)
    && List.length (List.filter (fun (_, f) -> in_header f) paired) > 1
  in
  let declarations =
    if not forward then []
    else
      List.filter_map
        (fun ((g : Core_to_cpp.Lower_decl.generated_fun), f) ->
          match f with
          | Finished_definition (Header, e) -> Some (g.env, Function_entity.declaration e)
          | Finished_definition (Implementation, _) | Finished_declaration _ -> None )
        paired
  in
  declarations
  @ List.concat_map
    (fun ((g : Core_to_cpp.Lower_decl.generated_fun), f) ->
      let with_env d = (g.env, d) in
      let lifted =
        if is_header && lifted_inline then
          List.map (fun d -> (empty_env (), finished_helper cx d)) g.lifted
        else []
      in
      let views =
        match f with
        | Finished_definition (file, e) ->
          ( match (file, is_header) with
          | Header, true ->
            [ with_env
                ( if forward then Function_entity.definition_after_declaration e
                  else Function_entity.definition e ) ]
          | Implementation, false ->
            (* The header declared it. *)
            [with_env (Function_entity.definition_after_declaration e)]
          | Implementation, true -> [with_env (Function_entity.declaration e)]
          | Header, false -> [] )
        | Finished_declaration d ->
          ( match finished_declared cx ~fallback g d with
          | Variable {ref_; type_; constexpr = Ineligible; _} as d
            when (not in_struct) && Unit_plan.Cpp_state.defined_apart ref_ ->
            let declared : Cpp_ir.Resolved.Decl.t = Extern_variable (ref_, type_) in
            [with_env (if is_header then declared else d)]
          | d -> if is_header then [with_env d] else [] )
      in
      lifted @ views )
    paired

(** {2 The generated program}

    Every generation the printer is about to render is recorded as an entity
    of {!Cpp_passes.Unit_program}, and what the printer writes is read back from
    the recorded entity. *)

(** The source entity a Core declaration is: an inductive block by its
    first packet. *)
let decl_entity = function
  | Core.Decl.Inductive {entity = kn; _} -> GlobRef.IndRef (kn, 0)
  | Core.Decl.Type_alias {entity = r; _} | Core.Decl.Value {entity = r; _} -> r
  | Core.Decl.Recursive_group {head; _} -> head.entity

(** [entity r ids helpers] is the generation of [r]: the declarations
    [ids], and the helpers among [helpers]. *)
let entity r ids helpers : Cpp_passes.Unit_program.entity =
  { entity_id = Base.Entity_id.of_ref r;
    declarations = ids;
    helpers = List.filter_map Cpp_passes.Unit_program.helper helpers }

(** [record_entity r ids helpers] records the generation of [r]. *)
let record_entity r ids helpers = Cpp_passes.Unit_program.record (entity r ids helpers)

(** [funs_entities ~fallback funs] is each generated function as the entity
    its declaration is about, [fallback] where it says none. *)
let funs_entities ~fallback (funs : Core_to_cpp.Lower_decl.generated_fun list) =
  List.map
    (fun (g : Core_to_cpp.Lower_decl.generated_fun) -> entity (function_ref ~fallback g) [function_id ~fallback g] g.lifted)
    funs

(** [record_funs ~fallback funs] records {!funs_entities}. *)
let record_funs ~fallback funs =
  List.iter (fun e -> ignore (Cpp_passes.Unit_program.record e)) (funs_entities ~fallback funs)


(** What a file writes for one Core declaration, and the helpers lifted
    out of it that the element places. *)
type element = {
  rendered : rendered;
  helpers : Cpp_ir.Lowered.Decl.t list;
  member_defs : rendered;
}

(** What was generated ahead of the header for each instance, by the
    physical node of its body, with the module it was generated in: its
    declarations, and the helpers lifted out of its methods. *)
let instances_generated : (ModPath.t * (generated * Cpp_ir.Lowered.Decl.t list)) list Node_table.t =
  Node_table.create 16

let () = Base.State.on_reset Base.State.Unit (fun () -> Node_table.reset instances_generated)

(* Whether two generations are the same declarations, each in the same name
   environment, compared as {!same_generation} compares. *)
let same_generated (a : generated) (b : generated) =
  List.equal
    (fun ((ids, avoid), d) ((ids', avoid'), d') ->
      List.equal Id.equal ids ids' && Id.Set.equal avoid avoid' && compare d d' = 0 )
    a b

(** Whether the header writes [r] after the struct of the wrapper module
    [module_], or inside it: a function or constant of the module, which is
    a member of its struct, an inductive of the module written inside that
    struct rather than merged with it, or one of [helpers], which follow
    the struct.  Not a type alias or an instance of the module, which are
    at namespace scope ({!Core_plan.Module_plan.is_global_scope_type}), nor
    a function promoted to a method of some datatype, or a projection
    written as a member of its record, which are written with that type. *)
let written_with_wrapper cx ~module_ ~helpers r =
  let u = Core_to_cpp.Lowering_state.unit_context cx in
  List.exists (fun h -> Option.equal GlobRef.CanOrd.equal (Cpp_ir.Globrefs.declared h) (Some r)) helpers
  || ModPath.equal (modpath_of_r r) module_
     &&
     match r with
     | GlobRef.ConstRef _ ->
       (not (Core_plan.Module_plan.is_global_scope_type u.modules r))
       && is_registered_method r = None
       && not (is_suppressed_projection ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) r)
     | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> Unit_plan.Cpp_state.in_unmerged_wrapper u r
     | GlobRef.VarRef _ -> false

(** Whether the declarations [ds] of an instance lifted out of the wrapper
    module [module_] name anything written inside or after the module's
    struct ({!written_with_wrapper}).  The members a forward declaration
    answers for -- a method's body, defined out of line -- are not asked:
    only what the struct itself needs complete. *)
let names_wrapper cx ~module_ ~helpers (ds : generated) =
  let found = ref false in
  List.iter
    (fun (_, d) ->
      match (d : Cpp_ir.Lowered.Decl.t) with
      | Member_definition _ -> ()
      | d ->
        Cpp_ir.Globrefs.iter
          (fun r -> if written_with_wrapper cx ~module_ ~helpers r then found := true)
          (Member_hoist.declared_only d) )
    ds;
  !found

(** An instance lifted out of the wrapper module [module_] is written ahead
    of the module's struct, so that the module's functions can name its
    members -- [static uint64_t f(const E<i::T> &x);] needs [i] complete,
    which a forward declaration is not -- as an instance declared inside a
    module is nested in the module's struct ahead of the functions after it.
    A method whose body calls one of the module's functions, or a helper
    lifted out of it, is then left as a declaration in the struct and
    defined after the module's ({!Member_hoist.split_named}).  When even
    that leaves the struct naming something written with the module, the
    instance stays after the module's struct, whole: the struct writes
    nothing out of line then. *)
let ahead_of_wrapper cx ~module_ ~helpers (ds : generated) : generated =
  let structs, defs =
    Member_hoist.split_named ~body_only:true ~names:(written_with_wrapper cx ~module_ ~helpers) ds
  in
  if names_wrapper cx ~module_ ~helpers structs then ds else structs @ defs

let precedes_wrapper cx ~module_ ~helpers ds = not (names_wrapper cx ~module_ ~helpers ds)

(** [instance_entity r a t] is the instance [r], of body [a] and type [t],
    generated ({!instance_decls}) and recorded as the entity [r], with the
    helpers lifted out of its methods, which come before it.  It is
    generated ahead of the files, like a function ({!generated_once}), and
    taken from there by the header.  [lifted] when the instance is lifted
    out of a wrapper module's struct ({!ahead_of_wrapper}). *)
let instance_entity ?(lifted = false) cx ~module_ r a t =
  let recorded, record = in_node_table instances_generated a in
  ahead_once cx ~module_
    ~what:(fun () -> Pp.(str "the instance " ++ GlobRef.print r))
    ~recorded ~record
    ~same:(fun (ds, _) (ds', _) -> same_generated ds ds')
    ~planned:(fun ((_, lifted) as v) -> plan_header_claim v lifted)
    ~take:(fun ((ds, lifted) as v) ->
      let helpers = header_claim v lifted in
      ignore (record_entity r (instance_ids r ds) helpers);
      (ds, helpers) )
    ~peek:(fun ((ds, _) as v) -> (ds, planned_claim v))
    (fun () ->
      let ds, helpers = Core_to_cpp.Lowering_state.collecting_lifted cx (fun () -> instance_decls cx r a t) in
      ((if lifted then ahead_of_wrapper cx ~module_ ~helpers ds else ds), helpers) )

(** {2 The header's scope of a module} *)

let header_scopes : header_scope ModPath.Map.t ref = Base.State.cell Base.State.Unit ModPath.Map.empty

let plan_header_scope mp scope = header_scopes := ModPath.Map.add mp scope !header_scopes

let header_scope mp = ModPath.Map.find_opt mp !header_scopes

(* The header scope planned for [mp]; an anomaly if none was. *)
let planned_header_scope mp =
  match header_scope mp with
  | Some scope -> scope
  | None ->
    CErrors.anomaly
      Pp.(str "Crane: the module " ++ str (ModPath.to_string mp) ++ str " has no planned header scope.")

(* The position at file scope of the header from which an element of the
   module [mp] is written, as planned. *)
let header_element_position u plans mp =
  let {in_struct; concepts_hoisted} = planned_header_scope mp in
  { (file_start u plans Intf) with
    in_struct = in_struct;
    concepts_hoisted = concepts_hoisted;
    in_template = Core_plan.Scope_plan.templated u.Unit_plan.Context.scopes mp }

type concept_placement = Unit_plan.Cpp_state.concept_placement = Ahead_of_struct | After_struct | At_file_scope

type concept_plan = Unit_plan.Cpp_state.concept_plan = {
  placements : (held_concept * concept_placement) list;
  held_back : held_concept list;
}

let plan_concepts ~nested ~classes ~modtypes =
  let place (c, names_member) =
    (c, if nested then At_file_scope else if names_member then After_struct else Ahead_of_struct)
  in
  let classes' = List.map place classes in
  { placements = classes' @ List.map place modtypes;
    (* A module type's concept naming a member is held back from the
       struct's body even where the concept goes to file scope; a class's
       is held back only where it follows the struct. *)
    held_back =
      List.filter_map (fun (c, p) -> if p = After_struct then Some c else None) classes'
      @ List.filter_map (fun (c, names_member) -> if names_member then Some c else None) modtypes }

let equal_concept_plan a b =
  List.equal (fun (c, p) (c', p') -> held_concept_equal c c' && p = p') a.placements b.placements
  && List.equal held_concept_equal a.held_back b.held_back

let concept_placement plan c =
  match List.find_opt (fun (c', _) -> held_concept_equal c c') plan.placements with
  | Some (_, p) -> p
  | None -> CErrors.anomaly Pp.(str "Crane: a concept was written whose placement was not planned.")

(* The visibility planned for the body of [mp]; an anomaly if none was. *)
let planned_visibility (u : Unit_plan.Context.t) mp =
  match Core_plan.Scope_plan.visibility u.scopes mp with
  | Some v -> v
  | None ->
    CErrors.anomaly Pp.(str "Crane: the module " ++ str (ModPath.to_string mp) ++ str " has no planned visibility.")

(* The position a declaration spelled [spelling] is written at in [file],
   a function of the plan alone: nothing installed around it reaches it. *)
let spelling_position_in u plans ~file spelling =
  let element mp c = {c with module_ = Some mp; visibility = Some (planned_visibility u mp)} in
  match ((file : Base.Common.file), (spelling : Cpp_ast.spelling)) with
  | Intf, Element_of mp -> element mp (header_element_position u plans mp)
  | Intf, Member_of mp -> element mp {(header_element_position u plans mp) with in_struct = true}
  (* The implementation writes every element of a module at file scope:
     what it defines out of line is qualified by the scope its plan gives
     it ({!Core_plan.Scope_plan.of_declaration}). *)
  | Impl, Element_of mp -> element mp (file_start u plans Impl)
  | Impl, Member_of mp ->
    CErrors.anomaly
      Pp.(str "Crane: the implementation writes a member of the struct of " ++ str (ModPath.to_string mp)
          ++ str ", which it does not write.")
  (* A synthesised template is written where it is declared, whatever is
     around it. *)
  | _, Template_in declared ->
    Leaf_plan.ctor_alias_render_ctx (file_start u plans file) declared

(* [k] of the position of [spelling] in [file]. *)
let spelling_position cx ~file spelling =
  spelling_position_in (Core_to_cpp.Lowering_state.unit_context cx)
    (Core_to_cpp.Lowering_state.plans cx) ~file spelling

let at_spelling cx ~file spelling k = k (spelling_position cx ~file spelling)

(* The live name of [key] at [frame] inside the position of [spelling] in
   [file], noting it as written. *)
let head_resolver_at cx ~file spelling frame key =
  at_spelling cx ~file spelling (fun ctx -> Unit_plan.Cpp_names.at_frame ctx frame (fun ctx -> Unit_plan.Cpp_names.live_value ctx key))

(* A declaration's names are noted as written where it is printed, which
   names them again under CRANE_CHECK_IR ({!Unit_plan.Cpp_names.checked}); a struct's
   head is printed as resolved, so its names are noted here. *)
let resolver_at cx ~file spelling frame key =
  Base.Common.without_noting_written_files (fun () -> head_resolver_at cx ~file spelling frame key)

(* The names a declaration asks resolution for: those its leaves print and
   those its concepts name. *)
let requested cx d =
  let u = Core_to_cpp.Lowering_state.unit_context cx in
  Leaf_plan.unprinted_names u d @ Concepts.names_requested cx u d

let resolve_tree cx ~file t =
  Base.Common.without_noting_written_files (fun () ->
      Cpp_ast.resolve_tree ~requested:(requested cx) ~resolve:(resolver_at cx ~file)
        ~resolve_head:(head_resolver_at cx ~file) t )

let resolve cx ~file = Cpp_ast.resolve ~requested:(requested cx) ~resolve:(resolver_at cx ~file)
  ~resolve_head:(head_resolver_at cx ~file)

let names_into_a_struct_as_written cx ~file spelling decl =
  let names = Unit_plan.Cpp_resolution.resolve (resolver_at cx ~file spelling) (requested cx (Declaration {env = empty_env ();
                                                                                           decl})) in
  at_spelling cx ~file spelling (fun ctx -> Leaf_plan.resolved_names_into_a_struct ctx names decl)

let write_prepared u plans ~file spelling leaf =
  let ctx = spelling_position_in u plans ~file spelling in
  Leaf_plan.print_unprinted ctx ~modtype_concept:Concepts.pp_modtype_concept
    ~assertion:Concepts.pp_assertion leaf

let write_unprinted cx ~file =
  write_prepared (Core_to_cpp.Lowering_state.unit_context cx)
    (Core_to_cpp.Lowering_state.plans cx) ~file

type group = {source : ModPath.t; declarations : rendered}
type section = group list

let render_section ctx (groups : section) =
  List.map
    (fun {source; declarations} ->
      Cpp_ast.elements ~source
        (Cpp_ast.concat Pp.fnl
          (List.map (fun (env, d) -> Leaf_plan.unprinted ctx ~module_:source env d) declarations)) )
    groups

(** The concept of each class, generated ahead of the files in the module
    declaring it, by the class. *)
let concepts_generated : (ModPath.t * Cpp_ir.Lowered.Decl.t) list Core.Ref.User.Tbl.t = Core.Ref.User.Tbl.create 16

let () = Base.State.on_reset Base.State.Unit (fun () -> Core.Ref.User.Tbl.reset concepts_generated)

(** [concept r fields] is the concept of the class [r], of fields [fields]:
    generated ahead of the files ({!generating_ahead}) and taken from there
    by the header, which generates it again under [CRANE_CHECK_IR] to
    compare. *)
let concept cx ~module_ r fields =
  ahead_once cx ~module_
    ~what:(fun () -> Pp.(str "the concept of " ++ GlobRef.print r))
    ~recorded:(fun () -> Option.default [] (Core.Ref.User.Tbl.find_opt concepts_generated r))
    ~record:(Core.Ref.User.Tbl.replace concepts_generated r)
    ~same:(fun d d' -> compare d d' = 0)
    (fun () -> Core_to_cpp.Lower_decl.gen_typeclass_cpp cx r fields)

(** The concept of each module type, generated ahead of the files where
    the header writes it, by the module type's path. *)
let modtype_concepts_generated : (ModPath.t * Cpp_ast.Modtype_concept.t) list ModPath.Map.t ref =
  Base.State.cell Base.State.Unit ModPath.Map.empty

(** [modtype_concept path ~params mt] is the concept of the module type
    [mt] at [path], over the functor parameters [params]: generated ahead of
    the files and taken from there by the header ({!ahead_once}). *)
let modtype_concept cx ~module_ path ~params mt =
  ahead_once cx ~module_
    ~what:(fun () -> Pp.(str "the concept of the module type " ++ str (ModPath.to_string path)))
    ~recorded:(fun () -> Option.default [] (ModPath.Map.find_opt path !modtype_concepts_generated))
    ~record:(fun l -> modtype_concepts_generated := ModPath.Map.add path l !modtype_concepts_generated)
    ~same:(fun c c' -> compare c c' = 0)
    (fun () -> Core_to_cpp.Concept.generate cx ~params mt)

(** The methods of each eponymous record, generated ahead of the files with
    the helpers lifted out of them, by the record. *)
let record_methods_generated :
    (ModPath.t * (Cpp_ir.Lowered.phase Cpp_ir.Field.member list * Cpp_ir.Lowered.Decl.t list)) list
    Core.Ref.User.Tbl.t =
  Core.Ref.User.Tbl.create 8

let () = Base.State.on_reset Base.State.Unit (fun () -> Core.Ref.User.Tbl.reset record_methods_generated)

(** [record_methods r vars candidates] is the methods the eponymous record
    [r], of variables [vars], is given, made of [candidates], with the
    helpers lifted out of them: generated ahead of the files, and taken from
    there by the header ({!ahead_once}). *)
let record_methods cx ~module_ r vars candidates =
  ahead_once cx ~module_
    ~what:(fun () -> Pp.(str "the methods of the record " ++ GlobRef.print r))
    ~recorded:(fun () -> Option.default [] (Core.Ref.User.Tbl.find_opt record_methods_generated r))
    ~record:(Core.Ref.User.Tbl.replace record_methods_generated r)
    ~same:(fun (fields, _) (fields', _) -> compare fields fields' = 0)
    ~planned:(fun ((_, lifted) as v) -> plan_header_claim v lifted)
    ~take:(fun ((fields, lifted) as v) -> (fields, header_claim v lifted))
    (fun () ->
      Core_to_cpp.Lowering_state.collecting_lifted cx (fun () -> Core_to_cpp.Lower_decl.gen_record_methods cx r vars candidates) )

(** The C++ types of each eponymous record's fields, converted ahead of the
    files, by the record. *)
let record_field_types_generated : (ModPath.t * Cpp_ir.Resolved.Type.t list) list Core.Ref.User.Tbl.t =
  Core.Ref.User.Tbl.create 8

let () = Base.State.on_reset Base.State.Unit (fun () -> Core.Ref.User.Tbl.reset record_field_types_generated)

(** [record_field_types r vars fields] is the C++ type of each of the fields
    [fields] of the eponymous record [r], of variables [vars], as the header
    writes them in the struct [r] is merged into: converted and instantiated
    ({!Cpp_passes.Erasure.instantiate_type}) and resolved ahead of the files, and
    taken from there by the header
    ({!ahead_once}) -- so what plans from them reads the types the header
    writes. *)
let record_field_types cx ~module_ r vars (fields : Core.Record.Field.t list) =
  ahead_once cx ~module_
    ~what:(fun () -> Pp.(str "the field types of the record " ++ GlobRef.print r))
    ~recorded:(fun () -> Option.default [] (Core.Ref.User.Tbl.find_opt record_field_types_generated r))
    ~record:(Core.Ref.User.Tbl.replace record_field_types_generated r)
    ~same:(fun tys tys' -> compare tys tys' = 0)
    (fun () ->
      List.map
        (fun (f : Core.Record.Field.t) ->
          Cpp_passes.Pipeline.resolve_type ~what:"a record field type"
            (Cpp_passes.Erasure.instantiate_type (Core_to_cpp.Lowering_state.unit_context cx)
               (Core_to_cpp.Types.cpp_ir_of_core_type cx (empty_env ()) vars f.type_)) )
        fields )

(** Every module type's concept generated ahead of the files. *)
let generated_concepts () =
  ModPath.Map.fold (fun _ generated acc -> List.map snd generated @ acc) !modtype_concepts_generated []

(** The types of every eponymous record's fields converted ahead of the
    files. *)
let generated_record_field_types () =
  Core.Ref.User.Tbl.fold
    (fun _ generated acc -> List.concat_map snd generated @ acc)
    record_field_types_generated []

(** The struct members the methods [fields] of the eponymous record [r],
    of variables [vars], are finished as. *)
let record_methods_decl r vars fields : Cpp_ir.Lowered.Decl.t =
  Merged_struct_members
    { ref_ = r;
      fields;
      type_params = Cpp_ir.Build.typenames vars;
      constraint_ = None;
      needs_shared_from_this = false }

(** The id of the methods of the eponymous record [r]. *)
let record_methods_id r = {Cpp_passes.Unit_program.owner = source r; part = Methods}

let record_methods_finishing r vars fields =
  Cpp_passes.Unit_program.job (record_methods_id r) (record_methods_decl r vars fields)

let finished_record_methods cx r vars fields =
  finished_of cx ~what:"an eponymous record's methods" (record_methods_id r) (record_methods_decl r vars fields)

(** What was generated ahead of the header for each declaration it writes
    alone, by the declaration's physical node, with the module it was
    generated in: its generation, and the helpers lifted out of it. *)
let headers_generated : (ModPath.t * (header_generation * Cpp_ir.Lowered.Decl.t list)) list Node_table.t =
  Node_table.create 64

let () = Base.State.on_reset Base.State.Unit (fun () -> Node_table.reset headers_generated)

(* Whether the header generated [d] in the module [module_]. *)
let header_generated ~module_ d =
  let recorded, _ = in_node_table headers_generated d in
  List.exists (fun (mp, _) -> ModPath.equal mp module_) (recorded ())

let same_header_generation a b =
  same_generated a.decls b.decls
  && same_generated a.member_defs b.member_defs
  && same_generated a.apart b.apart
  && a.promoted_sft = b.promoted_sft

(** The ids of what [d], generated as [g], writes: its member definitions,
    its declarations, then the definitions the implementation writes. *)
let header_ids d (g : header_generation) =
  let owner = source (decl_entity d) in
  let first_decl = List.length g.member_defs in
  let first_apart = first_decl + List.length g.decls in
  ( numbered owner g.member_defs,
    numbered ~from:first_decl owner g.decls,
    numbered ~from:first_apart owner g.apart )

(** Every declaration {!header_ids} numbers. *)
let header_declarations d g =
  let member_defs, decls, apart = header_ids d g in
  member_defs @ decls @ apart

(** [header_entity d gen] is what the declaration [d] generates for the
    header ([gen ()]), with the helpers lifted out of it, recorded as the
    entity [d] is.  It is generated ahead of the files, in the scope the
    header writes the module in ({!header_scope}), like an instance
    ({!instance_entity}), and taken from there by the header. *)
let header_entity cx ~module_ d gen =
  let recorded, record = in_node_table headers_generated d in
  ahead_once cx ~module_
    ~what:(fun () -> GlobRef.print (decl_entity d))
    ~recorded ~record
    ~same:(fun (g, _) (g', _) -> same_header_generation g g')
    ~planned:(fun ((_, lifted) as v) -> plan_header_claim v lifted)
    ~take:(fun ((g, lifted) as v) ->
      let helpers = header_claim v lifted in
      ignore (record_entity (decl_entity d) (header_declarations d g) helpers);
      (g, helpers) )
    ~peek:(fun ((g, _) as v) -> (g, planned_claim v))
    (fun () -> Core_to_cpp.Lowering_state.collecting_lifted cx gen)

let finished_header cx ids ds = finished_group cx ~what:"a header declaration" ids ds

(** What [d] generates, at the position the header writes an element of
    [module_] at, as planned ({!header_scope}): what an inductive or an
    alias generates, the header alone writes. *)
let generate_in_scope cx ~module_ d k = k (generate cx (planned_header_scope module_) ~module_ d)

type ahead = {
  entities : Cpp_passes.Unit_program.entity list;
  functions : Cpp_ir.Lowered.Decl.t list;
  finishing : Cpp_passes.Unit_program.job list;
  helpers : Cpp_ir.Lowered.Decl.t list;
  handed_on : Cpp_passes.Unit_program.job list;
}

let nothing_ahead = {entities = []; functions = []; finishing = []; helpers = []; handed_on = []}

let functions_ahead elements =
  let funs = List.concat_map snd elements in
  { entities = List.concat_map (fun (fallback, gs) -> funs_entities ~fallback gs) elements;
    functions =
      List.filter_map
        (fun (g : Core_to_cpp.Lower_decl.generated_fun) ->
          match g.entity with Defined (d, _) -> Some d | Declared _ -> None )
        funs;
    finishing = functions_finishing elements;
    helpers = List.concat_map (fun (g : Core_to_cpp.Lower_decl.generated_fun) -> g.lifted) funs;
    handed_on = [] }

let generate_ahead cx ~module_ d =
  generate_in_scope cx ~module_ d @@ function
  | Functions {funs; _} -> functions_ahead [(decl_entity d, funs)]
  | Instance (r, a, t) ->
    let ds, helpers = instance_entity cx ~module_ r a t in
    { nothing_ahead with
      entities = [entity r (instance_ids r ds) helpers];
      finishing = instance_jobs r ds;
      helpers }
  | Header_only gen ->
    let g, lifted = header_entity cx ~module_ d gen in
    let member_def_ids, decl_ids, apart_ids = header_ids d g in
    let jobs ids ds = List.map2 (fun id (_, decl) -> Cpp_passes.Unit_program.job id decl) ids ds in
    { nothing_ahead with
      entities = [entity (decl_entity d) (member_def_ids @ decl_ids @ apart_ids) lifted];
      finishing = jobs member_def_ids g.member_defs @ jobs decl_ids g.decls @ jobs apart_ids g.apart }
  | Nothing -> nothing_ahead

let regenerate_ahead cx ~module_ d =
  regenerating @@ fun () ->
  generate_in_scope cx ~module_ d @@ function
  | Instance (r, a, t) -> ignore (instance_entity cx ~module_ r a t : generated * Cpp_ir.Lowered.Decl.t list)
  | Header_only gen -> ignore (header_entity cx ~module_ d gen : header_generation * Cpp_ir.Lowered.Decl.t list)
  | Functions _ | Nothing -> ()

(* What the header ([is_header]) or the implementation writes for [d] at
   [ctx], taken from what was generated ahead of the files.  Functions are
   recorded as entities unless only peeking. *)
let decls_for cx ~is_header ctx ~module_ d =
  let scope = scope_at ctx in
  match generate cx scope ~module_ d with
  | Functions {funs; lifted} ->
    if !mode <> Peeking then record_funs ~fallback:(decl_entity d) funs;
    let lifted_inline, helpers =
      match lifted with
      | Inline -> (true, [])
      | By_element helpers -> (false, helpers)
      | Unwritten -> (false, [])
    in
    { rendered = function_views cx ~is_header ~in_struct:(planned_header_scope module_).in_struct ~lifted_inline
        ~fallback:(decl_entity d) scope funs;
      helpers;
      member_defs = [] }
  | Header_only gen when is_header ->
    let g, helpers = header_entity cx ~module_ d gen in
    let member_def_ids, decl_ids, _ = header_ids d g in
    { rendered = finished_header cx decl_ids g.decls; helpers; member_defs = finished_header cx member_def_ids
      g.member_defs }
  | Instance (r, a, t) when is_header ->
    let ds, helpers = instance_entity cx ~module_ r a t in
    { rendered = finished_instance cx r ds; helpers; member_defs = [] }
  (* The header takes the generation and claims its helpers; the
     implementation writes the definitions the header left out.  Where the
     header generated nothing of [d], as of a class whose concept is
     declared ahead of its module, neither does the implementation. *)
  | Header_only gen when header_generated ~module_ d ->
    let g, _ = peeking (fun () -> header_entity cx ~module_ d gen) in
    let _, _, apart_ids = header_ids d g in
    { rendered = finished_group cx ~what:"a member's definition" apart_ids g.apart; helpers = []; member_defs = [] }
  | Header_only _ | Instance _ | Nothing -> { rendered = []; helpers = []; member_defs = [] }

let impl_decls cx = decls_for cx ~is_header:false
let header_decls cx = decls_for cx ~is_header:true

(** What the header writes for the declaration [d] and the helpers it
    places, read off what was generated ahead of the files without taking
    it: nothing is recorded or claimed. *)
let header_element_ahead cx ctx ~module_ d = peeking (fun () -> header_decls cx ctx ~module_ d)

(** What the implementation writes for the declaration [d], read off what
    was generated ahead of the files without taking it. *)
let impl_element_ahead cx ctx ~module_ d = peeking (fun () -> impl_decls cx ctx ~module_ d)

let promoted_shared_from_this cx ctx ~module_ d =
  peeking @@ fun () ->
  match generate cx (scope_at ctx) ~module_ d with
  | Header_only gen -> (fst (header_entity cx ~module_ d gen)).promoted_sft = Some true
  | Functions _ | Instance _ | Nothing -> false
