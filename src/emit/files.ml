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

(** Top-level C++ extraction driver.

    Ahead of both files: the structure analysis ({!prepare_structure}), the
    plans rendering reads (the [plan_*] functions), and the walk that
    generates every declaration and finishes it into CppIR in the unit's
    program ({!generate_ahead}).  Per file: module types as concepts, the
    structure elements of each module, the wrapper modules' header and
    implementation views ({!pp_wrapper_module_dual}), and the assembly of
    the CppAST translation unit that is scheduled, resolved and printed
    ({!prepare_file}, entry points {!prepare_impl} and
    {!prepare_intf}).  Lower-level work is delegated to:
    {ul
    {- {!Unit_plan.Cpp_state}: per-unit render state and plans;}
    {- {!Unit_plan.Cpp_names}: name resolution and qualification;}
    {- {!Leaf_plan} and {!Print}: what a CppIR leaf asks of
       resolution and scheduling, and its printing;}
    {- {!Concepts}: module-type concepts as text;}
    {- {!Entities}: which C++ declarations a Core declaration becomes.}} *)

open Pp
open Util
open Names
open ModPath
open Base.Table
open Base.Common
open Core_to_cpp.Lower_decl
open Unit_plan.Cpp_state
open Unit_plan.Cpp_names
open Print
open Entities

(** Whether the concept [d] of a type class declared in the module [mp]
    names one of the module's own members, and so cannot be declared ahead
    of the module's struct.  Asked of the concept generated, not of its
    text: a class it names is not a member, since its concept is declared
    outside every struct too. *)
let concept_names_member mp d =
  let names = ref false in
  Cpp_ir.Globrefs.iter
    (fun r ->
      if ModPath.Set.mem mp (Base.Table.prefixes_mp (modpath_of_r r)) && not (Base.Table.is_typeclass r) then
        names := true )
    d;
  !names

(** Try to extract a named concept from a module type.

    Strips [Core.Module.Type.Refined] constraints (which have no C++ concept equivalent) and
    [Core.Module.Type.Functor] parameter layers, looking for an [Core.Module.Type.Path] that references an
    already-defined concept.  Returns [None] for anonymous inline signatures
    ([Core.Module.Type.Signature]).

    This is important for functor parameters like
    [c' : C b' with Module a := A_instance].  Rocq's extraction expands
    [Core.Module.Expr.Apply] (module type application) into an inline [Core.Module.Type.Signature], losing the
    reference to the named concept [C].  Without this helper,
    [pp_module_type] would inline the concept body into the template
    parameter list, producing garbled C++. *)
let rec concept_of_mt = function
  | Core.Module.Type.Path kn -> Some kn
  | Core.Module.Type.Refined {base = mt; _} -> concept_of_mt mt
  | Core.Module.Type.Functor {result = mt'; _} -> concept_of_mt mt'
  | Core.Module.Type.Signature _ -> None

(** The concept an enclosing struct holds back that makes it hold back
    [a]. *)
let held_concept_of (a : Cpp_ast.assertion) =
  match a.concept with Of_module_type c -> Modtype c.module_type | Of_class c -> Class c.global

(** The assertion that the module [mp] satisfies the concept of its module
    type [mty], written at the position [ctx], and the assertions it holds
    back.  When that concept is one the enclosing struct holds back, so is
    the assertion: the concept is not declared yet. *)
let concept_assertion ctx mp mty =
  match concept_of_mt mty with
  | None -> (Cpp_ast.empty, [])
  | Some mt_mp ->
    let a = {Cpp_ast.concept = Of_module_type (Cpp_ast.concept_ref mt_mp); subject = Module (Cpp_ast.module_ref mp)} in
    if concept_held_back ctx (held_concept_of a) then (Cpp_ast.empty, [a]) else (Cpp_ast.assertion a, [])

(** Render a functor parameter as a C++ template parameter, written at the
    position [ctx].

    Strategy:
    - If a named concept can be extracted from the module type via
      {!concept_of_mt}, emit [ConceptName param_name].
    - Otherwise emit [typename param_name] (unconstrained type parameter).
      {!concept_of_mt} declines only for [Core.Module.Type.Signature], and an anonymous
      signature's requirement lines are not a constraint expression: they
      belong inside a named concept, not in a template parameter list. *)
let template_param ctx (mbid, mt) : Cpp_ast.template_param =
  let param = Cpp_ast.module_ref (MPbound mbid) in
  match concept_of_mt mt with
  (* A concept the enclosing struct holds back is declared after it, so a
     functor inside it takes its parameter unconstrained, as a class concept
     held back does. *)
  | Some mt_mp when concept_held_back ctx (Modtype mt_mp) -> Typename (Module_parameter param)
  | Some mt_mp ->
    Constrained
      {concept = Cpp_ast.concept_ref mt_mp; args = List.map Cpp_ast.module_ref (concept_extra_args mt_mp); param}
  | None -> Typename (Module_parameter param)

(** The functor application [me], its arguments in order.  Rocq applies a
    functor to paths only ({!Driver.Extract_env.extract_mexpr}), and only a path
    or an application is applied. *)
let application_of me =
  let rec flatten args = function
    | Core.Module.Expr.Apply {functor_ = g; argument = Core.Module.Expr.Path arg} ->
      flatten (Cpp_ast.module_ref arg :: args) g
    | Core.Module.Expr.Path functor_ -> {Cpp_ast.functor_ = Cpp_ast.module_ref functor_; args}
    | _ -> CErrors.anomaly (Pp.str "Crane: a functor application whose functor or argument is not a path.")
  in
  flatten [] me

(** [plain_struct name] is the head of the struct [name], which is no
    template and derives from nothing. *)
let plain_struct name = {Cpp_ast.template = []; name; base = None}

(** [module_struct mp] is the head of the struct the module [mp] is written
    as, which is no template and derives from nothing. *)
let module_struct mp = plain_struct (Module_struct (Cpp_ast.declared_module mp))

(** The name of the lifted helper a declaration defines, if it defines one.

    Asking {!Base.Lifted.of_ref} rather than matching the shape of the name is what
    keeps an ordinary [Dfun] whose reference happens to be a [VarRef] -- a
    record field accessor, a [make] factory -- from being taken for a
    helper. *)
let rec lifted_decl_key : Cpp_ir.Lowered.Decl.t -> _ = function
  | Template (_, _, inner) -> lifted_decl_key inner
  | Function {path = {outer = r, []; inner = []}; _} -> Option.map Base.Lifted.name (Base.Lifted.of_ref r)
  | _ -> None

(** Whether a rendering writes a qualifier into a struct or a template
    parameter, read from the kinds its names were tagged with as they were
    written ({!Base.Cpp_name.written}). *)
let names_into_a_struct (doc : Pp.t) : bool = List.exists Leaf_plan.writes_into_a_struct (Base.Cpp_name.written doc)

(** Whether [spec] may be emitted at the top of the file, above every
    definition in it.

    A declaration needs the types in its signature {e declared}, not complete,
    which is what lets one naming [Nat] precede [Nat]'s own definition.  Naming
    [List::list] is a different act: it is name lookup {e into} [List], and
    that needs [List] complete.  A forward declaration cannot supply it, so no
    position above the structs is legal for such a signature and the honest
    answer is to leave it where it is.

    The question is about what is written, and is asked of the declaration's
    types through the heads the type printer writes them with
    ({!Leaf_plan.resolved_names_into_a_struct}), each qualifier with what it
    is.  The IR node alone cannot answer: [Nat] and [List::list] are both
    [Tnamespace], which means "an inductive's own scope", not "inside a module
    struct".  Nor can the tables behind the printer, taken one at a time --
    whether a qualifier is written is settled by a chain of them (is the
    module a wrapper, is the type nonetheless emitted at global scope, is it
    an eponymous record, an enum, a local inductive), and any single one of
    them is a second opinion; two such opinions have already been wrong here.
    The heads are not one: they are what the printer writes from.  They are
    asked where [spec] is written, an element of [module_] the header writes,
    of the names resolution settles there ({!Entities.names_into_a_struct_as_written}),
    not wherever the helper happens to be placed from.  Under
    [CRANE_CHECK_IR] the answer must agree with the qualifiers the
    declaration writes printed there, read back from their tags
    ({!names_into_a_struct}).

    A namespace needs nothing complete: naming into one asks only that the
    name be declared, which is all a declaration asks of an unqualified name
    too.  So a library's namespace ([std::], [crane::]), whose headers are
    included above everything, a file's under separate extraction, and the
    global one ([::Nat]) all pass.  A struct is refused, and so is a
    dependent [M::t], which needs no completeness but costs only a missed
    hoist to refuse.  Text no name was written through -- an external name,
    a custom mapping's replacement -- is read as text: the identifier in front
    of each [::] is the qualifier, and passes only as one of the included
    libraries' namespaces.

    This is the one place a declaration is not free.  A helper declared
    needlessly costs a line, but a helper declared needlessly {e and}
    qualifying into a struct would drag the whole block below that struct --
    past the uses it exists to precede -- so what it costs is the position, for
    every other helper in the block. *)
let spec_is_hoistable cx ~module_ (spec : Cpp_ir.Resolved.Decl.t) : bool =
  let hoistable = Entities.names_into_a_struct_as_written cx ~file:Intf (Element_of module_) spec = Some false in
  (* Printed as absorbed: a helper not hoisted has no planned templates for
     its declaration to need. *)
  let written () =
    Cpp_ast.print_tree ~write:(Entities.write_unprinted cx ~file:Intf)
      (Entities.resolve_tree cx ~file:Intf (Cpp_ast.elements ~source:module_ (Cpp_ast.absorbed (empty_env ()) spec)))
  in
  if Base.Probe.checking () && hoistable = names_into_a_struct (written ()) then
    Base.Probe.violation "hoisted helpers"
      Pp.(str "a helper's declaration was judged by its type to "
          ++ str (if hoistable then "name nothing inside a struct, and its rendering does"
                  else "name into a struct, and its rendering does not"));
  hoistable

(* Whether the module [mp] is rendered outside every struct, as planned
   ({!Core_plan.Scope_plan.nested}). *)
(* The context of the unit being generated, and its layout
   ({!Unit_plan.Context.t.modules}). *)
let unit_context cx = Core_to_cpp.Lowering_state.unit_context cx
let layout cx = (unit_context cx).modules

let outside_every_struct scopes mp = not (Core_plan.Scope_plan.nested scopes mp)

(** Whether the declaration of each lifted helper the header places at
    namespace scope is hoisted ahead of every definition, by the helper:
    planned before either file is rendered ({!plan_file_layout}), where the
    helper defines a function and {!spec_is_hoistable} says it may be. *)
let hoisted_helpers : bool GlobRef.Map_env.t ref = Base.State.cell Base.State.Unit GlobRef.Map_env.empty

(** The lifted helper [d], placed under [id] ({!Entities.entity_placed}),
    as the function entity it finished as. *)
let helper_entity cx (id, d) = Entities.entity_placed cx (id, d)

(* The function the lifted helper [d], finalized as [e], defines, if it
   defines one: only a function's declaration can be hoisted. *)
let hoistable_function e d = if Function_entity.defines_function e then Cpp_ir.Globrefs.declared d else None

(** Plan whether the declaration of the lifted helper [d], placed at
    namespace scope as an element of [module_], is hoisted
    ({!hoisted_helpers}). *)
let plan_helper_hoist cx ~module_ ((_, d) as placed) =
  let e = helper_entity cx placed in
  Option.iter
    (fun r ->
      hoisted_helpers :=
        GlobRef.Map_env.add r (spec_is_hoistable cx ~module_ (Function_entity.declaration e)) !hoisted_helpers )
    (hoistable_function e d)

(** A lifted helper [d], an element of [module_], finalized: what to write in
    its place, and the declaration to hoist ahead of its callers where
    [may_hoist] allows it and it is planned to be ({!hoisted_helpers}).
    Under [CRANE_CHECK_IR], a helper whose hoisting was planned is asked
    again.

    Both come from one finished definition, so the hoisted declaration states
    the head the definition does; the definition then leaves the template
    defaults to the declaration. *)
let lifted_views cx ~module_ ?(may_hoist = true) ((_, d) as placed : Cpp_passes.Unit_program.id * Cpp_ir.Lowered.Decl.t) =
  let e = helper_entity cx placed in
  let planned = Option.bind (hoistable_function e d) (fun r -> GlobRef.Map_env.find_opt r !hoisted_helpers) in
  ( match planned with
    | Some hoists when Base.Probe.checking () && hoists <> spec_is_hoistable cx ~module_ (Function_entity.declaration e) ->
      Base.Probe.violation "hoisted helpers"
        (Pp.str "a helper's declaration is asked whether it may be hoisted and answers otherwise than planned")
    | _ -> () );
  if may_hoist && planned = Some true then
    (Function_entity.definition_after_declaration e, Some (Function_entity.declaration e))
  else (Function_entity.definition e, None)

(** Whether a module's members name only types a forward declaration can
    stand in for.

    The header opens with a forward declaration of every datatype struct, so a
    parameter or result spelled at one is nameable from anywhere in the file.
    Anything else a member's type can name -- a Rocq definition used as a type,
    which reaches C++ as a [using] alias at the point it was defined -- is not.

    Read off the members' Core types rather than the rendered text, because the
    text cannot tell [tbl] the alias from [a] the parameter. *)
let module_members_name_only_inductives sel =
  let rec ty_ok = function
    | Core.Type.Global_app {head = r; type_arguments = args; _} ->
      (match r with GlobRef.IndRef _ -> true | _ -> false)
      && List.for_all ty_ok args
    | Core.Type.Arrow {parameter = a; result = b} -> ty_ok a && ty_ok b
    | Core.Type.Meta {contents = Some t} -> ty_ok t
    | _ -> true
  in
  List.for_all
    (fun (_, se) ->
      match se with
      | Core.Module.Structure_item.Declaration ((Core.Decl.Value _ | Core.Decl.Recursive_group _) as d) ->
        List.for_all (fun (fd : Core.Recursion.Definition.t) -> ty_ok fd.type_) (Base.Core_util.term_defs d)
      (* Only a function declaration is being judged here.  Everything else a
         module holds -- an inductive, a type alias, a submodule -- is either
         rendered somewhere other than this struct or shows up in its text as a
         member that is not a [static] declaration, which the other half
         rejects; asking a question about it here only rejects modules whose
         struct never contained it. *)
      | _ -> true )
    sel

(** The modules whose structs the header declares ahead of the file rather
    than at the module's own place in the emitted order, by the module path
    of their body: planned before either file is rendered
    ({!plan_file_layout}).

    Its own place is the safe answer and stays the default, because a member
    initialised inside the struct body runs there, and everything that body
    names must be complete by then.  The one shape that is certainly free of
    that is a struct of nothing but static function {e declarations} --
    [static Nat pick(Nat, Nat);], defined out of line: a declaration asks its
    parameter and result types to be declared, which the forward declarations
    above already do ({!module_members_name_only_inductives}), and asks
    nothing else of the file at all -- unless it qualifies a name into
    another struct, which is the question {!spec_is_hoistable} asks of a
    lifted helper and for the same reason: [Other::t] needs [Other] complete,
    so moving this in front of it would not help.  So the only thing such a
    struct's position decides is whether its callers can see it, and a
    function hoisted onto a datatype is a caller emitted with the datatype,
    which may come first. *)
let hoisted_structs : ModPath.Set.t ref = Base.State.cell Base.State.Unit ModPath.Set.empty

(** The modules of the libraries the unit only depends on ({!Unused_types})
    that nothing the unit writes names, planned with what is generated
    ahead: such a module whose struct would hold nothing -- [Nat], every
    member of which is mapped -- is not written. *)
let unnamed_dependency_modules : ModPath.Set.t ref = Base.State.cell Base.State.Unit ModPath.Set.empty

(** Whether the struct of the module whose body is [mp] is declared ahead of
    the file, as planned.  Under [CRANE_CHECK_IR] a struct planned to be
    must not write, in [t], what is written for it, a qualifier into another
    struct: the plan asked that of its members' types, and this is what is
    written, its declarations printed as the tree spells them. *)
let struct_hoists cx mp t =
  let planned = ModPath.Set.mem mp !hoisted_structs in
  if
    Base.Probe.checking () && planned
    && names_into_a_struct
         (Cpp_ast.print_tree ~write:(Entities.write_unprinted cx ~file:Intf)
            (Entities.resolve_tree cx ~file:Intf t) )
  then
    Base.Probe.violation "hoisted structs"
      Pp.(
        str "the struct of the module " ++ str (ModPath.to_string mp)
        ++ str " was planned to be declared ahead of the file and qualifies a name into another struct" );
  planned

(** What the header writes away from where it is written, planned before
    either file is rendered ({!plan_file_layout}): each a section of groups
    of declarations, in writing order, each group with the module it was
    generated in, whose elements' scope it is spelled in
    ({!Entities.group}). *)
type file_layout = {
  erased_aliases : Entities.section;
      (** The erasure landing pads written at file scope -- [using X =
          std::any;] for a name with no C++ spelling behind it -- which go
          ahead of everything, the concepts included: an alias to [std::any]
          names nothing, and the text that lands on it does not follow it. *)
  lifted_specs : Entities.section;
      (** The declarations of the helpers an element written at namespace
          scope places, which go ahead of every section: an inductive's
          helpers are written directly after its struct closes, and so after
          the methods that call them. *)
  member_defs : Entities.section;
      (** The definitions of members a datatype's struct at namespace scope
          gave up because their bodies name a module's struct, which is
          written after every datatype and cannot be moved in front of one it
          holds by value: they go last. *)
  forward_decls : Leaf_plan.forward_declaration list;
      (** The forward declaration of every struct and scoped enum the header
          defines at namespace scope, in the order it defines them, each
          going in front of the first chunk of the file that names it before
          defining it ({!Cpp_ast.schedule}).  A constrained template is one
          only where it is lifted out of a wrapper module's functions: one a
          top-level element defines is never needed, as nothing ahead of the
          element names it, or the struct would not be a template the
          element defines. *)
  promoted_imports : string list;
      (** The using-declarations, at the top of the header, of the promoted
          type variables the unit's declarations write whose class field
          another file declares ({!promoted_alias_import}), in
          alphabetical order: the implementation file includes the header,
          and so sees them too. *)
  wrapper_homes : wrapper_home list;
      (** The wrapper modules whose declarations the header writes into a
          struct of the same name that a declaration writes around an
          inductive -- [Nat::nat], with the functions of the module [Nat]:
          the first the header writes, if it writes it before the module's
          own turn.  Any other wrapper module's declarations are written as a
          struct of their own, at the module's turn. *)
}

(** That the declaration [home] writes the struct [wrapper] around the
    declarations of the wrapper module [wrapped]. *)
and wrapper_home = {wrapper : string; wrapper_ref : GlobRef.t; wrapped : ModPath.t; home : Core.Decl.t}

(** The unit's file layout, set by {!plan_file_layout} and read by the
    header's render. *)
let file_layout : file_layout ref =
  Base.State.cell Base.State.Unit
    { erased_aliases = [];
      lifted_specs = [];
      member_defs = [];
      forward_decls = [];
      promoted_imports = [];
      wrapper_homes = [] }


(** Report what a lifted helper met at the site that placed it, under
    [CRANE_DBG_LIFTED].

    A helper comes back from the generation that lifted it to the site that
    places that generation, and which of the site's conditions it failed is
    not recoverable from the output.

    The rendered declaration is printed with it, because that text is what
    {!spec_is_hoistable} answers for: a rejection is only interpretable next
    to the qualifier that caused it. *)
let dbg_lifted cx =
  let on = lazy (Sys.getenv_opt "CRANE_DBG_LIFTED" <> None) in
  fun ~site ~module_ ?(extra = "") (d : Cpp_ir.Lowered.Decl.t) ->
    if Lazy.force on then
      let name =
        match lifted_decl_key d with
        | Some k -> Id.to_string k
        | None -> "<not-a-lifted-helper>"
      in
      let split =
        let e = Entities.helper_entity cx d in
        if Function_entity.defines_function e then
          let spec = Function_entity.declaration e in
          Printf.sprintf "splits=yes hoistable=%b spec=%S"
            (spec_is_hoistable cx ~module_ spec)
            (Pp.string_of_ppcmds
               (Leaf_plan.read_decl (Entities.spelling_position cx ~file:Intf (Element_of module_))
                 (empty_env ()) spec) )
        else "splits=no"
      in
      Feedback.msg_notice
        (Pp.str
           (Printf.sprintf "[crane:lifted] %-28s site=%-12s %s%s" name site
              split
              (if extra = "" then "" else " " ^ extra) ) )

(** The concept of the type class [r], generated in the module [module_],
    recorded as [r]'s generation. *)
let generated_concept cx ~module_ r fields =
  let d = Entities.concept cx ~module_ r fields in
  ignore (record_entity r [Entities.concept_id r] []);
  d

(** The concept [d] of the class [r], written at the position [ctx] as an element
    of the module [module_] wherever the file moves it -- ahead of or after
    the struct of the module declaring the class, or to the top of the file
    -- printed where the tree puts it. *)
let class_concept_element cx ctx ~module_ r d =
  Leaf_plan.unprinted ctx ~module_ (empty_env ()) (Entities.finished_concept cx r d)

(** The functions of a module's method candidates [candidates] its
    eponymous record's struct is given as methods: those that are not
    projections, oldest first. *)
let record_method_candidates candidates =
  List.filter (fun (r, _, _, _) -> not (Base.Table.is_projection r)) (List.rev candidates)

(** The methods [fields] of the eponymous record [r], with the helpers
    [lifted] out of them, each as the generation of the function it was made
    of, with the helpers lifted out of it. *)
let record_method_entities r fields lifted =
  List.filter_map
    (fun ((f : Cpp_ir.Lowered.phase Cpp_ir.Field.t), _, _) ->
      match f with
      | Method {globref = Some m; _} ->
        let own d =
          match Option.bind (Cpp_ir.Globrefs.declared d) Base.Lifted.of_ref with
          | Some h -> Option.equal Names.GlobRef.UserOrd.equal (Base.Lifted.origin h) (Some m)
          | None -> false
        in
        Some
          (Entities.entity m [Entities.record_methods_id r] (List.filter own lifted))
      | _ -> None )
    fields

(** The methods of the eponymous record [r] made of [candidates], each
    recorded as the generation of the function it was made of, and the
    helpers lifted out of their bodies, which are members beside them. *)
let generated_record_methods cx ~module_ r vars candidates =
  let fields, lifted = Entities.record_methods cx ~module_ r vars candidates in
  List.iter
    (fun e -> ignore (Cpp_passes.Unit_program.record e))
    (record_method_entities r fields lifted);
  (fields, lifted)

(** The classes [sel] declares, in order, each with its label and fields:
    every packet of a class inductive, and every singleton class, which is
    declared as its method's type and becomes a concept all the same. *)
let declared_classes sel =
  List.concat_map
    (fun (l, se) ->
      match se with
      | Core.Module.Structure_item.Declaration
        (Core.Decl.Inductive
          {entity = kn; definition = ({Core.Inductive.kind = Core.Inductive.Kind.Type_class fields; _} as ind)}) ->
        List.init (Array.length ind.packets) (fun i -> (l, GlobRef.IndRef (kn, i), fields))
      | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {entity = r; _})
        when Base.Table.singleton_class_method r <> None ->
        [(l, r, Base.Table.get_record_field_bindings r)]
      | _ -> [] )
    sel

(** Whether a name collision puts the module [mp] inside a wrapper struct,
    flattened or as a bystander. *)
let is_wrapped_child cx mp =
  match Core_plan.Module_plan.wrapper_role (layout cx) mp with
  | Some (Flattened | Bystander) -> true
  | Some Own | None -> false

(** Whether the module [mp], of elements [sel], has a child a name collision
    puts inside a wrapper struct, which then holds all of [mp]'s elements:
    the header writes them inside that struct. *)
let wraps_children cx mp sel =
  List.exists
    (fun (l, se) -> match se with Core.Module.Structure_item.Module _ -> is_wrapped_child cx (MPdot (mp, l)) |
      _ -> false)
    sel

(** The inductives the body of the module [mp] of elements [sel] spells
    bare: those it declares, under separate extraction only those whose
    kernel name is [mp]'s own. *)
let inductives_declared_in mp sel =
  List.concat_map
    (fun (_, se) ->
      match se with
      | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind})
        when (not (modular ())) || ModPath.equal (MutInd.modpath kn) mp ->
        List.init (Array.length ind.packets) (fun i -> GlobRef.IndRef (kn, i))
      | _ -> [] )
    sel

(** The inductives every module of the unit that is not a wrapper module
    spells bare: under separate extraction, all those the unit declares, at
    any depth; otherwise none.  A wrapper module is written without them,
    and a separately extracted unit, being one file module that is its own
    main module, has none. *)
let file_local_inductives (analysis : Core_plan.Structure.t) =
  let rec all sel =
    List.concat_map
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
          List.init (Array.length ind.packets) (fun i -> GlobRef.IndRef (kn, i))
        | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {items = sub; _}; _} ->
          all sub
        | _ -> [] )
      sel
  in
  if modular () then List.concat_map (fun (mi : Core_plan.Structure.module_info) -> all mi.sels) analysis.sorted_modules
  else []

(** Whether a finished declaration is an erasure landing pad: [using X =
    std::any;], which names nothing. *)
let is_erased_alias (_, (d : Cpp_ir.Resolved.Decl.t)) =
  match d with
  | Type_alias {rhs = Some rhs; _} -> Cpp_passes.Erasure.is_any_shaped rhs
  | _ -> false

(** What writing a structure element gives: its text, written where it is,
    and the concepts it declares that only namespace scope can hold, in the
    order written, which go to the top of the file.  A module's body gives
    its members as text, which the module encloses ({!Cpp_ast.body}). *)
type 'a rendering = {
  text : 'a;
  concepts : Cpp_ast.t list;
  asserts : Cpp_ast.assertion list;
      (** The assertions it held back, in the order written: a concept an
          enclosing struct holds back is declared after that struct, and
          the assertion goes with it. *)
}

(** A structure element written as a CppAST tree. *)
type written = Cpp_ast.t rendering

(** [written text] is [text] alone, declaring no concept and holding back
    no assertion. *)
let written text : written = {text; concepts = []; asserts = []}

(** [element_of mp w] is [w], an element of the body of the module [mp],
    spelled as its elements are ({!Cpp_ast.elements}) -- and so are the
    concepts it declares, which were written in that body too, wherever the
    file moves them. *)
let element_of mp (w : written) =
  {w with text = Cpp_ast.elements ~source:mp w.text; concepts = List.map (Cpp_ast.elements ~source:mp) w.concepts}

(** [unenclosed_element enclosure ?fields body] is a module element whose
    body is written with no struct of its own, as {!Cpp_ast.module_}
    writes it, and then, where it has members, the line break a struct
    would have closed them with. *)
let unenclosed_element enclosure ?fields body =
  let m = Cpp_ast.module_ enclosure ?fields body in
  if Cpp_ast.body_is_empty body then m else Cpp_ast.(seq [m; text (fnl ())])

(** [element_decl ~module_ ~homed ctx env d] is the declaration [d], written
    at the position [ctx] as an element of the module [module_]: printed
    where the tree puts it
    ({!Cpp_ast.print}), but a wrapper struct holding a wrapper module's
    declarations, one of those [homed] names, whose members are, and an
    assertion held back, which is nothing here: it is written after the
    struct holding it back ({!Leaf_plan.held_back_assertions}). *)
let element_decl ~module_ ~homed ctx env (d : Cpp_ir.Resolved.Decl.t) =
  if Leaf_plan.is_held_back_assertion ctx d then Cpp_ast.empty
  else if Leaf_plan.absorbs ~homed d then Leaf_plan.write_absorbing ctx ~homed env d
  else Leaf_plan.unprinted ctx ~module_ env d

(** The wrapper structs the header writes around a wrapper module's
    declarations, the declaration [d] writing them, as planned
    ({!file_layout}): each by its name, with the module. *)
let homed_at ~is_header d =
  if is_header then
    List.filter_map (fun h -> if h.home == d then Some (h.wrapper_ref, h.wrapped) else None) !file_layout.wrapper_homes
  else []

(** Pretty-print a structure element (label, elem) pair. Handles modules, module
    types, and declarations.

    @param is_header  When [true], emit header-mode output (struct definitions,
                      concept declarations, [using] aliases).  When [false],
                      emit implementation-mode output (out-of-line function
                      bodies, skipping header-only constructs).
    @param f          Callback giving what an individual {!Core.Decl.t}
                      is written as in this file ({!Entities.element}):
                      {!Entities.impl_decls} or {!Entities.header_decls}.
    @param ctx        The position the element is written at.
    @param module_    The module whose body the element is an element of.
    @return The element written ({!written}): its text, empty if it
            produces no output in the current pass, and its concepts. *)
let rec pp_structure_elem cx ~is_header f ctx ~module_ = function
  | l, Core.Module.Structure_item.Declaration d ->
    (* {b Placement of lifted lambda helpers.}  A helper lifted out of a local
       [let g := fun ... in] that mentions the enclosing struct (its parameter
       types, or a sibling definition it calls) cannot be emitted before that
       struct, and emitting it after leaves the call site -- which sits in a
       static data member initializer, {i not} a complete-class context --
       referring to an undeclared name.  Emit it as a static member template
       right before the declaration that produced it instead; helpers produced
       elsewhere keep their file-scope placement. *)
    let {Entities.rendered; helpers; _} = f ctx ~module_ d in
    let element = element_decl ~module_ ~homed:(homed_at ~is_header d) ctx in
    (* An erasure landing pad -- [using X = std::any;] -- travels to the very
       top of the file, ahead of the concepts.

       It is correct there because it names nothing: the right-hand side is
       [std::any] and the parameters, if any, are its own.  It is {e needed}
       there because the text that lands on it does not follow it.  A concept
       body spells such a name bare, and concepts are hoisted to the top by the
       case below, so leaving the alias where it was written puts the use in
       front of the declaration.  Hoisting both and ordering them here is what
       makes that pair of placements independent of each other, and of any
       later pass that reorders the file.  It is planned there
       ({!file_layout}); here it is only left out. *)
    let body =
      if
        is_header
        && (not ctx.in_struct)
        && rendered <> []
        && List.for_all is_erased_alias rendered
      then Cpp_ast.empty
      else Cpp_ast.concat fnl (List.map (fun (env, d) -> element env d) rendered)
    in
    (* A type class rendered at file scope is a concept, and a concept has no
       forward declaration to bridge a use that precedes it.  One such use is
       written unconditionally: a lifted helper's spec goes ahead of every
       section, because its callers are members of the struct it came out of,
       and its constraint names this concept.  So the concept travels to the
       top of the file, where the concepts of a nested module's type classes
       already go.

       Only at file scope: inside a struct the concept has already been
       hoisted or held back by the enclosing module's case below, following
       its concept plan ({!Unit_plan.Cpp_state.concept_plan}), which knows which of
       those two it is and this does not. *)
    let concepts, body =
      if
        is_header
        && (not ctx.in_struct)
        && (not ctx.concepts_hoisted)
        && (match d with
           | Core.Decl.Inductive {definition = ind; _} -> (
             match ind.kind with Core.Inductive.Kind.Type_class _ -> true | _ -> false )
           | _ -> false)
        && not (Cpp_ast.is_empty body)
      then ([body], Cpp_ast.empty)
      else ([], body)
    in
    (* The helpers are the ones planned for this element alone
       ({!Entities.header_claim}), each lifted once in the file. *)
    let member_lifted =
      if not is_header then Cpp_ast.empty
      else
        List.fold_left
          (fun acc d' ->
            (* Emitted after the struct this was lifted out of, so after the
               methods that call it.  The definition stays where it is and the
               declaration is planned at the top ({!file_layout}) -- the same
               repair as for a wrapper module's lifted helpers, on the path
               that produces them one at a time into a [Pp.t]. *)
            dbg_lifted cx ~site:"structure-elem" ~module_
              ~extra:
                (Printf.sprintf "in_struct=%b" ctx.in_struct)
              d';
            (* Only at namespace scope.  A struct is a complete-class
               context, so a method may call a member declared after it and a
               member has no forward reference to repair -- this pass has
               nothing to do there, whatever would be legal.

               Legality says the same thing the one time it is asked: a
               member's signature resolves against the struct, a nested [t] or
               a sibling type, and hoisting the declaration to file scope takes
               those names out of scope with it. *)
            let def, _ = lifted_views cx ~module_ ~may_hoist:(not ctx.in_struct) (Entities.helper_placed d') in
            let pp = element (empty_env ()) def in
            if Cpp_ast.is_empty pp then acc
            else if Cpp_ast.is_empty acc then pp
            else Cpp_ast.(seq [acc; text (cut2 ()); pp]) )
          Cpp_ast.empty
          helpers
    in
    let body =
      if Cpp_ast.is_empty member_lifted then body
      else if Cpp_ast.is_empty body then member_lifted
      else
        (* A helper lifted out of an inductive's own declaration comes from a
           definition that was turned into a method of that inductive, so it
           names the inductive in its parameter types and must follow it.  Its
           call sites are method bodies, which are complete-class contexts and
           so may name a member declared later. *)
        match d with
        | Core.Decl.Inductive _ -> Cpp_ast.(seq [body; text (cut2 ()); member_lifted])
        | _ -> Cpp_ast.(seq [member_lifted; text (cut2 ()); body])
    in
    { text = body;
      concepts;
      asserts = List.concat_map (fun (_, d) -> Leaf_plan.held_back_assertions ctx d) rendered }
  | l, Core.Module.Structure_item.Module (m : Core.Module.t) ->
    let mp = MPdot (module_, l) in
    (* Its struct, or the alias standing for it, is declared under the
       module's name -- a renamed one where another module shares the label
       ([OrdersEx.Positive_as_OT] beside [OrderedTypeEx.Positive_as_OT]).
       What is written names it through resolution
       ({!Unit_plan.Cpp_resolution.Module_declared}); the checks below read it here. *)
    let name = Unit_plan.Cpp_names.module_declared_name mp in
    (* A submodule becomes a nested struct, which shadows any global-scope type
       of the same name for unqualified lookups from inside the parent -- a
       [Module Nat] hides the runtime [Nat] exactly as an [Inductive Nat]
       would.  Record it so the global one is spelled [::Nat]
       ({!Unit_plan.Cpp_names.global_scopes_for}). *)
    if ctx.in_struct then printed_nested_struct name (Module mp);
    let mod_pp =
      match m.expr with
      | Core.Module.Expr.Functor _ ->
        if not is_header then
          written Cpp_ast.empty
        else
          let get_template_and_body = function
            | Core.Module.Expr.Functor {parameter = mbid; parameter_type = mt; body = me} ->
              let rec collect_params mbid mt me =
                match me with
                | Core.Module.Expr.Functor {parameter = mbid'; parameter_type = mt'; body = me'} ->
                  let params_rest, body = collect_params mbid' mt' me' in
                  ((mbid, mt) :: params_rest, body)
                | _ -> ([(mbid, mt)], me)
              in
              collect_params mbid mt me
            | _ -> ([], m.expr)
          in
          let template_params, body = get_template_and_body m.expr in
          (* The module types the body declares cannot be concepts inside the
             class template the functor becomes: they go to file scope, over
             the functor's parameters too, under the functor's name. *)
          let concepts =
            match body with
            | Core.Module.Expr.Structure {path = body_mp; items = sel} ->
              let params = List.map (fun (mbid, _) -> MPbound mbid) template_params in
              List.filter_map
                (function
                  | l, Core.Module.Structure_item.Module_type mty ->
                    let path = MPdot (body_mp, l) in
                    let concept = Entities.modtype_concept cx ~module_ path ~params mty in
                    Some (Cpp_ast.modtype_concept ~path ~params concept)
                  | _ -> None )
                sel
            | _ -> []
          in
          let template = List.map (template_param ctx) template_params in
          let inside = {ctx with in_struct = true; in_template = true} in
          let {text = struct_def; concepts = body_concepts; asserts} =
            match body with
            | Core.Module.Expr.Structure {path = body_mp; items = sel} ->
              let b = pp_module_body cx ~is_header f inside body_mp sel in
              { b with
                text =
                  Cpp_ast.module_ (Struct {head = {(module_struct mp) with template}; layout = Block}) b.text }
            (* A functor that is another module is a struct deriving from
               it, as one applying another functor is. *)
            | Core.Module.Expr.Apply _ -> written (Cpp_ast.derived_functor ~template mp (Applied (application_of body)))
            | Core.Module.Expr.Path base ->
              written (Cpp_ast.derived_functor ~template mp (Module_named (Cpp_ast.module_ref base)))
            | Core.Module.Expr.Functor _ ->
              CErrors.anomaly (Pp.str "Crane: a functor's parameters were not all collected.")
          in
          { text = struct_def; concepts = concepts @ body_concepts; asserts }
      | Core.Module.Expr.Apply _ ->
        if not is_header then
          written Cpp_ast.empty
        else
          let assertion, held = concept_assertion ctx mp m.type_ in
          { text = Cpp_ast.seq [Cpp_ast.module_alias mp (Applied (application_of m.expr)); assertion];
            concepts = [];
            asserts = held }
      | Core.Module.Expr.Structure {path = body_mp; items = sel} ->
        let old_context = ctx.in_struct in
        with_module_frame @@ fun () ->
        let frame = Unit_plan.Module_frame.planned ctx.plans mp in
        if
          Base.Probe.checking ()
          && not
               (Unit_plan.Module_frame.equal frame
                  (Unit_plan.Module_frame.of_module ctx.unit mp ~name sel
                     ~enclosing:!current_structure_decls ) )
        then
          Base.Probe.violation "module frames"
            Pp.(str "the module " ++ str (ModPath.to_string mp)
                ++ str " is entered with another frame than planned");
        eponymous_type_ref := frame.eponymous_type;
        eponymous_record := frame.eponymous_record;
        method_candidates := frame.method_candidates;
        let this_eponymous_record = frame.eponymous_record in
        let has_concept_collision = frame.concept_collision in
        let class_concepts =
          if is_header then
            List.map
              (fun (l, r, fields) ->
                let d = generated_concept cx ~module_ r fields in
                let concept = class_concept_element cx ctx ~module_ r d in
                (Class r, concept, concept_names_member mp d) )
              (declared_classes sel)
          else []
        in
        let modtype_concepts =
          if is_header then
            List.filter_map
              (fun (l, se) ->
                match se with
                | Core.Module.Structure_item.Module_type m ->
                  let path = MPdot (mp, l) in
                  let concept = Entities.modtype_concept cx ~module_ path ~params:[] m in
                  let concept_pp = Cpp_ast.modtype_concept ~path ~params:[] concept in
                  Some (Modtype path, concept_pp, Cpp_ast.Modtype_concept.names_member mp concept)
                | _ -> None )
              sel
          else
            []
        in
        (* The header declares the module's concepts where the walk ahead of
           the files planned them ({!Unit_plan.Cpp_state.concept_plan}); under
           [CRANE_CHECK_IR] the plan is checked against the concepts
           generated here. *)
        let plan = if is_header then Some (concept_plan ctx.plans mp) else None in
        if
          is_header && Base.Probe.checking ()
          && not
               (Entities.equal_concept_plan (Option.get plan)
                  (Entities.plan_concepts ~nested:old_context
                     ~classes:(List.map (fun (c, _, names) -> (c, names)) class_concepts)
                     ~modtypes:(List.map (fun (c, _, names) -> (c, names)) modtype_concepts) ) )
        then
          Base.Probe.violation "concept placements"
            Pp.(str "the module " ++ str (ModPath.to_string mp)
                ++ str " places its concepts otherwise than planned");
        let placed placement concepts =
          match plan with
          | None -> []
          | Some plan ->
            List.filter (fun (c, _, _) -> Entities.concept_placement plan c = placement) concepts
        in
        let docs = List.map (fun (_, c, _) -> c) in
        let own_concepts =
          docs (placed At_file_scope class_concepts) @ docs (placed At_file_scope modtype_concepts)
        in
        let typeclass_concepts = placed Ahead_of_struct class_concepts in
        let modtype_concepts_ahead = placed Ahead_of_struct modtype_concepts in
        let concepts_after =
          placed After_struct class_concepts @ placed After_struct modtype_concepts
        in
        let this_held_back = match plan with Some plan -> plan.held_back | None -> [] in
        let typeclasses_pp = Cpp_ast.concept_group Classes_ahead (docs typeclass_concepts) in
        let modtypes_pp = Cpp_ast.concept_group Module_types_ahead (docs modtype_concepts_ahead) in
        let modtypes_after_pp = Cpp_ast.concept_group After_struct (docs concepts_after) in
        (* Whether this module is outside every struct is a question about
           the module, not about the file: the implementation writes no
           struct around a nested module, but the header does, and promotes
           it only where none encloses it. *)
        if is_header && Base.Probe.checking () && old_context = outside_every_struct ctx.unit.scopes mp then
          Base.Probe.violation "promoted inductives"
            Pp.(
              str "the module " ++ str (ModPath.to_string mp)
              ++ str
                   ( if old_context then " is rendered inside a struct its plan says it is outside"
                     else " is rendered outside every struct where its plan says it is inside" ) );
        let is_promoted = frame.promoted <> None in
        let promoted_tparams = frame.promoted in
        (* Set the promotion state the body will be rendered under.  A
           promotion outlives this module -- every later mention of the
           inductive spells it the promoted way -- whereas the demotion a
           nested rendering needs is the position's, read off the frames
           planned around its body ({!Unit_plan.Cpp_names.promoted_at}). *)
        let with_promotion_scope body =
          if is_promoted then (
            eponymous_promote_ref := !eponymous_type_ref;
            Option.iter rendered_promotion !eponymous_type_ref;
            Fun.protect ~finally:(fun () -> eponymous_promote_ref := None) body )
          else body ()
        in
        let promoted_template =
          is_promoted && match promoted_tparams with Some (_ :: _) -> true | _ -> false
        in
        (* Where the body of this module is rendered: inside the struct when
           the header spells it out, qualified by it in the implementation. *)
        (* The header writes the body in the scope planned for it
           ({!Entities.header_scope}): inside the struct unless a class concept
           takes the module's name, and with the concepts hoisted where this
           module or an enclosing one hoisted one.  Under [CRANE_CHECK_IR] the
           plan is checked against those two answers as this render reaches
           them. *)
        let enter_module (c : Unit_plan.Cpp_state.render_ctx) =
          if not is_header then c
          else
            match Entities.header_scope body_mp with
            | Some {in_struct; concepts_hoisted} ->
              if
                Base.Probe.checking ()
                && ( in_struct <> (c.in_struct || not has_concept_collision)
                   || concepts_hoisted <> (c.concepts_hoisted || typeclass_concepts <> []) )
              then
                Base.Probe.violation "header scopes"
                  Pp.(str "the module " ++ str (ModPath.to_string mp)
                      ++ str " is entered in another scope than planned");
              { c with
                in_struct = in_struct;
                concepts_hoisted = concepts_hoisted;
                (* A promoted module's template defines everything inline. *)
                in_template =
                  c.in_template || (promoted_template && not has_concept_collision) }
            | None ->
              CErrors.anomaly
                Pp.(str "Crane: the module " ++ str (ModPath.to_string mp)
                    ++ str " has no planned header scope.")
        in
        (* Whether the struct the eponymous inductive is promoted to derives
           from [enable_shared_from_this] is decided where the inductive was
           generated, which is asked while the promotion is in force. *)
        let promote_sft () =
          is_promoted
          && List.exists
               (function
                 | _, Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; _} as d) ->
                   (match !eponymous_type_ref with
                    | Some (GlobRef.IndRef (kn', _)) -> MutInd.CanOrd.equal kn kn'
                    | _ -> false)
                   && Entities.promoted_shared_from_this cx ctx ~module_:body_mp d
                 | _ -> false )
               sel
        in
        let body_written, this_method_candidates, this_promote_sft =
          with_promotion_scope @@ fun () ->
          let body = pp_module_body cx ~is_header f (enter_module ctx) body_mp sel in
          let candidates = !method_candidates in
          (body, candidates, promote_sft ())
        in
        (* The assertions this struct's body held back: those naming a concept
           it declares are emitted after it, now that both are in scope; the
           rest travel further out.  Each names its subject from where it is
           written, which qualifies it by every struct it left. *)
        let mine, passed_out =
          List.partition (fun a -> is_held_back_in this_held_back (held_concept_of a)) body_written.asserts
        in
        let deferred_asserts_pp = Cpp_ast.seq (List.map Cpp_ast.assertion mine) in
        let body = body_written.text in
        let this_promoted = is_promoted in
        let text, own_held =
        if is_header then
          if this_promoted then
            (* Promoted module: the module struct IS the eponymous type. Wrap
               body in a template struct with the inductive's template params
               and emit deferred defs at file scope. *)
            let vars = List.map Base.Common.tparam_name (Option.default [] promoted_tparams) in
            let template = List.map (fun v -> Cpp_ast.Typename (Type_variable v)) vars in
            let base =
              if this_promote_sft then
                Some (Cpp_ast.Of_itself {template = (std_names_of ctx.unit).enable_from_this; type_args = vars})
              else None
            in
            let struct_def =
              Cpp_ast.module_
                (Struct {head = {(module_struct mp) with template; base}; layout = Block})
                body
            in
            (Cpp_ast.seq [typeclasses_pp; modtypes_pp; struct_def; modtypes_after_pp; deferred_asserts_pp], [])
          else
            let template, record_fields_pp, record_methods_pp =
              match this_eponymous_record with
              | Some (epon_ref, fields, packet) ->
                let ty_vars = packet.type_variables in
                let template = List.map (fun v -> Cpp_ast.Typename (Type_variable v)) ty_vars in
                (* [fields] already pairs each projection with its type:
                   extraction selected the two together. *)
                let field_types = Entities.record_field_types cx ~module_ epon_ref ty_vars fields in
                let field_name i (f : Core.Record.Field.t) =
                  match f.projection with
                  | Some r -> Base.Common.pp_global_name Term r
                  (* Index anonymous fields so multiple of them don't all
                     collapse to a single duplicate "_field" member (which
                     would not compile).  Matches gen_decls.ml. *)
                  | None -> "_field" ^ string_of_int i
                in
                let fields_pp =
                  Leaf_plan.unprinted_fields ctx ~module_ ~vl:ty_vars epon_ref
                    (List.combine (List.mapi field_name fields) field_types)
                in
                let method_fields, method_helpers =
                  generated_record_methods cx ~module_ epon_ref ty_vars
                    (record_method_candidates this_method_candidates)
                in
                (* A struct is a complete-class context, so a helper lifted out
                   of a method is a member that may follow the methods calling
                   it; it precedes them here. *)
                let helpers_pp =
                  Cpp_ast.seq
                    (List.map
                       (fun h ->
                         Cpp_ast.seq
                           [ Leaf_plan.unprinted ctx ~module_ (empty_env ())
                             (fst (lifted_views cx ~module_ ~may_hoist:false (Entities.helper_placed h)));
                             Cpp_ast.text (fnl ()) ] )
                       method_helpers )
                in
                let methods_pp =
                  if method_fields = [] then
                    Cpp_ast.empty
                  else
                    (* The record's methods are members of the module struct
                       it was merged into, and pass through every stage a
                       member does -- loopification, moves, the constraints
                       their bodies settle -- before they are printed. *)
                    let finished =
                      Entities.finished_record_methods cx epon_ref ty_vars method_fields
                    in
                    Cpp_ast.seq
                      [helpers_pp; Leaf_plan.unprinted ctx ~module_ (empty_env ()) finished; Cpp_ast.text (fnl ())]
                in
                (template, fields_pp, methods_pp)
              | None -> ([], Cpp_ast.empty, Cpp_ast.empty)
            in
            (* The record's fields and methods are members of the module's
               struct, but written as elements of the module it is an
               element of, in that body's visibility: they are planned
               there ({!plan_ctor_aliases}), and a type they name that the
               struct declares later means, in front of that declaration,
               what it means outside. *)
            let fields = Cpp_ast.elements ~source:module_ (Cpp_ast.seq [record_fields_pp; record_methods_pp]) in
            if has_concept_collision then
              (Cpp_ast.seq [typeclasses_pp; modtypes_pp; unenclosed_element In_enclosing_scope ~fields body], [])
            else if Cpp_ast.body_is_empty body && Cpp_ast.is_empty fields then
              (* Empty module: emit [struct Name {};] even though there are
                 no declarations.  The struct may be needed as a template
                 argument in functor instantiations, e.g.
                 [using M_ = M<Empty>;] where [Empty] was defined as an
                 empty Rocq module satisfying some module type; leaving
                 the struct out makes that argument an undeclared
                 identifier.  A dependency's module nothing names is not
                 written. *)
              if ModPath.Set.mem mp !unnamed_dependency_modules then (Cpp_ast.empty, [])
              else (Cpp_ast.module_ (Struct {head = {(module_struct mp) with template}; layout = One_line}) body, [])
            else
              let struct_def =
                Cpp_ast.module_
                  (Struct {head = {(module_struct mp) with template}; layout = Block})
                  ~fields body
              in
              let assertion, held = concept_assertion ctx mp m.type_ in
              ( Cpp_ast.seq
                [typeclasses_pp; modtypes_pp; struct_def; modtypes_after_pp; deferred_asserts_pp; assertion],
                held )
        else if this_promoted && promoted_template then
          (* A promoted template's members are all defined inline in the
             header. *)
          (Cpp_ast.empty, [])
        else
          (unenclosed_element Out_of_line body, [])
        in
        {text; concepts = own_concepts @ body_written.concepts; asserts = passed_out @ own_held}
      | Core.Module.Expr.Path target ->
        if not is_header then written Cpp_ast.empty
        else
          (* Rocq's extraction reduces [Module Facts (M : WS) := WFacts M.] to
             [Core.Module.Expr.Path WFacts] with a functor's type: the alias is a template
             over the functor's parameters, [WFacts] being one too. *)
          let rec functor_params = function
            | Core.Module.Type.Functor {parameter = mbid; parameter_type = mt; result = rest} ->
              (template_param ctx (mbid, mt), Cpp_ast.module_ref (MPbound mbid)) :: functor_params rest
            | _ -> []
          in
          match functor_params m.type_ with
          (* A file module is a namespace, which no alias in a struct can
             name. *)
          | [] when is_modfile target && ctx.in_struct -> written Cpp_ast.empty
          | [] -> written (Cpp_ast.module_alias mp (Module_named (Cpp_ast.module_ref target)))
          | params ->
            written (Cpp_ast.functor_alias mp (Cpp_ast.module_ref target) params)
    in
    { mod_pp with
      text =
        (if Cpp_ast.is_empty mod_pp.text then Cpp_ast.empty else Cpp_ast.(seq [text (Docs.module_ ctx mp); mod_pp.text]))
    }
  | l, Core.Module.Structure_item.Module_type m ->
    written
      ( if (not is_header) || ctx.in_struct then Cpp_ast.empty
        else
          let path = MPdot (module_, l) in
          let concept = Entities.modtype_concept cx ~module_ path ~params:[] m in
          Cpp_ast.modtype_concept ~path ~params:[] concept )

(** The body of the module [mp] of elements [sel], each element a member of
    it, each written in the visibility planned for the module
    ({!Unit_plan.Cpp_state.element_position}). *)
and pp_module_body cx ~is_header f ctx mp sel =
  if is_header && Base.Probe.checking () && ctx.in_template <> Core_plan.Scope_plan.templated ctx.unit.scopes mp then
    Base.Probe.violation "templated modules"
      Pp.(
        str "the module " ++ str (ModPath.to_string mp)
        ++ str
             ( if ctx.in_template then " is written in a class template its plan says it is outside"
               else " is written outside every class template where its plan says it is inside" ) );
  if is_header && Base.Probe.checking () then begin
    match Entities.header_scope mp with
    | Some {in_struct; concepts_hoisted} when in_struct = ctx.in_struct && concepts_hoisted = ctx.concepts_hoisted
      -> ()
    | Some _ ->
      Base.Probe.violation "header scopes"
        Pp.(str "the module " ++ str (ModPath.to_string mp) ++ str " is written in another scope than its plan says")
    | None ->
      Base.Probe.violation "header scopes"
        Pp.(str "the module " ++ str (ModPath.to_string mp) ++ str " has no planned scope")
  end;
  let old_structure_decls = !current_structure_decls in
  current_structure_decls := sel;
  (* A synthesised alias whose body names this module's own types, as its
     members spell them, is declared inside the struct, in front of the
     first member that writes it (see [Leaf_plan.ctor_alias_home]): at
     namespace scope those names mean nothing. *)
  let written =
    let ctx = element_position mp ctx in
    List.map (fun e -> element_of mp (pp_structure_elem cx ~is_header f ctx ~module_:mp e)) sel
  in
  current_structure_decls := old_structure_decls;
  { text = Cpp_ast.module_body mp (List.map (fun w -> w.text) written);
    concepts = List.concat_map (fun w -> w.concepts) written;
    asserts = List.concat_map (fun w -> w.asserts) written }

(** [joined f l] writes each of [l] as [f] does, the non-empty ones joined
    ({!Cpp_ast.joined}). *)
let joined f l = Cpp_ast.joined (List.map f l)

(** The declarations and definitions generated functions contribute to the
    file being written, grouped as [gens] is: each one's declaration always,
    its definition only in the file that holds it.

    Every definition is split as it was finished ahead of the files
    ({!Entities.finalized}). *)
let file_views cx ~is_header (gens : (GlobRef.t * Core_to_cpp.Lower_decl.generated_fun) list list) =
  let views (fallback, (g : Core_to_cpp.Lower_decl.generated_fun)) =
    let with_env d = (d, g.env) in
    match snd (List.hd (Entities.finalized cx ~fallback [g])) with
    | Entities.Finished_definition (file, e) ->
      ( [with_env (Function_entity.declaration e)],
        if (file = Core_to_cpp.Lower_decl.Header) = is_header then
          [with_env (Function_entity.definition_after_declaration e)]
        else [] )
    | Finished_declaration d -> ([with_env (Entities.finished_declared cx ~fallback g d)], [])
  in
  List.map
    (fun gs ->
      let mine = List.map views gs in
      (List.concat_map fst mine, List.concat_map snd mine) )
    gens

(** The functions [gs] generated for an element, each with the entity
    [fallback] it falls back to ({!Entities.funs_entities}). *)
let with_fallback fallback gs = List.map (fun g -> (fallback, g)) gs

(** What a function element of a wrapper module is, for generating it. *)
type wrapper_element =
  | Wrapper_functions of GlobRef.t * (unit -> Core_to_cpp.Lower_decl.generated_fun list)
      (** Functions, generated by the thunk once for both files
          ({!Entities.generated_once}), and recorded under the reference
          where their declaration names none. *)
  | Wrapper_instance of GlobRef.t * Core.Expr.t * Core.Type.t
      (** A type-class instance.  It is a struct, and it is named from
          wherever its class is used -- unqualified, because a concept's
          template argument is a type, not a member of whatever module
          happened to declare it.  So it is lifted out of the wrapper's
          struct to namespace scope, exactly as an instance declared at the
          extraction root is emitted.  Only the header writes it, so only the
          header generates it, as at the root ({!Entities.generate}). *)
  | Wrapper_nothing  (** Written elsewhere, or not at all. *)

(** [wrapper_element ~module_ se], an element of the wrapper module
    [module_], whose functions are generated as its.  An inline custom, a
    projection merged into or
    suppressed from a record, and a function registered as a method of some
    type -- which is generated with that type -- generate nothing here; nor
    does a monadic constant, which no render generates.  A method candidate
    is a registered method ({!Core_plan.Method_registry.planned_candidate}). *)
let wrapper_element cx ~module_ se =
  match se with
  | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; _})
    when is_any_inline_custom r || is_eponymous_record_projection r
         || is_suppressed_projection ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) r
           || is_registered_method r <> None ->
    Wrapper_nothing
  | Core.Module.Structure_item.Declaration
    (Core.Decl.Value {type_ = Core.Type.Global_app {head = ty; _}; _}) when is_monad ty ->
    Wrapper_nothing
  | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r;
                                                             body = a;
                                                             type_ = t}) when is_typeclass_instance t ->
    Wrapper_instance (r, a, t)
  | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; body = a; type_ = t}) ->
    Wrapper_functions (r, fun () -> generated_once cx ~module_ se (fun () -> [gen_decl_for_pp_dual cx r a t]))
  | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group fds) -> (
    match filter_dfix ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) fds with
    | [] -> Wrapper_nothing
    | {Core.Recursion.Definition.entity; _} :: _ as fds ->
      Wrapper_functions (entity, fun () -> generated_once cx ~module_ se (fun () -> gen_dfuns_dual cx fds)) )
  | _ -> Wrapper_nothing

(** Process a wrapper module in dual-pass mode (header vs implementation).

    PASS 1 (is_header=true): Emit forward declarations (specs) for functions.
    PASS 2 (is_header=false): Emit full definitions (defs) for functions.

    Each function is generated once, independent of the file; [is_header]
    only picks which of its views this file writes ({!file_views}).

    @param is_header   When [true] produce declaration specs; when [false]
                       produce out-of-line definitions, each qualified by the
                       scope its plan gives it ({!Core_plan.Scope_plan}).
    @param ctx         The position the module's elements are written at.
    @param func_sels   The [(label, structure_elem)] pairs from the wrapper
                       that contain function declarations ([Core.Decl.Value], [Core.Decl.Recursive_group]).
    @param mp          The wrapper module.
    @return A quintuple [(specs, defs_pp, ahead_pp, lifted_pp, lifted_specs_pp)]
            where [specs] is the header pass's body of the module's struct, each
            element's declarations a member of it, and nothing in the
            implementation, which writes no struct, [defs_pp] the
            implementation-pass definition block, [ahead_pp] the instance
            structs written ahead of the module's struct, [lifted_pp] any top-level
            declarations that were lifted out of local function bodies during
            translation, and [lifted_specs_pp] the forward declarations of the
            functions among those, which are due before the struct rather than
            after it. *)
let pp_wrapper_module_dual cx ~is_header ctx mp func_sels =
  (* Each element's functions, what it lifts out to follow the struct, and
     what it lifts out ahead of the struct. *)
  let process_sel (_l, se) =
    match wrapper_element cx ~module_:mp se with
    | Wrapper_nothing -> ([], [], [])
    | Wrapper_instance _ when not is_header -> ([], [], [])
    | Wrapper_instance (r, a, t) ->
      (* The helpers lifted out of its methods come first: the instance
         struct calls them.  Its struct goes ahead of the module's when it
         can ({!Entities.precedes_wrapper}), and the methods it defines out
         of line follow the helpers. *)
      let ds, helpers = Entities.instance_entity ~lifted:true cx ~module_:mp r a t in
      let placed = Entities.instance_placed r ds helpers in
      if Entities.precedes_wrapper cx ~module_:mp ~helpers ds then
        let follows (_, (d : Cpp_ir.Lowered.Decl.t)) =
          Option.has_some (Cpp_passes.Unit_program.helper d)
          || match d with Member_definition _ -> true | _ -> false
        in
        let after, ahead = List.partition follows placed in
        ([], after, ahead)
      else ([], placed, [])
    | Wrapper_functions (fallback, generate) ->
      let gs = generate () in
      record_funs ~fallback gs;
      let lifted = List.concat_map (fun g -> g.lifted) gs in
      List.iter (dbg_lifted cx ~site:"wrapper-dterm" ~module_:mp) lifted;
      (with_fallback fallback gs, Entities.helpers_placed lifted, [])
  in
  let generated = List.map process_sel func_sels in
  let all_results = file_views cx ~is_header (List.map (fun (fs, _, _) -> fs) generated) in
  let all_lifted = List.concat_map (fun (_, l, _) -> l) generated in
  let all_ahead = List.concat_map (fun (_, _, l) -> l) generated in
  (* The declarations of its functions are members of its struct -- its
     own, or one an inductive of its name writes -- and everything else it
     writes is an element of it, all printed as the tree spells them. *)
  let render_sel_specs (specs, _) =
    Cpp_ast.concat fnl (List.map (fun (d, env) -> Leaf_plan.unprinted ctx ~module_:mp env d) specs)
  in
  let element = element_decl ~module_:mp ~homed:[] ctx in
  let render_sel_defs (_, defs) = Cpp_ast.concat fnl (List.map (fun (d, env) -> element env d) defs) in
  let specs = Cpp_ast.module_body mp (if is_header then List.map render_sel_specs all_results else []) in
  let defs_pp = joined render_sel_defs all_results in
  (* A lifted helper is emitted after the struct it was lifted out of, and its
     callers are inside that struct, so by the time the definition appears the
     name has already been used.  A wrapper struct's own members do not have
     this problem -- {!Core_to_cpp.Lower_decl.gen_dfuns_dual} declares them all before defining any --
     and this is the same repair for the one kind of function that path never
     reaches, because it is not a member.  Only functions: a lifted struct is
     already forward-declared where structs are, and a declaration of anything
     else is either illegal or a second definition.

     Both halves come out of one split so they state one template head, and the
     definition emitted here is the split's, not the one that went in.  Only
     the header writes either. *)
  let lifted_split =
    if is_header then List.map (lifted_views cx ~module_:mp) all_lifted else []
  in
  let lifted_pp = joined (fun (def, _) -> element (empty_env ()) def) lifted_split in
  let lifted_specs_pp = joined (element (empty_env ())) (List.filter_map snd lifted_split) in
  let ahead_pp =
    joined (fun h -> element (empty_env ()) (fst (lifted_views cx ~module_:mp h))) (if is_header then all_ahead else [])
  in
  let elements = Cpp_ast.elements ~source:mp in
  (specs, elements defs_pp, elements ahead_pp, elements lifted_pp, elements lifted_specs_pp)

(** The analysis of the structure being rendered, as the backend's plans
    for the unit hold it ({!Unit_plan.Cpp_state.plans}).

    Absent means a pass was started without {!prepare_structure}, which is a
    bug in the caller rather than a structure with nothing to say. *)
let get_structure_analysis cx =
  match (Core_to_cpp.Lowering_state.plans cx).analysis with
  | Some a -> a
  | None ->
    CErrors.anomaly (Pp.str "cpp: rendering a structure that was never analysed")

(** The module plan a structure analysis decides, with the functor concept
    scopes, which rendering reads from here, installed.

    Every field of {!Core_plan.Structure.t} but [sorted_modules] exists to be
    read while rendering, so they are all taken here: rendering only ever
    reads what they decide, and so cannot render a use before the decision it
    depends on has been made.  The record is destructured field by field under
    warning 9, which is what makes a field added to the analysis and not
    handled here a compile error rather than a decision nothing acts on. *)
let module_plan_of_analysis
    ({ sorted_modules;
       global_scope_enums;
       collision_wrappers;
       wrapper_bystanders;
       functor_app_sources;
       eponymous_records;
       functor_concept_scopes = scopes;
       concept_renames;
       modtype_concept_renames;
       lifted_instances;
       _ } :
      Core_plan.Structure.t ) : Core_plan.Module_plan.t =
  functor_concept_scopes := scopes;
  let wrapped =
    List.filter_map
      (fun (mi : Core_plan.Structure.module_info) ->
        Option.map (fun name -> (mi, name)) mi.wrapper_name )
      sorted_modules
  in
  { global_scope_enums;
      concept_names = concept_renames;
      modtype_concept_names = modtype_concept_renames;
      functor_app_sources;
      eponymous_records =
        List.map
          (fun record ->
            (* An eponymous record is a record inductive of the structure
               being extracted ({!Core_plan.Structure.collect_eponymous_records}),
               so its parameters are known. *)
            let type_params =
              match record with
              | GlobRef.IndRef (kn, _) -> (
                match Base.Table.get_ind_num_param_vars_opt kn with
                | Some n -> n
                | None ->
                  CErrors.anomaly
                    Pp.(str "Crane: the eponymous record " ++ GlobRef.print record
                        ++ str " is not an extracted inductive.") )
              | _ ->
                CErrors.anomaly
                  Pp.(str "Crane: the eponymous record " ++ GlobRef.print record ++ str " is not an inductive.")
            in
            {Core_plan.Module_plan.record; type_params} )
          eponymous_records;
      namespace_scope_refs = lifted_instances;
      wrappers =
        List.map (fun (mp, name) -> (mp, name, Some Core_plan.Module_plan.Flattened)) collision_wrappers
        (* A bystander is nested inside the wrapper, not flattened into it. *)
        @ List.map (fun (mp, name) -> (mp, name, Some Core_plan.Module_plan.Bystander)) wrapper_bystanders
        @ List.map (fun ((mi : Core_plan.Structure.module_info), name) -> (mi.modpath, name, None)) wrapped;
      (* Not everything a wrapper module declares ends up inside the wrapper
         struct.  A type alias is emitted at global C++ scope as
         [using T = ...;], and a type class instance is lifted out to namespace
         scope by {!pp_wrapper_module_dual}, for the reason recorded at
         [Wrapper_instance] ({!wrapper_element}).  Either way the struct qualifiers
         ({!Unit_plan.Cpp_names.struct_scopes_for}) must not write [Wrapper::] in
         front of the name in the .cpp file.  Which module a declaration is
         emitted in is layout, so it is settled here rather than while
         emitting it. *)
      global_scope_types =
        List.concat_map
          (fun ((mi : Core_plan.Structure.module_info), _) ->
            List.filter_map
              (fun (_l, se) ->
                match se with
                | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {entity = r; _}) -> Some r
                | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; type_ = t; _})
                  when is_typeclass_instance t -> Some r
                | _ -> None )
              mi.sels )
          wrapped;
      (* Planned once the wrappers holding declarations are
         ({!plan_concept_prerequisites}). *)
      concept_prerequisites = [] }

(** Decide everything about the structure that does not depend on which file is
    being written, record what rendering reads of it here, and return its
    {!Core_plan.Module_plan} -- the layout -- for the target plan to hold.

    {!Core_plan.Structure} runs here, once per unit and before either file is
    rendered: the tables it fills are read by both the header and the
    implementation, so they must hold one answer, decided before anything
    renders, which is what lets the layout be planned ahead. *)
let prepare_structure cx (u : Unit_plan.Context.t) s =
  let analysis, names =
    Base.Common.detect_sibling_module_inductive_collisions s;
  method_registry :=
    Some
      ( match !global_method_registry with
      | Some reg -> reg
      | None ->
        Core_plan.Method_registry.create s );
  (* Every unit's renaming tables start empty, a registry built once for the
     whole program ahead of separately extracted units among them. *)
  Core_plan.Method_registry.reserve_names (get_method_registry ());
  let analysis = Core_plan.Structure.analyze (get_method_registry ()) s in
  (* Whether an inductive is a flat struct, and whether a type is an axiom,
     are properties of their declarations; every reader, before or after the
     declaration is generated, gets one answer. *)
  Core_passes.Modutil.struct_iter
    (function
      | Core.Decl.Inductive {entity = kn; definition = (ind : Core.Inductive.t)} ->
        Array.iteri
          (fun i _ ->
            let r = GlobRef.IndRef (kn, i) in
            if Base.Table.is_flat_inductive_packet kn ind i then
              Base.Table.add_flat_inductive r )
          ind.packets
      | Core.Decl.Type_alias {entity = r;
                              body = Core.Type.Axiom; _} when (not (is_any_inline_custom r))
                                && Base.Table.singleton_class_method r = None ->
        Cpp_passes.Erasure.register_axiom_type r;
        Base.Table.add_erased_type_const r
      | _ -> () )
    (fun _ -> ())
    (fun _ -> ())
    s;
    (analysis, Core_plan.Name_resolution.create u.modules s)
  in
  (module_plan_of_analysis analysis, names, analysis)

(** The functions registered as methods of each packet of the inductive
    [kn] -- its projections apart, which its struct declares itself --, each
    with the packet's reference and the variables it is generated at: an
    eponymous record's own declaration's, which its methods are generated
    with, and otherwise those of the inductive's struct.  The candidates of a
    packet come in [order]. *)
let registered_methods cx ?(order = Fun.id) kn (ind : Core.Inductive.t) =
  let analysis = get_structure_analysis cx in
  List.concat
    (List.mapi
       (fun i (p : Core.Inductive.Packet.t) ->
         let ind_ref = GlobRef.IndRef (kn, i) in
         if is_custom ind_ref || is_monad ind_ref then []
         else
           let vars =
             if List.exists (globref_equal ind_ref) analysis.eponymous_records then p.type_variables
             else Base.Common.ind_struct_tparams kn ind p
           in
           List.filter_map
             (fun ((r, _, _, _) as candidate) ->
               if Base.Table.is_projection r then None else Some (ind_ref, vars, candidate) )
             (order (Core_plan.Method_registry.get_candidates (get_method_registry ()) ind_ref)) )
       (Array.to_list ind.packets) )

(** [walk_as_rendered ?reversed ~decl s] calls [decl ~wrapper ~module_ se]
    at each declaration element [se] of [s], an element of the module
    [module_], in the order the renders reach them or,
    if [reversed], the reverse, with what generating a declaration reads of
    the render's walk set as the render sets it: the visibility, the
    inductives local to the enclosing modules, the declarations of the
    structure being walked, and each module's frame ({!Unit_plan.Module_frame}).  The
    scope the header writes each module's body in is planned on the way
    ({!Entities.plan_header_scope}), from the module's frame and whether its
    class concepts, generated here ({!Entities.concept}), name its members.
    [wrapper] says [se] is
    one of a wrapper module's own elements, which a render generates as the
    wrapper's ({!pp_wrapper_module_dual}), before any inductive is made
    local; [after_wrapper ()] once a wrapper module's elements have all
    been walked, still inside it; [classes ~module_ cs] at the classes [cs]
    whose concepts the header writes outside the struct declaring them, as
    elements of [module_]: a module's, as {!declared_classes} gives them, just
    before [after_module], and a collision struct's own, once its elements
    have all been walked, still inside its file module, which they are
    elements of; [after_module ~module_ frame sel] once
    the body of a module of elements [sel], an element of [module_], has
    been walked, still in its frame [frame] but no longer inside it;
    [in_body ~wrapper mp sel] once the elements
    [sel] of a module [mp] written as a struct -- a wrapper module, or a
    module of the unit's -- have all been walked, still inside it;
    [modtype ~module_ path ~params mt] at each module type
    [mt] whose concept the header writes, where it writes it: a module's
    in its frame, a top-level one in place, a functor body's at the
    functor, each generated as an element of the module whose element the
    module type, module or functor is.  A
    functor's body is walked as the class
    template it becomes,
    its parameters visible in it.  Returns the frame and the concepts it
    planned for each module ({!Unit_plan.Cpp_state.plans}). *)
let walk_as_rendered cx ?(reversed = false) ?(after_wrapper = ignore) ?(classes = fun ~module_:_ _ -> ())
    ?(after_module = fun ~module_:_ _ _ -> ()) ?(in_body = fun ~wrapper:_ _ _ -> ())
    ?(modtype = fun ~module_:_ _ ~params mt -> Core_to_cpp.Concept.generate cx ~params mt)
    ~decl s =
  let order l = if reversed then List.rev l else l in
  let analysis = get_structure_analysis cx in
  let frames = ref ModPath.Map.empty and concepts = ref ModPath.Map.empty in
  let header = ref {Entities.in_struct = false; concepts_hoisted = false} in
  let in_module mp sel k =
    Entities.plan_header_scope mp !header;
    setting current_structure_decls sel k
  in
  let in_header_scope scope k = setting header scope k in
  let modtypes ~module_ mp ~params sel =
    List.filter_map
      (function l, Core.Module.Structure_item.Module_type m ->
        Some (MPdot (mp, l), modtype ~module_ (MPdot (mp, l)) ~params m) | _ -> None)
      sel
  in
  (* A module's frame, as the render enters its body: the eponymous state
     and promotion the frame says, and the header's scope worked out as the
     header works it out ({!pp_structure_elem}), from whether the module's
     class concepts name its members. *)
  let in_module_frame ~module_ mp sel k =
    let name = Unit_plan.Cpp_names.module_declared_name mp in
    let frame =
      Unit_plan.Module_frame.of_module (Core_to_cpp.Lowering_state.unit_context cx) mp ~name sel
        ~enclosing:!current_structure_decls
    in
    frames := ModPath.Map.add mp frame !frames;
    let outer = !header in
    let class_concepts =
      List.map
        (fun (_, r, fields) -> (Class r, concept_names_member mp (Entities.concept cx ~module_ r fields)))
        (declared_classes sel)
    in
    let hoisted_here = (not outer.in_struct) && List.exists (fun (_, names) -> not names) class_concepts in
    let scope =
      { Entities.in_struct = outer.in_struct || not frame.concept_collision;
        concepts_hoisted = outer.concepts_hoisted || hoisted_here }
    in
    with_module_frame @@ fun () ->
    eponymous_type_ref := frame.eponymous_type;
    eponymous_record := frame.eponymous_record;
    method_candidates := frame.method_candidates;
    let modtypes =
      List.map
        (fun (path, c) -> (Modtype path, Cpp_ast.Modtype_concept.names_member mp c))
        (modtypes ~module_ mp ~params:[] sel)
    in
    let plan = Entities.plan_concepts ~nested:outer.in_struct ~classes:class_concepts ~modtypes in
    concepts := ModPath.Map.add mp plan !concepts;
    let with_promotion k =
      match frame.promoted with Some _ -> setting eponymous_promote_ref frame.eponymous_type k | None -> k ()
    in
    with_promotion (fun () -> in_header_scope scope k);
    classes ~module_ (declared_classes sel);
    after_module ~module_ frame sel
  in
  let rec elem ~wrapper ~module_ (l, se) =
    match se with
    | Core.Module.Structure_item.Declaration _ -> decl ~wrapper ~module_ se
    | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Functor _ as me; _} ->
      let rec split params = function
        | Core.Module.Expr.Functor {parameter = mbid; body = me; _} -> split (params @ [MPbound mbid]) me
        | body -> (params, body)
      in
      let params, body = split [] me in
      (match body with Core.Module.Expr.Structure {path = body_mp; items = sel} ->
        ignore (modtypes ~module_ body_mp ~params sel) | _ -> ());
      in_header_scope {!header with in_struct = true} (fun () -> module_expr body)
    | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {items = sel; _} as me; _} ->
      in_module_frame ~module_ (MPdot (module_, l)) sel (fun () -> module_expr me)
    | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} -> module_expr core_mod_expr
    | Core.Module.Structure_item.Module_type m -> ignore (modtype ~module_ (MPdot (module_, l)) ~params:[] m)
  and module_expr = function
    | Core.Module.Expr.Structure {path = mp; items = sel} ->
      in_module mp sel (fun () ->
          Core_to_cpp.Lowering_state.generating_in cx mp (fun () ->
              List.iter (elem ~wrapper:false ~module_:mp) (order sel);
              in_body ~wrapper:false mp sel ) )
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ | Core.Module.Expr.Functor _ -> ()
  in
  List.iter
    (fun (mi : Core_plan.Structure.module_info) ->
      if mi.wrapper_name <> None then
        in_module mi.modpath mi.sels (fun () ->
            Core_to_cpp.Lowering_state.generating_in cx mi.modpath (fun () ->
                List.iter (elem ~wrapper:true ~module_:mi.modpath) (order mi.sels);
                after_wrapper ();
                in_body ~wrapper:true mi.modpath mi.sels ) ) )
    (order analysis.sorted_modules);
  List.iter
    (fun (mi : Core_plan.Structure.module_info) ->
      if mi.wrapper_name = None then
        let collision = wraps_children cx mi.modpath mi.sels in
        in_header_scope {!header with in_struct = collision} (fun () ->
            in_module mi.modpath mi.sels (fun () ->
                Core_to_cpp.Lowering_state.generating_in cx mi.modpath (fun () ->
                    List.iter (elem ~wrapper:false ~module_:mi.modpath) (order mi.sels);
                    if collision then classes ~module_:mi.modpath (declared_classes mi.sels) ) ) ) )
    (order analysis.sorted_modules);
  (!frames, !concepts)

(** The callable plan of each function the renders will generate, in the
    order of the unit's modules and declarations, or the reverse if
    [reversed]: planned before anything is rendered
    ({!Core_to_cpp.Lower_decl.plan_function}), so that a call rendered ahead of its callee
    reads the head the callee is declared with.

    The modules are walked as a render walks them, for the two things a head
    is converted against: the visibility, and the inductives local to
    the enclosing modules.  Only what a render generates as a function is
    planned: a method, a projection, an inline custom and an alias's copy are
    not, and neither is a wrapper module's monadic constant, which no render
    generates at all.  Planning one of those would hand its call sites a head
    other than the one they assume; missing one is reported when it is
    generated ({!Core_plan.Callable_abi.check}).

    An instance's struct is planned beside, each of its methods by name
    ({!Entities.plan_instance_methods}).

    A method is planned where its inductive is declared, for each function
    registered as one ({!Core_to_cpp.Lower_decl.plan_method}): at the variables of an
    eponymous record's own declaration, which its methods are generated
    with, and otherwise at those of the inductive's struct. *)
let plan_callables cx ?(reversed = false) s =
  let order l = if reversed then List.rev l else l in
  let plans = ref [] in
  let instance_plans = ref [] in
  let plan ~fixpoint r a t =
    if not (is_any_inline_custom r || Base.Table.is_projection r || is_registered_method r <> None)
    then Option.iter (fun abi -> plans := abi :: !plans) (Core_to_cpp.Lower_decl.plan_function cx ~fixpoint r a t)
  in
  let plan_methods kn ind =
    List.iter
      (fun (ind_ref, vars, candidate) ->
        plans := Core_to_cpp.Lower_decl.plan_method cx ind_ref vars candidate :: !plans )
      (registered_methods cx ~order kn ind)
  in
  (* A monadic constant is generated as a recursive group of one. *)
  let plan_decl ~wrapper = function
    | Core.Decl.Value {entity = r; body = a; type_ = (Core.Type.Global_app {head = ty; _} as t)} when is_monad ty ->
      if not wrapper then plan ~fixpoint:true r a t
    | Core.Decl.Value {entity = r; body = a; type_ = t} when not (is_typeclass_instance t) -> plan ~fixpoint:false r a t
    | Core.Decl.Value {entity = r; body = a; type_ = t} ->
      instance_plans := (r, Entities.plan_instance_methods cx r a t) :: !instance_plans
    | Core.Decl.Recursive_group fds ->
      List.iter
        (fun (fd : Core.Recursion.Definition.t) -> plan ~fixpoint:true fd.entity fd.body fd.type_)
        (order (Core.Nonempty.to_list fds))
    | Core.Decl.Inductive {entity = kn; definition = ind} -> plan_methods kn ind
    | Core.Decl.Type_alias _ -> ()
  in
  let frames, concepts =
    walk_as_rendered cx ~reversed
      ~decl:(fun ~wrapper ~module_:_ -> function Core.Module.Structure_item.Declaration d ->
          plan_decl ~wrapper d | _ -> ())
      s
  in
  ((List.rev !plans, List.rev !instance_plans), (frames, concepts))

(** The eponymous record of a module of frame [frame] that the header merges
    into the module's struct, with its fields and packet, if it has one: a
    record merged into a struct that is not a promoted inductive's. *)
let merged_eponymous_record (frame : Unit_plan.Module_frame.t) =
  match frame.eponymous_record with
  | Some record when frame.promoted = None -> Some record
  | Some _ | None -> None

(** The record, variables and candidates of the methods the header gives
    the eponymous record of a module of frame [frame], if it gives any. *)
let eponymous_record_methods (frame : Unit_plan.Module_frame.t) =
  Option.map
    (fun (r, _, (packet : Core.Inductive.Packet.t)) ->
      (r, packet.type_variables, record_method_candidates frame.method_candidates))
    (merged_eponymous_record frame)

(** Convert the types of the fields the header writes for the eponymous
    record of a module of frame [frame], if it writes any. *)
let convert_eponymous_record_fields cx ~module_ frame =
  Option.iter
    (fun (r, fields, (packet : Core.Inductive.Packet.t)) ->
      ignore (Entities.record_field_types cx ~module_ r packet.type_variables fields))
    (merged_eponymous_record frame)

(** [generating_ahead f] runs [f], the walk that generates every
    declaration the renders write before either file is rendered, so that
    generation is decided once for the whole unit and rendering only reads
    it: each declaration as {!Entities.generate} generates it, each of a wrapper
    module's own as {!pp_wrapper_module_dual} does, in the module the render
    generates it in, an inductive, an alias and a concept in the scope the
    header writes their module in.  What is generated is recorded for both
    files ({!Entities.generating_ahead}); the renders take it from there. *)
let generating_ahead f = Entities.generating_ahead f

(** What finishing [aheads] takes: what each generated, in the order
    generated, and then the helpers lifted out of them and what they handed
    on with them, once every function they may call is finished.  Each
    declaration is under the id its generation gave it, which does not
    depend on the order of [aheads]. *)
let finishing (aheads : Entities.ahead list) =
  List.concat_map (fun (a : Entities.ahead) -> a.finishing) aheads
  @ List.concat_map
      (fun (a : Entities.ahead) ->
        List.map (fun d -> Cpp_passes.Unit_program.job (Entities.helper_id d) d) a.helpers @ a.handed_on )
      aheads

(** Finish what the walk generated, then drop entities the files do not use. *)
let finish_ahead ?(unused = fun _ -> Base.Entity_id.Set.empty) u ~entry_point (aheads : Entities.ahead list) =
  let entities = List.concat_map (fun (a : Entities.ahead) -> a.entities) aheads in
  let helpers = List.concat_map (fun (a : Entities.ahead) -> a.helpers) aheads in
  let generation = Cpp_passes.Unit_program.generation ~entities ~helpers ~entry_point (finishing aheads) in
  let program = Cpp_passes.Unit_program.finish ~check_control:Control_to_cpp.Lower.check_lowered u generation in
  Cpp_passes.Unit_program.check_finished program;
  let unused = unused program in
  let program = Cpp_passes.Unit_program.without u (fun e -> Base.Entity_id.Set.mem e unused) program in
  (unused, program)

(** Headers from the finished declarations and the leaves generated
    separately from them, for the shared unit preamble. *)
let headers_ahead u program =
  List.sort_uniq Stdlib.compare
    (Cpp_passes.Unit_program.demands program
    @ List.concat_map (Cpp_passes.Demands.of_modtype_concept u) (Entities.generated_concepts ())
    @ List.concat_map (Cpp_passes.Demands.of_type u) (Entities.generated_record_field_types ()))

(** Generate and finish the one declaration [d], an element of [module_]. *)
let generate_decl_ahead cx plan ~module_ d =
  Core_to_cpp.Lowering_state.with_generation_plan cx plan @@ fun () ->
  let u = Unit_plan.Context.planned_context plan in
  generating_ahead @@ fun () ->
  let ahead, entry_point =
    Core_to_cpp.Lowering_state.collecting_entry_point cx (fun () -> Entities.generate_ahead cx ~module_ d)
  in
  snd (finish_ahead u ~entry_point [ahead])

(** What the modules of the structure [s] name around their declarations,
    as {!pp_structure_elem} writes them: the concept constraining a functor's
    parameter, the functor and arguments of an application, the module an
    alias or a derived functor stands for, and the concept a module is
    asserted to satisfy. *)
let structure_module_names cx s =
  let concept mt =
    match concept_of_mt mt with
    | Some kn ->
      Unit_plan.Cpp_resolution.Modtype_concept kn :: List.map (fun p -> Unit_plan.Cpp_resolution.Module p) (concept_extra_args kn)
    | None -> []
  in
  let module_ (m : Cpp_ast.module_ref) = Unit_plan.Cpp_resolution.Module m.path in
  let application me =
    let {Cpp_ast.functor_; args} = application_of me in
    List.map module_ (functor_ :: args)
  in
  let rec functor_params =
    function
    | Core.Module.Type.Functor {parameter_type = mt; result = rest; _} -> concept mt @ functor_params rest
    | _ -> [] in
  let rec elems ~in_struct mp sel =
    List.concat_map
      (function
        | l, Core.Module.Structure_item.Module (m : Core.Module.t) ->
          module_expr ~in_struct (MPdot (mp, l)) m.type_ m.expr
        | _, (Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _) -> [] )
      sel
  and module_expr ~in_struct mp mt = function
    | Core.Module.Expr.Functor {parameter_type = param; body; _} -> concept param @ functor_body mp body
    | Core.Module.Expr.Apply _ as me -> application me @ concept mt
    | Core.Module.Expr.Structure {path = body_mp; items = sel} ->
      (if Unit_plan.Module_frame.concept_collision (layout cx) mp sel then [] else concept mt) @ elems ~in_struct:true body_mp sel
    | Core.Module.Expr.Path target -> (
      match functor_params mt with [] when is_modfile target && in_struct -> []
        | ps -> Unit_plan.Cpp_resolution.Module target :: ps )
  and functor_body mp = function
    | Core.Module.Expr.Functor {parameter_type = param; body; _} -> concept param @ functor_body mp body
    | Core.Module.Expr.Structure {path = body_mp; items = sel} -> elems ~in_struct:true body_mp sel
    | Core.Module.Expr.Apply _ as me -> application me
    | Core.Module.Expr.Path base -> [Unit_plan.Cpp_resolution.Module base]
  in
  List.concat_map (fun (mp, sel) -> elems ~in_struct:false mp sel) s

(** The files the unit [s], of context [u], names are written through, read off what was
    generated ahead of its files where the printer writes it
    ({!Cpp_passes.Demands.globals_of_decl}): the finished program's, the
    types of the eponymous record fields generated with it, and what the
    module-type concepts generated with it name; and off the modules of [s]
    ({!structure_module_names}). *)
let files_named_ahead cx u program s =
  let unit_files = List.filter_map (fun (mp, _) -> if is_modfile mp then Some mp else None) s in
  let globals =
    Cpp_passes.Unit_program.globals program
    @ List.concat_map Cpp_passes.Demands.globals_of_type (Entities.generated_record_field_types ())
  in
  let keys = List.map snd (List.concat_map (Concepts.concept_body_names cx u) (Entities.generated_concepts ())) in
  List.filter_map (Base.Common.file_named_by ~unit_files) globals
  @ List.filter_map (Unit_plan.Cpp_names.file_named_by_key ~unit_files) (keys @ structure_module_names cx s)
  |> List.sort_uniq ModPath.compare

(** The customs the unit's files write, read off what was generated ahead of
    them as resolving it asks for their texts ({!Leaf_plan.global_names}):
    the finished program's declarations, the types of the
    eponymous record fields generated with it, and the module-type concepts
    generated with it ({!Concepts.concept_body_names}). *)
let customs_written_ahead cx u program =
  let globals =
    List.concat_map (Leaf_plan.declaration_globals u) (Cpp_passes.Unit_program.finished program)
    @ List.concat_map Leaf_plan.type_globals (Entities.generated_record_field_types ())
  in
  let keys =
    Leaf_plan.global_names u [[]] globals
      @ List.concat_map (Concepts.concept_body_names cx u) (Entities.generated_concepts ())
  in
  List.fold_left
    (fun customs -> function _, Unit_plan.Cpp_resolution.Custom_text r -> Core.Ref.User.Set.add r customs | _ -> customs)
    Core.Ref.User.Set.empty keys

(** Plan what the unit's function bodies read ({!Unit_plan.Cpp_state.plan_function_reads}):
    the globals every finished declaration but a variable's names.  A
    variable's initialiser is not a function body: what it reads it reads
    where the variable is initialised, and so is defined there before it.
    Struct fields carry no initialiser, so a struct counts whole (its
    methods). *)
let plan_function_reads program =
  let rec function_globals : Cpp_ir.Resolved.Decl.t -> _ = function
    | Variable _ -> []
    | Template (_, _, d) -> function_globals d
    | Namespace (_, ds) -> List.concat_map function_globals ds
    | d ->
      let globals = ref [] in
      Cpp_ir.Globrefs.iter (fun r -> globals := r :: !globals) d;
      !globals
  in
  Unit_plan.Cpp_state.plan_function_reads
    (List.fold_left
       (fun reads d -> List.fold_right Core.Ref.Can.Set.add (function_globals d) reads)
       Core.Ref.Can.Set.empty (Cpp_passes.Unit_program.finished program))

let generate_ahead cx plan ~prunable s =
  Core_to_cpp.Lowering_state.with_generation_plan cx plan @@ fun () ->
  let u = Unit_plan.Context.planned_context plan in
  generating_ahead @@ fun () ->
  (* Everything is generated first, and finished after ({!finish_ahead}).  A
     wrapper's functions are finished as one group, as {!file_views} finishes
     them. *)
  let wrapper_functions = ref [] in
  let aheads = ref [] in
  let later (a : Entities.ahead) = aheads := a :: !aheads in
  let lifted helpers = later {Entities.nothing_ahead with helpers} in
  let (), entry_point =
    Core_to_cpp.Lowering_state.collecting_entry_point cx @@ fun () ->
    ignore @@ walk_as_rendered cx ~modtype:(Entities.modtype_concept cx)
      ~classes:(fun ~module_ ->
        List.iter (fun (_, r, fields) ->
            let d = Entities.concept cx ~module_ r fields in
            later
              { Entities.nothing_ahead with
                entities = [Entities.entity r [Entities.concept_id r] []];
                finishing = [Cpp_passes.Unit_program.job (Entities.concept_id r) d] } ) )
      ~after_module:(fun ~module_ frame _ ->
        convert_eponymous_record_fields cx ~module_ frame;
        Option.iter
          (fun (r, vars, candidates) ->
            let fields, hs = Entities.record_methods cx ~module_ r vars candidates in
            later
              { Entities.nothing_ahead with
                entities = record_method_entities r fields hs;
                finishing =
                  (if fields <> [] then [Entities.record_methods_finishing r vars fields] else []);
                helpers = hs } )
          (eponymous_record_methods frame) )
      ~after_wrapper:(fun () ->
        let elements = List.rev !wrapper_functions in
        later (Entities.functions_ahead elements);
        wrapper_functions := [] )
      ~decl:(fun ~wrapper ~module_ se ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind} as d) ->
          List.iter
            (fun (ind_ref, vars, candidate) ->
              lifted (Core_to_cpp.Lower_decl.generate_method_ahead cx ind_ref vars candidate) )
            (registered_methods cx kn ind);
          later (Entities.generate_ahead cx ~module_ d)
        | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias _ as d) ->
          later (Entities.generate_ahead cx ~module_ d)
        | _ when wrapper -> (
          match wrapper_element cx ~module_ se with
          | Wrapper_functions (fallback, generate) ->
            wrapper_functions := (fallback, generate ()) :: !wrapper_functions
          | Wrapper_instance (r, a, t) ->
            (* Lifted out of the wrapper whole, after its helpers. *)
            let ds, hs = Entities.instance_entity ~lifted:true cx ~module_ r a t in
            later
              { Entities.nothing_ahead with
                entities = [Entities.entity r (Entities.instance_ids r ds) hs];
                helpers = hs;
                handed_on = Entities.instance_jobs r ds }
          | Wrapper_nothing -> () )
        | Core.Module.Structure_item.Declaration d -> later (Entities.generate_ahead cx ~module_ d)
        | _ -> ())
      s
  in
  let aheads = List.rev !aheads in
  let roots = List.concat_map Cpp_passes.Demands.globals_of_type (Entities.generated_record_field_types ()) in
  let unused, program = finish_ahead ~unused:(Unused_types.decide ~prunable ~roots s) u ~entry_point aheads in
  let headers = headers_ahead u program in
  let s = Unused_types.without unused s in
  let named = List.filter_map (function Unit_plan.Cpp_resolution.Module p -> Some p | _ -> None) (structure_module_names cx s) in
  let rec modules parent acc = function
    | l, Core.Module.Structure_item.Module ({expr = Core.Module.Expr.Structure {path; items}; _} : Core.Module.t) ->
      let mp = MPdot (parent, l) in
      let acc = if List.exists (fun p -> ModPath.equal p mp || ModPath.equal p path) named then acc else ModPath.Set.add mp acc in
      List.fold_left (modules path) acc items
    | _ -> acc
  in
  unnamed_dependency_modules :=
    List.fold_left (fun acc (mp, sel) -> if prunable mp then List.fold_left (modules mp) acc sel else acc) ModPath.Set.empty s;
  (* A body is a function of its declaration, not of the bodies generated or
     finished before it: under [CRANE_CHECK_IR] everything is finished and
     generated again in the reverse order and must come out the same, so no
     body can depend on what happened to be generated before it. *)
  if Base.Probe.checking () then (
    Core_to_cpp.Lowering_state.with_finished_program cx program @@ fun () ->
    Entities.regenerating @@ fun () ->
    Cpp_passes.Unit_program.refinish ~check_control:Control_to_cpp.Lower.check_lowered u program (finishing (List.rev aheads));
    ignore @@ walk_as_rendered cx ~reversed:true ~modtype:(Entities.modtype_concept cx)
      ~after_module:(fun ~module_ frame _ ->
        convert_eponymous_record_fields cx ~module_ frame;
        Option.iter
          (fun (r, vars, candidates) -> ignore (Entities.record_methods cx ~module_ r vars candidates))
          (eponymous_record_methods frame) )
      ~decl:(fun ~wrapper ~module_ se ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind} as d) ->
          Entities.regenerate_ahead cx ~module_ d;
          List.iter
            (fun (ind_ref, vars, candidate) -> Core_to_cpp.Lower_decl.check_method_ahead cx ind_ref vars candidate)
            (registered_methods cx ~order:List.rev kn ind)
        | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias _ as d) -> Entities.regenerate_ahead cx ~module_ d
        | _ when wrapper -> (
          match wrapper_element cx ~module_ se with
          | Wrapper_functions (_, generate) -> ignore (generate () : Core_to_cpp.Lower_decl.generated_fun list)
          | Wrapper_instance (r, a, t) ->
            ignore (Entities.instance_entity ~lifted:true cx ~module_ r a t : Entities.generated * Cpp_ir.Lowered.Decl.t list)
          | Wrapper_nothing -> () )
        | Core.Module.Structure_item.Declaration d -> Entities.regenerate_ahead cx ~module_ d
        | _ -> ())
      s );
  (s, program, headers)

(** The declarations the header writes in the struct of the module [mp] of
    elements [sel], read off what was generated ahead of the files
    ({!Entities.header_element_ahead}), or [None] where the struct holds
    something more: a nested module or module type, a concept, the fields of
    a merged record, a helper's definition.  A wrapper module's struct holds
    the declarations of its functions ({!pp_wrapper_module_dual}); any other
    module's holds what each of its elements is written as there, read as
    a member of its struct. *)
let struct_members cx ~wrapper mp sel =
  let decls (rendered : Entities.rendered) = List.map snd rendered in
  if wrapper then
    let generated =
      List.filter_map
        (fun (_, se) ->
          match wrapper_element cx ~module_:mp se with
          | Wrapper_functions (fallback, generate) -> Some (with_fallback fallback (generate ()))
          | Wrapper_instance _ | Wrapper_nothing -> None )
        sel
    in
    Some
      (List.concat_map
         (fun (specs, _) -> List.map fst specs)
         (file_views cx ~is_header:true generated) )
  else
    let frame = Unit_plan.Module_frame.planned (Core_to_cpp.Lowering_state.plans cx) mp in
    if
      frame.promoted <> None || merged_eponymous_record frame <> None || frame.concept_collision
      || declared_classes sel <> []
    then None
    else
      let at = Entities.spelling_position cx ~file:Intf (Member_of mp) in
      List.fold_left
        (fun acc (_, se) ->
          match (acc, se) with
          | None, _ | _, (Core.Module.Structure_item.Module _ | Core.Module.Structure_item.Module_type _) -> None
          | Some members, Core.Module.Structure_item.Declaration d -> (
            match Entities.header_element_ahead cx at ~module_:mp d with
            | {rendered; helpers = []; _} -> Some (members @ decls rendered)
            | {helpers = _ :: _; _} -> None ) )
        (Some []) sel

(** The using-declaration a unit needs for the promoted type variable [id]
    when its file-scope alias is another file's: under separate extraction
    that alias sits in its class's namespace, which a bare name in this one
    does not reach; the [using] gives the name the lookup it has in a
    single-file extraction, a struct's own member still first. *)
let promoted_alias_import files id =
  if Base.Common.get_force_cross_file_qualification () then
    match Base.Table.promoted_type_var_field id with
    | Some g when Option.has_some (Base.Common.resolve_file_qualifier files Type g) ->
      Some ("using " ^ Base.Cpp_name.to_string (Base.Common.resolve_ref_name files Type g) ^ ";")
    | _ -> None
  else None

(** Plan where the header writes what it does not write in place
    ({!file_layout}), which modules' structs it declares ahead of the
    file ({!hoisted_structs}), and which helpers' declarations
    ({!hoisted_helpers}).

    The sections are read off each element the header writes through
    {!pp_structure_elem} -- every one but a wrapper module's functions -- in
    the scope it writes it in: the module's visibility and planned header
    scope ({!Entities.header_scope}).  An element's member definitions go
    last; at namespace scope, an element written as nothing but erasure
    landing pads goes first, and so do the declarations of the helpers it
    places ({!lifted_views}).  The walk reaches the wrapper modules first,
    and the header writes the modules in their order, so the groups are put
    back in that order, by the file module each is written in.

    The structs hoisted are those of wrapper modules, and the modules a file's own
    elements are, written outside every struct and every class template a
    functor becomes -- the struct of a module written further in is placed
    with whatever contains it -- whose members' types name only inductives
    ({!module_members_name_only_inductives}), and whose struct holds nothing
    but static function declarations naming nothing inside another struct.
    Asked of what was generated ahead of the files, in the context the
    header writes each struct in ({!walk_as_rendered}), before either file is
    rendered. *)
let plan_file_layout cx (u : Unit_plan.Context.t) program s =
  Core_to_cpp.Lowering_state.with_finished_program cx program @@ fun () ->
  let hoists ~wrapper mp sel =
    (wrapper
    || (match mp with MPdot (parent, _) -> is_modfile parent | MPfile _ | MPbound _ -> false)
       && outside_every_struct u.scopes mp && not (Core_plan.Scope_plan.templated u.scopes mp))
    && module_members_name_only_inductives sel
    && Option.cata
         (List.for_all (fun d ->
              Leaf_plan.is_static_member_declaration d
              && Entities.names_into_a_struct_as_written cx ~file:Intf (Member_of mp) d = Some false ) )
         false
         (struct_members cx ~wrapper mp sel)
  in
  let analysis = get_structure_analysis cx in
  let position mp =
    let rec file = function MPdot (mp, _) -> file mp | mp -> mp in
    let rec find i = function
      | [] -> List.length analysis.sorted_modules
      | (mi : Core_plan.Structure.module_info) :: rest ->
        if ModPath.equal mi.modpath (file mp) then i else find (i + 1) rest
    in
    find 0 analysis.sorted_modules
  in
  let erased = ref [] and specs = ref [] and member_defs = ref [] and forward = ref [] and homes = ref [] in
  let types = ref Core.Ref.Can.Set.empty in
  let home mp d (rendered : Entities.rendered) =
    List.iter
      (fun (_, d') ->
        List.iter
          (fun (wrapper_ref, name) ->
            match unmerged_wrapper u name with
            | Some wrapped ->
              homes := (position mp, position wrapped, {wrapper = name; wrapper_ref; wrapped; home = d}) :: !homes
            | None -> () )
          (Leaf_plan.unmerged_wrappers_written d') )
      rendered
  in
  let add band mp group = band := (position mp, group) :: !band in
  (* What a declaration of [mp]'s writes is asked as an element of [mp]: the
     inductives its body spells bare are read off that position. *)
  (* The header writes every wrapper module's functions before any module's
     types ({!prepare_file}), and so defines the structs
     lifted out of them first. *)
  let defines ~lifted at mp env d =
    let pass = if lifted then 0 else 1 in
    forward :=
      ((pass, position mp), List.map (fun f -> (lifted, f)) (Leaf_plan.forward_declarations at ~module_:mp env d))
        :: !forward;
    types := List.fold_right Core.Ref.Can.Set.add (Leaf_plan.file_scope_types d) !types
  in
  let element_at mp = Entities.spelling_position cx ~file:Intf (Element_of mp) in
  let wrapper_lifted ~module_ se =
    match wrapper_element cx ~module_ se with
    | Wrapper_nothing -> []
    | Wrapper_instance (r, a, t) ->
      let ds, helpers = Entities.instance_entity ~lifted:true cx ~module_ r a t in
      Entities.instance_placed r ds helpers
    | Wrapper_functions (_, generate) ->
      Entities.helpers_placed (List.concat_map (fun (g : Core_to_cpp.Lower_decl.generated_fun) -> g.lifted) (generate ()))
  in
  let wrapper_functions mp se =
    let at = element_at mp in
    List.iter
      (fun h ->
        plan_helper_hoist cx ~module_:mp h;
        defines ~lifted:true at mp (empty_env ()) (fst (lifted_views cx ~module_:mp h)) )
      (wrapper_lifted ~module_:mp se)
  in
  let element mp d =
    let at = element_at mp in
    let e = Entities.header_element_ahead cx at ~module_:mp d in
    home mp d e.rendered;
    if e.member_defs <> [] then add member_defs mp {Entities.source = mp; declarations = e.member_defs};
    if not at.in_struct then begin
      if e.rendered <> [] && List.for_all is_erased_alias e.rendered then add erased mp {Entities.source = mp;
                                                                                         declarations = e.rendered};
      List.iter (fun (env, d') -> defines ~lifted:false at mp env d') e.rendered;
      List.iter
        (fun h ->
          plan_helper_hoist cx ~module_:mp h;
          let def, spec = lifted_views cx ~module_:mp h in
          defines ~lifted:false at mp (empty_env ()) def;
          Option.iter (fun spec -> add specs mp {Entities.source = mp; declarations = [(empty_env (), spec)]}) spec )
        (Entities.helpers_placed e.helpers)
    end
  in
  let in_writing_order band = List.map snd (List.stable_sort (fun (i, _) (j, _) -> Int.compare i j) (List.rev !band)) in
  Entities.peeking (fun () ->
      ignore @@ walk_as_rendered cx
        ~decl:(fun ~wrapper ~module_ se ->
          match se with
          | Core.Module.Structure_item.Declaration (Core.Decl.Value _ | Core.Decl.Recursive_group _) when wrapper ->
            wrapper_functions module_ se
          | Core.Module.Structure_item.Declaration d -> element module_ d
          | Core.Module.Structure_item.Module _ | Core.Module.Structure_item.Module_type _ -> () )
        ~in_body:(fun ~wrapper mp sel ->
          if hoists ~wrapper mp sel then hoisted_structs := ModPath.Set.add mp !hoisted_structs )
        s );
  let promoted_imports =
    let files = toplevel_visibility (List.filter_map (fun (mp, _) -> if is_modfile mp then Some mp else None) s) in
    List.sort_uniq String.compare
      (List.filter_map (promoted_alias_import files)
         ( Cpp_passes.Unit_program.promoted program
         @ List.concat_map Cpp_passes.Demands.promoted_of_type (Entities.generated_record_field_types ()) ))
  in
  let forward =
    List.concat_map snd
      (List.stable_sort
         (fun ((p, i), _) ((q, j), _) -> if p <> q then Int.compare p q else Int.compare i j)
         (List.rev !forward) )
  in
  file_layout :=
    { erased_aliases = in_writing_order erased;
      lifted_specs = in_writing_order specs;
      member_defs = in_writing_order member_defs;
      forward_decls =
        List.filter_map
          (fun (lifted, (f : Leaf_plan.forward_declaration)) -> if lifted || not f.constrained then Some f else None)
          forward;
      promoted_imports;
      wrapper_homes =
        List.fold_left
          (fun acc (at, own, h) ->
            if at <= own && not (List.exists (fun h' -> ModPath.equal h'.wrapped h.wrapped) acc)
              then acc @ [h] else acc )
          []
          (List.stable_sort (fun (i, _, _) (j, _, _) -> Int.compare i j) (List.rev !homes)) };
  let aliases =
    Core.Ref.Can.Set.fold
      (fun r acc -> match Base.Table.promoted_type_var_name r with Some v -> Id.Set.add v acc | None -> acc)
      !types Id.Set.empty
  in
  Unit_plan.Cpp_state.header_file_scope := Some {types = !types; aliases = aliases}

(** Plan the synthesised templates each file writes
    ({!Leaf_plan.plan_ctor_aliases}), read off what was generated ahead of
    the files where the file writes it, in the scope it writes it in
    ({!walk_as_rendered}): each element's declarations, its helpers and the
    member definitions it gives up; a wrapper module's functions -- in the
    implementation only the definitions it holds, the declarations being
    members of the header's struct -- and, in
    the header, what is lifted out of them and its instances, which the
    header writes as it writes what is lifted ({!lifted_views}); and, in the
    header, a module's class concepts and the fields and methods of the
    record merged into its struct, which are written with the module, in the
    scope that encloses it. *)
let plan_ctor_aliases cx program s =
  Core_to_cpp.Lowering_state.with_finished_program cx program @@ fun () ->
  let written_in file =
    let found = ref [] in
    let written at ds = List.iter (fun d -> found := Leaf_plan.ctor_aliases_written at d :: !found) ds in
    let helpers at ~module_ hs =
      written at
        (List.concat_map
           (fun h -> match lifted_views cx ~module_ h with def, Some spec -> [def; spec] | def, None -> [def])
           hs )
    in
    let header = file = Base.Common.Intf in
    (* What an element of the module [mp] writes is read at the position the
       file writes it at, as an element of [mp]. *)
    let element_at mp = Entities.spelling_position cx ~file (Element_of mp) in
    let element ~module_ d =
      let at = element_at module_ in
      let e : Entities.element =
        if header then Entities.header_element_ahead cx at ~module_ d else Entities.impl_element_ahead cx at ~module_ d
      in
      written at (List.map snd e.rendered);
      helpers at ~module_ (Entities.helpers_placed e.helpers);
      written at (List.map snd e.member_defs)
    in
    let wrapper_element ~module_ se =
      let at = element_at module_ in
      match wrapper_element cx ~module_ se with
      | Wrapper_nothing -> ()
      | Wrapper_instance (r, a, t) ->
        if header then
          let ds, hs = Entities.instance_entity ~lifted:true cx ~module_ r a t in
          helpers at ~module_ (Entities.instance_placed r ds hs)
      | Wrapper_functions (fallback, generate) ->
        let gs = generate () in
        List.iter
          (fun (specs, defs) -> written at (List.map fst (if header then specs @ defs else defs)))
          (file_views cx ~is_header:header [with_fallback fallback gs]);
        if header then
          helpers at ~module_
            (Entities.helpers_placed (List.concat_map (fun (g : Core_to_cpp.Lower_decl.generated_fun) -> g.lifted) gs))
    in
    let classes ~module_ cs =
      if header then
        let at = element_at module_ in
        List.iter (fun (_, r, fields) -> written at [Entities.finished_concept cx r (Entities.concept cx ~module_
          r fields)]) cs
    in
    let after_module ~module_ (frame : Unit_plan.Module_frame.t) _ =
      if header then begin
        let at = element_at module_ in
        Option.iter
          (fun (r, fields, (packet : Core.Inductive.Packet.t)) ->
            let vl = packet.type_variables in
            found :=
              Leaf_plan.ctor_aliases_of_fields at ~vl r
                (Entities.record_field_types cx ~module_ r vl fields) :: !found )
          (merged_eponymous_record frame);
        Option.iter
          (fun (r, vars, candidates) ->
            let fields, hs = Entities.record_methods cx ~module_ r vars candidates in
            if fields <> [] then written at [Entities.finished_record_methods cx r vars fields];
            written at
              (List.map (fun h -> fst (lifted_views cx ~module_ ~may_hoist:false h)) (Entities.helpers_placed hs)) )
          (eponymous_record_methods frame)
      end
    in
    Entities.peeking (fun () ->
        ignore @@ walk_as_rendered cx ~classes ~after_module
          ~decl:(fun ~wrapper ~module_ se ->
            match se with
            | Core.Module.Structure_item.Declaration (Core.Decl.Value _ | Core.Decl.Recursive_group _) when wrapper ->
              wrapper_element ~module_ se
            | Core.Module.Structure_item.Declaration d -> element ~module_ d
            | Core.Module.Structure_item.Module _ | Core.Module.Structure_item.Module_type _ -> () )
          s );
    List.rev !found
  in
  Leaf_plan.plan_ctor_aliases written_in

(* The declarations of [s], a functor's body's among them, in order. *)
let declarations s =
  let rec elems sel =
    List.concat_map
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration d -> [d]
        | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} -> module_expr core_mod_expr
        | Core.Module.Structure_item.Module_type _ -> [] )
      sel
  and module_expr = function
    | Core.Module.Expr.Structure {items = sel; _} -> elems sel
    | Core.Module.Expr.Functor {body; _} -> module_expr body
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> []
  in
  List.concat_map (fun (_, sel) -> elems sel) s

let plan_names s =
  let name k r =
    if is_custom r || is_any_inline_custom r then [] else [(r, Base.Common.pp_global_name k r)]
  in
  List.concat_map
    (function
      | Core.Decl.Inductive {entity = kn; definition = (ind : Core.Inductive.t)} ->
        List.concat
          (List.mapi
             (fun i (p : Core.Inductive.Packet.t) ->
               name Type (GlobRef.IndRef (kn, i))
               @ List.concat
                   (List.init (Array.length p.constructor_argument_types) (fun j ->
                        name Cons (GlobRef.ConstructRef ((kn, i), j + 1)) )) )
             (Array.to_list ind.packets) )
        (* A record's fields, named as its struct spells them. *)
        @ ( match ind.kind with
          | Core.Inductive.Kind.Record fields ->
            List.concat_map (fun (f : Core.Record.Field.t) -> Option.cata (name Type) [] f.projection) fields
          | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive | Core.Inductive.Kind.Type_class _ -> [] )
      | Core.Decl.Type_alias {entity = r; _} -> name Type r
      | Core.Decl.Value {entity = r; _} -> name Term r
      | Core.Decl.Recursive_group fds ->
        List.concat_map (fun (fd : Core.Recursion.Definition.t) -> name Term fd.entity) (Core.Nonempty.to_list fds) )
    (declarations s)

let plan_referenced_names s =
  let seen = ref Core.Ref.User.Set.empty and named = ref [] in
  let name k r =
    if not (Core.Ref.User.Set.mem r !seen) then begin
      seen := Core.Ref.User.Set.add r !seen;
      named := (r, Base.Common.pp_global_name k r) :: !named
    end
  in
  (* The constructors of an inductive a type names, which the code taking a
     value of that type apart spells by their structs; only an inductive of
     the global environment has them to read, not a functor parameter's. *)
  let constructors ((kn, _) as ind) =
    match Base.Table.base_mp (MutInd.modpath kn) with
    | MPbound _ -> ()
    | _ when not (Environ.mem_mind kn (Global.env ())) -> ()
    | _ ->
      let _, mip = Global.lookup_inductive ind in
      Array.iteri
        (fun j _ -> name Cons (GlobRef.ConstructRef (ind, j + 1)))
        mip.Declarations.mind_consnames
  in
  (* What a type alias unfolds to, which code holding a value of the alias
     may write in its place: a loop frame's field. *)
  let unfolded = ref Cset_env.empty in
  let rec alias_body kn =
    if not (Cset_env.mem kn !unfolded) then begin
      unfolded := Cset_env.add kn !unfolded;
      Option.iter ty (Base.Table.lookup_typedef_unchecked kn)
    end
  and ty : Core.Type.t -> unit = function
    | Core.Type.Global_app {head = r; type_arguments = ts; index_arguments = vs} ->
      name Type r;
      (match r with GlobRef.IndRef ind -> constructors ind | GlobRef.ConstRef kn -> alias_body kn | _ -> ());
      List.iter ty ts;
      List.iter term vs
    | Core.Type.Arrow {parameter = a; result = b} ->
      ty a;
      ty b
    | Core.Type.Variable_app {arguments = ts; _} -> List.iter ty ts
    | Core.Type.Forall {body; _} | Core.Type.Boxed_quantifier {body; _} -> ty body
    | Core.Type.Meta {contents = Some t; _} -> ty t
    | Core.Type.Variable _
    | Core.Type.Bound _ | Core.Type.Skolem _
    | Core.Type.Meta _
    | Core.Type.Hole _
    | Core.Type.Open _
    | Core.Type.Erased _
    | Core.Type.Unknown
    | Core.Type.Axiom
    | Core.Type.String -> ()
  and pattern = function
    | Core.Pattern.Constructor {constructor = r; fields = ps} ->
      name Cons r;
      (* A field the pattern binds has its constructor's argument type, which
         nothing in the term spells but the code holding the field may write:
         a loop frame storing it across an iteration. *)
      Option.iter (List.iter ty) (Base.Table.get_ctor_ip_types_opt r);
      List.iter pattern ps
    | Core.Pattern.Tuple ps -> List.iter pattern ps
    | Core.Pattern.Bound_variable _ | Core.Pattern.Wildcard -> ()
  and term a =
    Base.Core_util.ast_iter term a;
    match a with
    | Core.Expr.Global ({callee; _} as use) ->
      name Term callee;
      Core.Global_use.iter_types ty use;
      (* A call is written against its callee's signature
         ({!Core_to_cpp.Calls.callee_abi}): a cast to a parameter's type, an
         eta-expansion's return type, a lambda argument's parameters.  The
         signature may name what the use's own types do not -- an alias
         its instantiation unfolds, a member of a functor parameter, which
         is declared nowhere in the unit. *)
      Option.iter ty (try Some (Base.Table.find_type callee) with Not_found -> None)
    | Core.Expr.Construct {result_type = t; constructor = r; _} ->
      name Cons r;
      (* An argument is written at the constructor's argument type, which
         may name what neither the argument nor the result type does: an
         empty list at an alias of another library. *)
      Option.iter (List.iter ty) (Base.Table.get_ctor_ip_types_opt r);
      ty t
    | Core.Expr.Match {scrutinee_type = t; branches = brs; _} ->
      ty t;
      (* A match on a record reads its fields by name. *)
      List.iter (Option.iter (name Term)) (Base.Table.record_fields_of_type t);
      Array.iter (fun {Core.Match.Branch.pattern = p; _} -> pattern p) brs
    | Core.Expr.Lambda {parameter_type = t; _} | Core.Expr.Let {binder_type = t; _} -> ty t
    | Core.Expr.Fixpoint rec_group | Core.Expr.Cofixpoint rec_group ->
      let fs = Core.Recursion.Group.functions rec_group in
      Array.iter (fun (_, t) -> ty t) fs
    | Core.Expr.Coerce {source_type = a; target_type = b; _} ->
      ty a;
      ty b
    | Core.Expr.Instantiate {type_argument = t; _} -> ty t
    | Core.Expr.Type_lambda _
    | Core.Expr.Bound_variable _
    | Core.Expr.Apply _
    | Core.Expr.Tuple _
    | Core.Expr.Runtime_error _
    | Core.Expr.Erased_value _
    | Core.Expr.Axiom_value _
    | Core.Expr.Boxed_value _
    | Core.Expr.Lambda_group_barrier _
    | Core.Expr.UInt63 _
    | Core.Expr.Float64 _ | Core.Expr.String _ | Core.Expr.Persistent_array _ | Core.Expr.Numeral _ ->
      ()
  in
  let inductive kn (ind : Core.Inductive.t) =
    ( match ind.kind with
    | Core.Inductive.Kind.Record fields | Core.Inductive.Kind.Type_class fields ->
      List.iter (fun (f : Core.Record.Field.t) -> Option.iter (name Term) f.projection) fields
    | Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive -> () );
    Array.iteri
      (fun i (p : Core.Inductive.Packet.t) ->
        name Type (GlobRef.IndRef (kn, i));
        ( match ind.equivalence with
        | Core.Inductive.Equivalence.Equivalent_to kne -> name Type (GlobRef.IndRef (MutInd.make1 kne, i))
        | Core.Inductive.Equivalence.Distinct | Core.Inductive.Equivalence.Equivalent_in_renamed_module _ -> () );
        Array.iteri
          (fun j args ->
            name Cons (GlobRef.ConstructRef ((kn, i), j + 1));
            List.iter ty args )
          p.constructor_argument_types )
      ind.packets
  in
  let decl = function
    | Core.Decl.Inductive {entity = kn; definition = ind} -> inductive kn ind
    | Core.Decl.Type_alias {entity = r; body = t; _} ->
      name Type r;
      ty t
    | Core.Decl.Value {entity = r; body = a; type_ = t} ->
      name Term r;
      term a;
      ty t
    | Core.Decl.Recursive_group fds ->
      Core.Nonempty.iter (fun (fd : Core.Recursion.Definition.t) -> name Term fd.entity) fds;
      Core.Nonempty.iter (fun (fd : Core.Recursion.Definition.t) -> term fd.body) fds;
      Core.Nonempty.iter (fun (fd : Core.Recursion.Definition.t) -> ty fd.type_) fds
  in
  let spec = function
    | Core.Signature.Declaration.Inductive {entity = kn; definition = ind} -> inductive kn ind
    | Core.Signature.Declaration.Type {entity = r; body = t; _} ->
      name Type r;
      Option.iter ty t
    | Core.Signature.Declaration.Value {entity = r; type_ = t; _} ->
      name Term r;
      ty t
  in
  Core_passes.Modutil.struct_iter decl spec (fun mp -> ignore (Base.Common.emitted_module_name mp)) s;
  (* Under separate extraction a promoted type variable another file declares
     is brought into scope by a [using] naming its field. *)
  if Base.Common.get_force_cross_file_qualification () then
    List.iter
      (fun g ->
        let file = Base.Table.base_mp (Base.Table.modpath_of_r g) in
        if not (List.exists (fun (mp, _) -> ModPath.equal mp file) s) then name Type g )
      (Base.Table.promoted_type_var_fields ());
  List.rev !named

(* The inductive the module [mp], of elements [sel], is promoted to where it
   is rendered outside every struct: its eponymous inductive, neither a record
   nor a class nor an enum, where it declares no other inductive and no
   submodule --
   the last eponymous packet, as {!pp_structure_elem} reads them, with its
   block. *)
let promoted_inductive mp sel =
  let module_name =
    String.lowercase_ascii (Base.Table.escape_reserved_struct_name (Base.Common.emitted_module_name mp))
  in
  let inductives =
    List.filter_map
      (function _, Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
        Some (kn, ind) | _ -> None) sel in
  if List.exists (function _, Core.Module.Structure_item.Module _ -> true | _ -> false) sel then None
  else
    match inductives with
    | [(kn, ({Core.Inductive.kind = Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive; _} as ind))] ->
      List.fold_left
        (fun found i ->
          let r = GlobRef.IndRef (kn, i) in
          if
            String.equal (String.lowercase_ascii (Base.Common.pp_global_name Type r)) module_name
            && not (Base.Table.is_enum_inductive r)
          then Some (r, ind)
          else found )
        None
        (List.init (Array.length ind.packets) Fun.id)
    | _ -> None

(* Whether the module [mp], of elements [sel], promoted where it is rendered
   outside every struct, is a template: its inductive has parameters, and its
   other definitions are written in the template ({!pp_structure_elem}'s
   promotion). *)
let promoted_template mp sel =
  match promoted_inductive mp sel with
  | Some (GlobRef.IndRef (kn, i), ind) ->
    Base.Table.ind_promoted_params kn @ fst (Base.Table.ind_param_vars ind ind.packets.(i)) <> []
  | Some _ | None -> false

(* A module outside every struct is promoted where {!promoted_inductive}
   says.  A promotion outlives the rendering that decided it. *)
let plan_promoted_inductives (u : Unit_plan.Context.t) s =
  let rec elems parent sel =
    List.concat_map
      (fun (l, se) ->
        match se with
        | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {items = sel'; _}; _} ->
          let mp = MPdot (parent, l) in
          let own =
            if outside_every_struct u.scopes mp then Option.cata (fun (r, _) -> [r]) [] (promoted_inductive mp sel')
            else []
          in
          own @ elems mp sel'
        | Core.Module.Structure_item.Declaration _
        | Core.Module.Structure_item.Module _
        | Core.Module.Structure_item.Module_type _ -> [] )
      sel
  in
  List.concat_map (fun (mp, sel) -> elems mp sel) s

(** The files of the unit written as a wrapper struct: a library's. *)
let wrapped_files cx =
  List.filter_map
    (fun (mi : Core_plan.Structure.module_info) -> if mi.wrapper_name <> None then Some mi.modpath else None)
    (get_structure_analysis cx).sorted_modules

let plan_accessors cx (u : Unit_plan.Context.t) s =
  Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
  let accessor ~in_struct ~in_template r ty =
    if is_any_inline_custom r || Base.Table.is_projection r || is_registered_method r <> None
       || is_typeclass_instance ty
    then false
    else
      match ty with
      | Core.Type.Global_app {head = m; _} when is_monad m -> false
      | _ -> (
        match Core_to_cpp.Types.cpp_ir_of_core_type cx (empty_env ()) [] ty with
        | Function _ -> false
        (* Declared a function of no parameters, which naming it calls. *)
        | _ when Core_to_cpp.Suspension.thunk_reason cx r <> None -> false
        | cty ->
          in_template
          || in_struct
             && (Base.Type_util.get_tvars cty <> [] || Base.Common.get_force_cross_file_qualification ()) )
  in
  let rec elems ~in_struct ~in_template sel =
    List.concat_map
      (fun (_, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; type_ = ty; _})
          when accessor ~in_struct ~in_template r ty -> [r]
        | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {path = mp;
                                                                                            items = sel}; _} ->
          elems ~in_struct:true ~in_template:(Core_plan.Scope_plan.templated u.scopes mp) sel
        | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} -> module_expr core_mod_expr
        | Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _ -> [] )
      sel
  and module_expr = function
    | Core.Module.Expr.Structure {items = sel; _} -> elems ~in_struct:true ~in_template:true sel
    | Core.Module.Expr.Functor {body; _} -> module_expr body
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> []
  in
  (* A library file is written as a wrapper struct; the file being extracted
     is not. *)
  let wrapped = wrapped_files cx in
  List.concat_map
    (fun (mp, sel) ->
      elems ~in_struct:(List.exists (ModPath.equal mp) wrapped) ~in_template:false sel )
    s

(** The visibility each module's body is written in ({!Core_plan.Scope_plan.visibility}),
    keyed by the path the body is written under.  Every file of the unit is
    visible beneath all else; a top-level module's own scope is entered
    declaring nothing, and so is a child a name collision flattens into its
    parent's wrapper, whose elements are written in the wrapper beside its
    parent's.  Every other module's body, and a functor's, declares its
    elements' names, a functor's binding its parameters, outermost first. *)
let plan_visibility cx s =
  let base =
    toplevel_visibility (List.filter_map (fun (mp, _) -> if is_modfile mp then Some mp else None) s)
  in
  let rec elems outer sel acc =
    List.fold_left
      (fun acc (_, se) ->
        match se with
        | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} ->
          module_expr outer [] core_mod_expr acc
        | Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _ -> acc )
      acc sel
  and module_expr outer params me acc =
    match me with
    | Core.Module.Expr.Functor {parameter = mbid; body = me; _} -> module_expr outer (params @ [MPbound mbid]) me acc
    | Core.Module.Expr.Structure {path = mp; items = sel} ->
      body (inside ~members:(member_names_of_sel sel) mp params outer) mp sel acc
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> acc
  and body v mp sel acc = elems v sel ((mp, v) :: acc) in
  let wrapped = wrapped_files cx in
  let top acc (mp, sel) =
    let v = inside mp [] base in
    if List.exists (ModPath.equal mp) wrapped || not (wraps_children cx mp sel) then body v mp sel acc
    else
      List.fold_left
        (fun acc (l, se) ->
          match se with
          | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {path = inner;
                                                                                              items = sel'}; _}
            when Core_plan.Module_plan.wrapper_role (layout cx) (MPdot (mp, l)) = Some Core_plan.Module_plan.Flattened ->
            body (inside inner [] v) inner sel' acc
          | se -> elems v [(l, se)] acc )
        ((mp, v) :: acc) sel
  in
  List.rev (List.fold_left top [] s)

(** What the module body written under [mp] declares and binds, found by
    following [mp] through [s] label by label, not by the walk over the
    structure that plans visibilities: a file module, and a child a name
    collision flattens into its parent's wrapper, declare nothing; any other
    body declares the members of its struct ({!Base.Common.member_names_of_sel}) and
    binds the parameters of the functor it is the body of, outermost first.
    [None] where no body is written under [mp]. *)
let declared_at cx s mp =
  let rec body params = function
    | Core.Module.Expr.Functor {parameter = mbid; body = me; _} -> body (params @ [MPbound mbid]) me
    | Core.Module.Expr.Structure {path = body_mp; items = sel} -> Some (params, body_mp, sel)
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> None
  in
  let rec struct_at mp =
    match List.find_opt (fun (mp', _) -> ModPath.equal mp mp') s with
    | Some (_, sel) -> Some ([], mp, sel)
    | None -> (
      match mp with
      | MPdot (parent, l) -> (
        match struct_at parent with
        | Some (_, _, sel) -> (
          match List.assoc_opt l sel with Some
            (Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _}) ->
              body [] core_mod_expr | _ -> None )
        | None -> None )
      | MPfile _ | MPbound _ -> None )
  in
  match struct_at mp with
  | Some (params, body_mp, sel) when ModPath.equal body_mp mp ->
    if is_modfile mp || Core_plan.Module_plan.wrapper_role (layout cx) mp = Some Core_plan.Module_plan.Flattened then
      Some ([], Id.Set.empty)
    else Some (params, member_names_of_sel sel)
  | Some _ | None -> None

(** Under [CRANE_CHECK_IR], the visibility planned for each module body of
    [s] ({!plan_visibility}) must see, innermost first, the modules its path
    is nested in, each declaring and binding what its body does
    ({!declared_at}), and then the unit's files, declaring nothing.  The
    answer is read off the paths alone, not off the walk over the structure
    that planned it, and every name printed is resolved at a planned
    visibility: the resolver and the check of a printed name read the same
    one, so neither can tell it was planned wrong. *)
let check_planned_visibility cx s planned =
  if Base.Probe.checking () then
    let files = List.filter_map (fun (mp, _) -> if is_modfile mp then Some mp else None) s in
    let rec enclosing = function
      | ModPath.MPdot (outer, _) as mp -> mp :: enclosing outer
      | (MPfile _ | MPbound _) as mp -> [mp]
    in
    List.iter
      (fun (mp, vis) ->
        let nested = List.filter_map (fun m -> Option.map (fun d -> (m, d)) (declared_at cx s m)) (enclosing mp) in
        let expected =
          List.fold_right
            (fun (m, (params, members)) v -> inside ~members m params v)
            nested (toplevel_visibility files)
        in
        if List.length nested <> List.length (enclosing mp) || not (equal_visibility vis expected) then
          Base.Probe.violation "planned visibilities"
            Pp.(
              str "the body of the module " ++ str (ModPath.to_string mp) ++ str " is planned in "
              ++ pp_visibility vis ++ str ", where its path is nested in "
              ++ prlist_with_sep (fun () -> str " < ") (fun mp -> str (ModPath.to_string mp)) (enclosing mp)
              ++ str ", each declaring and binding what its body does" ) )
      planned

(** [plan_bodies ~start ~enter s] is what the render carries into each
    module body of [s] it enters, keyed by the path the body is written
    under: [start ~wrapper] into a file module's -- a library's, if
    [wrapper] -- and into a child a name collision flattens into its
    parent's wrapper, whose elements are written beside its parent's;
    [enter state ~frame mp sel], from the [state] of the body declaring it,
    into the body [mp] of elements [sel] of a module declared with a struct
    for its body, which the render enters as a frame ({!pp_structure_elem}),
    [frame] being that module, at the path its label gives it, or of a
    functor, which it does not. *)
let plan_bodies cx ~start ~enter s =
  let rec elems state body_mp sel acc =
    List.fold_left
      (fun acc (l, se) ->
        match se with
        | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {path = mp;
                                                                                            items = sel'}; _} ->
          body (enter state ~frame:(Some (MPdot (body_mp, l))) mp sel') mp sel' acc
        | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} -> module_expr state core_mod_expr acc
        | Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _ -> acc )
      acc sel
  and module_expr state me acc =
    match me with
    | Core.Module.Expr.Functor {body = me; _} -> module_expr state me acc
    | Core.Module.Expr.Structure {path = mp; items = sel} -> body (enter state ~frame:None mp sel) mp sel acc
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> acc
  and body state mp sel acc = elems state mp sel ((mp, state) :: acc) in
  let wrapped = wrapped_files cx in
  let top acc (mp, sel) =
    let wrapper = List.exists (ModPath.equal mp) wrapped in
    let state = start ~wrapper in
    if wrapper || not (wraps_children cx mp sel) then body state mp sel acc
    else
      List.fold_left
        (fun acc (l, se) ->
          match se with
          | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {path = inner;
                                                                                              items = sel'}; _}
            when Core_plan.Module_plan.wrapper_role (layout cx) (MPdot (mp, l)) = Some Core_plan.Module_plan.Flattened ->
            body state inner sel' acc
          | se -> elems state mp [(l, se)] acc )
        ((mp, state) :: acc) sel
  in
  List.rev (List.fold_left top [] s)

(** The inductives each module's body spells bare
    ({!Core_plan.Scope_plan.local_inductives}), as the render enters them: a file
    module that is not a library's starts from {!file_local_inductives},
    and every module body -- a struct's or a functor's -- adds those it
    declares ({!inductives_declared_in}). *)
let plan_local_inductives cx s =
  let analysis = get_structure_analysis cx in
  plan_bodies cx s
    ~start:(fun ~wrapper -> if wrapper then [] else file_local_inductives analysis)
    ~enter:(fun local ~frame:_ mp sel -> inductives_declared_in mp sel @ local)

(** The module frames around each module's body ({!Core_plan.Scope_plan.frames}),
    innermost first, as the render enters them. *)
let plan_frames cx =
  plan_bodies cx ~start:(fun ~wrapper:_ -> [])
    ~enter:(fun frames ~frame _ _ -> Option.cata (fun m -> m :: frames) frames frame)

(** The scope of each module the unit emits as a struct
    ({!Core_plan.Scope_plan}): how a definition of one of its members, written out of
    line, names it; which modules are written inside a struct's body; and
    the visibility each module's body is written in ({!plan_visibility}).

    A wrapped file module is its wrapper struct.  A child a name collision
    flattens into its parent's wrapper is a member of the wrapper, which is
    its parent module's struct; a bystander keeps its own nesting under the
    wrapper's name; and the parent, unwrapped, is the wrapper.  Any other
    module emitted as a struct is nested in its parent's struct, if the parent
    is one -- the extraction root is not: its members are at namespace scope.
    A module holding a type class of its own name is a concept, not a struct,
    and its members are at namespace scope too. *)
let plan_scopes cx s =
  let own mp = Base.Table.escape_reserved_struct_name (Base.Common.emitted_module_name mp) in
  let child mp l = MPdot (mp, l) in
  let is_wrapped_child mp l =
    match Core_plan.Module_plan.wrapper_role (layout cx) (child mp l) with
    | Some (Core_plan.Module_plan.Flattened | Core_plan.Module_plan.Bystander) -> true
    | Some Core_plan.Module_plan.Own | None -> false
  in
  let modules sel =
    List.filter_map (fun (l, se) -> match se with Core.Module.Structure_item.Module m -> Some (l, m) | _ -> None) sel
  in
  let collision_wrapper mp sel =
    if List.exists (fun (l, _) -> is_wrapped_child mp l) (modules sel) then
      Some
        ( List.find_map
            (fun (l, _) -> if is_wrapped_child mp l then Core_plan.Module_plan.wrapper_struct (layout cx) (child mp l) else None)
            (modules sel)
        |> Option.default
             (Base.Table.escape_reserved_struct_name (String.capitalize_ascii (string_of_modfile mp))) )
    else None
  in
  let scope_of ~parent mp sel =
    let at module_ qualifier = Some {Core_plan.Scope_plan.module_; qualifier} in
    match Core_plan.Module_plan.wrapper (layout cx) mp with
    | Some (w, Core_plan.Module_plan.Own) -> at mp [w]
    | Some (w, Core_plan.Module_plan.Flattened) ->
      at (match mp with MPdot (p, _) -> p | _ -> mp) [w]
    | Some (w, Core_plan.Module_plan.Bystander) -> at mp [w; own mp]
    | None -> (
      match collision_wrapper mp sel with
      | Some w -> at mp [w]
      | None ->
        if Base.Common.is_struct_module mp && not (Unit_plan.Module_frame.concept_collision (layout cx) mp sel) then
          at mp (Option.cata (fun (p : Core_plan.Scope_plan.scope) -> p.qualifier) [] parent @ [own mp])
        else None )
  in
  (* Inside a functor's body no module gives a scope: the header writes the
     body as a class template, members defined inline, and the
     implementation writes none of it.  Every module there is nested and
     templated.  Outside it, a module is templated in a templated module, and
     where it is promoted to a template ({!promoted_template}), which it is
     only outside every struct.  Templated modules are keyed by the path
     their body is written under. *)
  let rec walk ~in_functor ~in_template ~parent mp sel (scopes, nested, templated) =
    let scope = if in_functor then None else scope_of ~parent mp sel in
    let scopes = match scope with Some sc -> (mp, sc) :: scopes | None -> scopes in
    List.fold_left
      (fun (scopes, nested, templated) (l, (m : Core.Module.t)) ->
        let mp' = child mp l in
        let is_nested = in_functor || Option.has_some scope in
        let nested = if is_nested then mp' :: nested else nested in
        let rec body = function
          | Core.Module.Expr.Functor {body = me; _} -> body me
          | Core.Module.Expr.Structure {path = body_mp; items = sel} -> Some (body_mp, sel)
          | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> None
        in
        match (m.expr, body m.expr) with
        | Core.Module.Expr.Structure _, Some (body_mp, sel) ->
          let in_template = in_template || ((not is_nested) && promoted_template mp' sel) in
          let templated = if in_template then body_mp :: templated else templated in
          walk ~in_functor ~in_template ~parent:scope mp' sel (scopes, nested, templated)
        | Core.Module.Expr.Functor _, Some (body_mp, sel) ->
          walk ~in_functor:true ~in_template:true ~parent:None mp' sel
            (scopes, nested, body_mp :: templated)
        | _ -> (scopes, nested, templated) )
      (scopes, nested, templated) (modules sel)
  in
  let scopes, nested, templated =
    List.fold_left
      (fun acc (mp, sel) -> walk ~in_functor:false ~in_template:false ~parent:None mp sel acc)
      ([], [], []) s
  in
  { Core_plan.Scope_plan.scopes = List.rev scopes;
    nested = List.rev nested;
    templated = List.rev templated;
    visibility =
      (let planned = plan_visibility cx s in
       check_planned_visibility cx s planned;
       planned);
    local_inductives = plan_local_inductives cx s;
    frames = plan_frames cx s }

let plan_nested_structs cx s =
  (* An instance is a struct where, past its parameters, its body builds the
     class's record -- as a singleton class's always does, its one method
     being the record -- rather than naming another instance, which is a
     [using] ({!Core_to_cpp.Lower_decl.gen_instance_struct}). *)
  let instance_has_struct body ty =
    let rec past_parameters = function
      | Core.Expr.Lambda {body = b; _}
      | Core.Expr.Coerce {value = b; _}
      | Core.Expr.Boxed_value {value = b; _}
      | Core.Expr.Lambda_group_barrier {value = b; _} ->
        past_parameters b
      | b -> b
    in
    match Base.Type_util.core_return_type ty with
    | Core.Type.Global_app {head = cls; _} when Base.Table.is_typeclass cls -> (
      match (Base.Table.singleton_class_method cls, past_parameters body) with
      | Some _, _ | None, Core.Expr.Construct _ -> true
      | None, _ -> false )
    | _ -> false
  in
  (* An inductive declared outside every struct is still written inside one
     where its namespace wrapper holds declarations and so is not merged
     with it. *)
  (* A struct written inside another is its module's rendering, which demotes
     the module's inductive while it lasts: none is promoted there.  Whether
     its wrapper is merged is as a reference sees it at the declaration
     ({!Unit_plan.Cpp_names.merged_at}), which spells the inductive the way
     the declaration does. *)
  let promoted _ = false in
  let merged r = not (in_unmerged_wrapper (unit_context cx) r) in
  let inductives ~in_struct ~local kn (ind : Core.Inductive.t) =
    List.concat
      (List.mapi
         (fun i _ ->
           let r = GlobRef.IndRef (kn, i) in
           if is_custom r || is_monad r || not (in_struct || in_unmerged_wrapper (unit_context cx) r) then []
           else
             match ind.kind with
             | Core.Inductive.Kind.Type_class _ -> []
             | Core.Inductive.Kind.Record _ when Core_plan.Module_plan.is_eponymous_record (layout cx) r -> []
             | _ when Base.Table.is_enum_inductive r ->
               [(enum_declaration_name r, Global r)]
             (* Moved out of the collision struct holding it to namespace
                scope, where it is generated ({!plan_concept_prerequisites}). *)
             | _ when Core_plan.Module_plan.is_namespace_scope_ref (layout cx) r -> []
             | _ -> [(struct_declaration_name (unit_context cx) ~merged ~promoted ~local r, Global r)] )
         (Array.to_list ind.packets) )
  in
  let rec elems ~in_struct ~local ?(role = fun _ -> None) parent sel =
    List.concat_map
      (fun (l, se) ->
        match se with
        | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
          inductives ~in_struct ~local kn ind
        (* An instance is a struct where its module is one, unless it was
           lifted out to namespace scope. *)
        | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; body = a; type_ = t})
          when in_struct && is_typeclass_instance t && instance_has_struct a t
               && not (Core_plan.Module_plan.is_namespace_scope_ref (layout cx) r) ->
          [(Base.Common.pp_global_name Type r, Global r)]
        | Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _ -> []
        | Core.Module.Structure_item.Module m -> (
          let mp = MPdot (parent, l) in
          match role l with
          (* Only its functions are written, straight into the wrapper. *)
          | Some Core_plan.Module_plan.Flattened -> []
          | Some (Core_plan.Module_plan.Own | Core_plan.Module_plan.Bystander) | None ->
            ( if in_struct then
                [(Base.Table.escape_reserved_struct_name (Base.Common.emitted_module_name mp), Module mp)]
              else [] )
            @ module_expr mp m.expr ) )
      sel
  and module_expr mp = function
    | Core.Module.Expr.Structure {items = sel; _} -> elems ~in_struct:true ~local:true mp sel
    | Core.Module.Expr.Functor {body; _} -> module_expr mp body
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> []
  in
  (* A file with no wrapper of its own whose child collides with a global
     type is written inside a collision wrapper struct, its own declarations
     among them, and they are not local there. *)
  let wrapper_files = wrapped_files cx in
  List.concat_map
    (fun (mp, sel) ->
      let role l =
        if List.exists (ModPath.equal mp) wrapper_files then None
        else Core_plan.Module_plan.wrapper_role (layout cx) (MPdot (mp, l))
      in
      let collision =
        List.exists
          (fun (l, se) ->
            match (se, role l) with
            | Core.Module.Structure_item.Module _, Some (Core_plan.Module_plan.Flattened | Core_plan.Module_plan.Bystander) -> true
            | _ -> false )
          sel
      in
      elems ~in_struct:collision ~local:(not collision) ~role mp sel )
    s

let plan_instance_promoted_types cx s =
  Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
  List.concat_map
    (function
      | Core.Decl.Value {entity = r; body = a; type_ = t} when is_typeclass_instance t -> (
        match Core_to_cpp.Lower_decl.instance_promoted_types cx r a t with
        | [] -> []
        | bindings -> [(r, bindings)] )
      | Core.Decl.Inductive _ | Core.Decl.Type_alias _ | Core.Decl.Value _ | Core.Decl.Recursive_group _ -> [] )
    (declarations s)

let plan_unmerged_wrappers cx () : (string * ModPath.t) list =
  let is_member (_, se) =
    match se with
    | Core.Module.Structure_item.Declaration (Core.Decl.Value {entity = r; _})
      when is_any_inline_custom r
           || is_eponymous_record_projection r
           || is_suppressed_projection ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) r
           || is_registered_method r <> None ->
      false
    | Core.Module.Structure_item.Declaration (Core.Decl.Value {type_ = Core.Type.Global_app {head = ty; _}; _})
      when is_monad ty -> false
    | Core.Module.Structure_item.Declaration (Core.Decl.Value {type_ = t; _}) when is_typeclass_instance t -> false
    | Core.Module.Structure_item.Declaration (Core.Decl.Value _) -> true
    | Core.Module.Structure_item.Declaration (Core.Decl.Recursive_group fds) ->
      filter_dfix ~higher_order:(Core_to_cpp.Lowering_state.is_higher_order_projection cx) fds <> []
    | _ -> false
  in
  List.filter_map
    (fun (mi : Core_plan.Structure.module_info) ->
      match mi.wrapper_name with
      | Some name when List.exists is_member mi.sels -> Some (name, mi.modpath)
      | Some _ | None -> None )
    (get_structure_analysis cx).sorted_modules

let plan_pointer_fields cx s =
  Core_to_cpp.Lowering_state.generating_outside_modules cx @@ fun () ->
  List.concat_map
    (function
      | Core.Decl.Inductive {entity = kn;
                             definition =
                               ({Core.Inductive.kind = (Core.Inductive.Kind.Inductive | Core.Inductive.Kind.Coinductive)
                                   as kind; _} as ind)} ->
        List.concat
          (List.mapi
             (fun i (p : Core.Inductive.Packet.t) ->
               let name = GlobRef.IndRef (kn, i) in
               if is_custom name || is_monad name || Base.Table.is_flat_inductive name then []
               else
                 let vars = Base.Common.ind_struct_tparams kn ind p in
                 List.concat
                   (List.init (Array.length p.constructor_argument_types) (fun j ->
                        let c = GlobRef.ConstructRef ((kn, i), j + 1) in
                        match
                          Core_to_cpp.Lower_decl.constructor_pointer_fields cx ~name
                            ~is_coinductive:(kind = Core.Inductive.Kind.Coinductive) vars
                              p.constructor_argument_types.(j)
                        with
                        | [] -> []
                        | fields -> [(name, Base.Type_util.ctor_struct_name_of_ref ~fallback_idx:j c, fields)] )) )
             (Array.to_list ind.packets) )
      | Core.Decl.Inductive _ | Core.Decl.Type_alias _ | Core.Decl.Value _ | Core.Decl.Recursive_group _ -> [] )
    (declarations s)

let plan_module_names s =
  let rec elems parent sel =
    List.concat_map
      (fun (l, se) ->
        match se with
        | Core.Module.Structure_item.Module {Core.Module.expr = core_mod_expr; _} ->
          let mp = MPdot (parent, l) in
          (mp, Base.Common.emitted_module_name mp) :: module_expr mp core_mod_expr
        | Core.Module.Structure_item.Declaration _ | Core.Module.Structure_item.Module_type _ -> [] )
      sel
  and module_expr mp = function
    | Core.Module.Expr.Structure {items = sel; _} -> elems mp sel
    | Core.Module.Expr.Functor {body; _} -> module_expr mp body
    | Core.Module.Expr.Path _ | Core.Module.Expr.Apply _ -> []
  in
  List.concat_map (fun (mp, sel) -> elems mp sel) s

let plan_field_names s =
  List.concat_map
    (function
      | Core.Decl.Inductive {entity = kn;
                             definition =
                               ({Core.Inductive.kind = Core.Inductive.Kind.Inductive
                                   | Core.Inductive.Kind.Coinductive; _} as ind)} ->
        List.concat
          (List.mapi
             (fun i (p : Core.Inductive.Packet.t) ->
               let ind_ref = GlobRef.IndRef (kn, i) in
               if is_custom ind_ref || is_monad ind_ref then []
               else
                 List.init (Array.length p.constructor_argument_types) (fun j ->
                     let c = GlobRef.ConstructRef ((kn, i), j + 1) in
                     let consarg_names =
                       if j < Array.length p.constructor_argument_names then p.constructor_argument_names.(j) else []
                     in
                     ( c,
                       Core_to_cpp.Naming.compute_and_register_field_names ~owner:c
                         (Base.Type_util.ctor_struct_name_of_ref ~fallback_idx:j c)
                         (Core_to_cpp.Naming.augment_with_args_renaming c consarg_names)
                         consarg_names
                         (List.length p.constructor_argument_types.(j)) ) ) )
             (Array.to_list ind.packets) )
      | Core.Decl.Inductive _ | Core.Decl.Type_alias _ | Core.Decl.Value _ | Core.Decl.Recursive_group _ -> [] )
    (declarations s)

(** [pp_wrapper_struct name specs] is the struct a library module is rendered
    as: its body, [specs], inside a struct of that name. *)
let pp_wrapper_struct name specs =
  Cpp_ast.module_ (Struct {head = plain_struct (Named name); layout = Block}) specs

(** What rendering one wrapper module produced, beyond the declarations that
    merge into its struct.

    [specs] is the body of declarations of its functions, which go in its struct:
    one of its own at the module's turn, or one of the same name around an
    inductive, as planned ({!file_layout}).
    [defs] are the out-of-line definitions, which follow the whole file.
    [ahead] are the instance structs lifted out of the module that are
    written in front of its struct, which its functions may name
    ({!Entities.precedes_wrapper}).
    [lifted] is a declaration lifted out of the module -- an instance struct,
    whose concept argument is a type no module owns -- and is due at the
    module's own place in the topological order, because a later module's
    constant may be initialised from it.

    [lifted_specs] are the forward declarations of the functions among them,
    and go at the top of the file instead, because the callers of a lifted
    helper are inside the struct it was lifted out of and so precede it
    wherever its definition lands. *)
module Wrapper_render = struct
  type t = {
    module_ : ModPath.t;
    name : string;
    specs : Cpp_ast.body;
    defs : Cpp_ast.t;
    ahead : Cpp_ast.t;
    lifted : Cpp_ast.t;
    lifted_specs : Cpp_ast.t;
  }
end

(** The top-level elements a hoisted concept cannot be read without.

    Hoisting a file-scope concept to the top of the file is answered, for
    almost everything it spells, by the forward declarations already in front
    of it: a [requires] body is unevaluated, so a plain mention wants the name
    declared and not defined.  Two kinds want more.  C++ admits no forward
    declaration for a [using], and a name spelled {e qualified} is a member
    lookup in a type that has to be complete.  Both are answered by moving the
    element itself, and the question this asks is which elements those are.

    It is asked of the whole file rather than at each element, because the
    element that has to move is almost always written {e after} the class that
    names it -- Rocq's own order guarantees only that it precedes the class,
    and the concept has left that position.  The answer is by label, which is
    what an element can check about itself while it renders.

    An inductive is spelled qualified when it is written inside a wrapper
    struct rather than merged with it -- [List::list], beside the functions of
    the file module [List] -- which is planned ({!Unit_plan.Cpp_state.in_unmerged_wrapper}),
    so this is asked once the wrappers holding declarations are
    ({!plan_concept_prerequisites}).

    An inductive a collision struct holds -- a top-level element of a file
    written inside one -- has no declaration outside the struct for the
    concepts to read, and so moves too, leaving a member alias behind
    ({!Leaf_plan.stand_ins}), as an alias does.  An enum is spelled bare
    already; any other is planned at namespace scope with the move
    ({!plan_concept_prerequisites}), so that every reference spells it
    bare too, its own body's, the concept's and its members' out of line.

    Transitive, and only through the elements themselves: an alias in the set
    spells types that then have to precede {e it}, and one of those may be
    another alias.  A struct in the set wants more than names: its payloads
    and the functions [wrapper_sels] merges into it are written out, so every
    inductive they mention has to be complete there, forward-declared or not.
    It does not descend into a module that is already in the set, because
    moving a struct moves everything in it. *)
let concept_prereqs cx ~wrapper_sels (s : Core.Program.t) : Names.Id.Set.t =
  let add_type_refs acc ty =
    let rec go acc = function
      | Core.Type.Global_app {head = r; type_arguments = args; _} ->
        List.fold_left go (Core.Ref.User.Set.add r acc) args
      | Core.Type.Arrow {parameter = a; result = b} -> go (go acc a) b
      | Core.Type.Meta {contents = Some t} -> go acc t
      | _ -> acc
    in
    go acc ty
  in
  let elements =
    List.concat_map
      (fun (mp, ms) -> List.map (fun (l, se) -> (mp, l, se)) ms)
      s
  in
  (* What the file-scope concepts spell: the field types of every type class
     declared here, in a nested module's body as well as at the top of a file.
     A nested module's classes are concepts at the top of the file too, so a
     [using] one of them names -- [EqDec], a file's top-level alias -- has to
     move ahead of them just as for a class at the top.  Only what lies
     outside the nested module: the module itself is written where it is,
     and moving it would take the instances asserted against its concepts
     ahead of them. *)
  let seed =
    let rec under inner m = ModPath.equal m inner || match m with MPdot (m', _) -> under inner m' | _ -> false in
    let rec items mp nested acc sel =
      List.fold_left
        (fun acc (l, se) ->
          match se with
          | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {definition = ind; _}) -> (
            match ind.Core.Inductive.kind with
            | Core.Inductive.Kind.Type_class _ ->
              let spelled =
                Array.fold_left
                  (fun acc (p : Core.Inductive.Packet.t) ->
                    Array.fold_left
                      (fun acc tys -> List.fold_left add_type_refs acc tys)
                      acc p.Core.Inductive.Packet.constructor_argument_types )
                  Core.Ref.User.Set.empty ind.Core.Inductive.packets
              in
              let spelled =
                match nested with
                | None -> spelled
                | Some inner -> Core.Ref.User.Set.filter (fun r -> not (under inner (modpath_of_r r))) spelled
              in
              Core.Ref.User.Set.union spelled acc
            | _ -> acc )
          | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {items = sel; _}; _} ->
            let inner = MPdot (mp, l) in
            items inner (Some (Option.default inner nested)) acc sel
          | _ -> acc )
        acc sel
    in
    List.fold_left (fun acc (mp, ms) -> items mp None acc ms) Core.Ref.User.Set.empty s
  in
  let packet_refs kn (ind : Core.Inductive.t) =
    List.init (Array.length ind.Core.Inductive.packets) (fun i ->
        GlobRef.IndRef (kn, i) )
  in
  (* What a struct's body writes out: its payloads, and the signatures of the
     functions merged into it. *)
  let body_refs kn (ind : Core.Inductive.t) =
    let payloads =
      Array.fold_left
        (fun acc (p : Core.Inductive.Packet.t) ->
          Array.fold_left
            (fun acc tys -> List.fold_left add_type_refs acc tys)
            acc p.Core.Inductive.Packet.constructor_argument_types )
        Core.Ref.User.Set.empty ind.Core.Inductive.packets
    in
    List.fold_left
      (fun acc r ->
        List.fold_left
          (fun acc (_, se) ->
            match se with
            | Core.Module.Structure_item.Declaration d ->
              List.fold_left
                (fun acc (fd : Core.Recursion.Definition.t) -> add_type_refs acc fd.Core.Recursion.Definition.type_)
                acc (Base.Core_util.term_defs d)
            | _ -> acc )
          acc
          (wrapper_sels (Unit_plan.Cpp_names.wrapper_spelling r)) )
      payloads (packet_refs kn ind)
  in
  let held_in_collision_struct =
    let held = List.filter_map (fun (mp, ms) -> if is_modfile mp && wraps_children cx mp ms then Some mp else None) s in
    fun mp -> List.exists (ModPath.equal mp) held
  in
  let label_of (mp, l, se) (needed, complete) =
    match se with
    | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {entity = r; _}) ->
      if Core.Ref.User.Set.mem r needed then Some l else None
    | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) -> (
      match ind.Core.Inductive.kind with
      | Core.Inductive.Kind.Type_class _ -> None
      | _ ->
        if
          List.exists
            (fun r ->
              Core.Ref.User.Set.mem r complete
              || Core.Ref.User.Set.mem r needed
                 && (Unit_plan.Cpp_state.in_unmerged_wrapper (unit_context cx) r || held_in_collision_struct mp) )
            (packet_refs kn ind)
        then Some l
        else None )
    | Core.Module.Structure_item.Module _ ->
      let inner = MPdot (mp, l) in
      let rec under m =
        ModPath.equal m inner
        || match m with MPdot (m', _) -> under m' | _ -> false
      in
      if
        Core.Ref.User.Set.exists
          (fun r -> under (modpath_of_r r))
          needed
      then Some l
      else None
    | _ -> None
  in
  let rec fixpoint ((needed, complete) as refs) labels =
    let labels', (needed', complete') =
      List.fold_left
        (fun (labels, ((needed, complete) as refs)) ((_, l, se) as e) ->
          match label_of e refs with
          | None -> (labels, refs)
          | Some l' ->
            let labels = Names.Id.Set.add l' labels in
            let refs =
              match se with
              | Core.Module.Structure_item.Declaration (Core.Decl.Type_alias {body = ty; _}) ->
                (add_type_refs needed ty, complete)
              | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind}) ->
                let body = body_refs kn ind in
                (Core.Ref.User.Set.union body needed, Core.Ref.User.Set.union body complete)
              | _ -> refs
            in
            (labels, refs) )
        (labels, refs) elements
    in
    if
      Core.Ref.User.Set.equal needed needed'
      && Core.Ref.User.Set.equal complete complete'
      && Names.Id.Set.equal labels labels'
    then labels'
    else fixpoint (needed', complete') labels'
  in
  fixpoint (seed, Core.Ref.User.Set.empty) Names.Id.Set.empty

(** Whether an element is a function, which a wrapper module writes into its
    struct. *)
let is_func_decl (_, se) =
  match se with Core.Module.Structure_item.Declaration
    (Core.Decl.Value _ | Core.Decl.Recursive_group _) -> true | _ -> false

(** [plan] with the concept prerequisites of [s] ({!concept_prereqs}), asked
    in the visibility the files are written in, once the wrappers holding
    declarations are planned ({!plan_unmerged_wrappers}); and, at namespace
    scope, the inductives among them a collision struct holds, which move
    out of it. *)
let plan_concept_prerequisites cx (plan : Core_plan.Module_plan.t) s =
  let modules = (get_structure_analysis cx).sorted_modules in
  let wrapper_sels name =
    List.concat_map
      (fun (mi : Core_plan.Structure.module_info) ->
        if mi.wrapper_name = Some name then List.filter is_func_decl mi.sels else [] )
      modules
  in
  let labels = concept_prereqs cx ~wrapper_sels s in
  let moved_out =
    List.concat_map
      (fun (mp, sel) ->
        if is_modfile mp && wraps_children cx mp sel then
          List.concat_map
            (fun (l, se) ->
              match se with
              | Core.Module.Structure_item.Declaration (Core.Decl.Inductive {entity = kn; definition = ind})
                when Names.Id.Set.mem l labels ->
                List.init (Array.length ind.packets) (fun i -> GlobRef.IndRef (kn, i))
              | _ -> [] )
            sel
        else [] )
      s
  in
  { plan with
    concept_prerequisites = Names.Id.Set.elements labels;
    namespace_scope_refs = plan.namespace_scope_refs @ moved_out }

(** What placing top-level elements moves out of their places, each to a
    section of its own ahead of the body, in the order written: the structs
    of modules planned to be declared ahead of the file
    ({!hoisted_structs}), the elements the concepts cannot be read without
    ({!concept_prereqs}), and the concepts only namespace scope can hold. *)
type moved = {hoisted : Cpp_ast.t list; prereqs : Cpp_ast.t list; concepts : Cpp_ast.t list}

let nothing_moved = {hoisted = []; prereqs = []; concepts = []}

(** Everything [l] moves, in the order of [l]. *)
let moved_together l =
  { hoisted = List.concat_map (fun m -> m.hoisted) l;
    prereqs = List.concat_map (fun m -> m.prereqs) l;
    concepts = List.concat_map (fun m -> m.concepts) l }

(** What stays of each of [l], in order, and what they move. *)
let gathered l = (List.map fst l, moved_together (List.map snd l))

(* Within one file, values are written in the order Rocq declares them, so a
   value's initialiser runs after the initialisers of every value of the file
   it reads -- itself, or through the functions it calls, whatever file
   defines them: C++ initialises the variables of a translation unit in the
   order they are defined.  Checked on the scheduled file, under
   [CRANE_CHECK_IR]. *)
let check_value_order cx program scheduled =
  if Base.Probe.checking () then begin
    let values =
      List.filter_map
        (function
          | Cpp_ast.Declaration {decl; _} | Absorbed {decl; _} -> (
            match decl with Variable {ref_; _} -> Some (ref_, decl) | _ -> None )
          | _ -> None)
        (Cpp_ast.declarations_in_order scheduled)
    in
    let position = Core.Ref.Can.Map.of_list (List.mapi (fun i (r, _) -> (r, i)) values) in
    let names d =
      let found = ref [] in
      Cpp_ir.Globrefs.iter (fun r -> found := r :: !found) d;
      !found
    in
    (* What each function's definition names, whichever file writes it.  A
       method is a function of its own, by its global: naming a struct, as
       a type, runs none of its methods. *)
    let functions =
      let add r d m = Core.Ref.Can.Map.update r (fun l -> Some (names d @ Option.default [] l)) m in
      let rec index m (d : Cpp_ir.Resolved.Decl.t) =
        match d with
        | Variable _ -> m
        | Template (_, _, inner) -> index m inner
        | Struct st ->
          let rec members m (fields : _ Cpp_ir.Field.member list) =
            List.fold_left
              (fun m ((f, v, sec) : _ Cpp_ir.Field.member) ->
                match f with
                | Method {globref = Some g; _} -> add g (Struct {st with fields = [(f, v, sec)]}) m
                | Nested_struct (_, _, ms) -> members m ms
                | _ -> m )
              m fields
          in
          members m st.fields
        | Member_definition {member = Method {globref = Some g; _}; _} -> add g d m
        | Member_definition _ -> m
        | d -> ( match Cpp_ir.Globrefs.declared d with Some r -> add r d m | None -> m )
      in
      List.fold_left index Core.Ref.Can.Map.empty (Cpp_passes.Unit_program.finished program)
    in
    (* The values of the file [r]'s initialiser reads, directly or through a
       function: what a value reads is its own to check. *)
    let reads r d =
      let seen = ref Core.Ref.Can.Set.empty and read = ref [] in
      let rec visit g =
        if not (Core.Ref.Can.Set.mem g !seen) then begin
          seen := Core.Ref.Can.Set.add g !seen;
          if Core.Ref.Can.Map.mem g position then (if not (Base.Common.globref_equal g r) then read := g :: !read)
          else Option.iter (List.iter visit) (Core.Ref.Can.Map.find_opt g functions)
        end
      in
      List.iter visit (names d);
      !read
    in
    List.iteri
      (fun i (r, d) ->
        List.iter
          (fun g ->
            if Core.Ref.Can.Map.find g position > i then
              Base.Probe.violation "value order"
                Pp.(
                  str "the value " ++ GlobRef.print r ++ str " reads " ++ GlobRef.print g
                  ++ str ", written after it in the same file: its initialiser would read it uninitialised" ))
          (reads r d))
      values
  end

type prepared_file = {
  file : Base.Common.file;
  scheduled : Cpp_ast.scheduled;
  forwarded_structs : GlobRef.t list;
  unit_context : Unit_plan.Context.t;
  spelling_plans : Unit_plan.Cpp_state.plans;
  uses : Cpp_passes.Unit_program.uses;
  file_scope_written : Core.Ref.Can.Set.t;
      (** The file-scope types scheduling already wrote: a wrapper struct
          absorbing a wrapper module is built while the file is scheduled
          ({!Leaf_plan.write_absorbing}), not while it is printed. *)
}

(** Assemble, schedule, and resolve a translation unit for one file. *)
let schedule_file cx u program ~is_header f s =
  Core_to_cpp.Lowering_state.with_finished_program cx program @@ fun () ->
  (* The file is written from its start, threaded through everything the
     driver writes. *)
  let file = if is_header then Base.Common.Intf else Base.Common.Impl in
  let top = file_start u (Core_to_cpp.Lowering_state.plans cx) file in
  (* A synthesised alias is emitted in front of the top-level element that
     writes it, rather than collected into the file's prologue.

     The prologue is only sound for a body naming top-level class templates:
     those can be forward-declared, so the prologue's forward declarations make
     the names readable there.  A body may name something that cannot be
     forward-declared at all -- a member template of another struct, or another
     alias template -- and then no prologue entry could have helped and the
     alias has to follow the {e definition}.

     The element to go in front of is the one that {e uses} the alias, which is
     not the one whose declaration produced the use: a use written into a
     deferred member definition belongs to some earlier element but is placed
     at the end of the file, and following its declaration puts the alias
     hundreds of lines ahead of everything the body names.  A use, by contrast, sits in
     code that manipulates values of the types the body names, and so comes
     after their definitions -- as a tendency and not as a guarantee: the use
     spells the alias, not the types inside it, so nothing here forces the
     margin to be positive.  On Vellvm it is about eleven thousand lines, and
     on the test suite the two placements coincide exactly, nothing in it
     being deferred.

     So the alias is emitted in front of the first chunk, in the order the
     file is written, that carries a declaration writing it -- which needs no
     knowledge of what the body names, only of which declaration writes it.
     Each top-level element is such a chunk, and so is each section of the
     assembled file; see {!Cpp_ast.schedule}.

     Only a top-level chunk.  A nested element is rendered inside a struct,
     where an alias template would acquire that struct's scope while its use
     sites spell it unqualified.

     A top-level element is placed here, in one of three places: the
     struct of a module planned to be declared ahead of the file goes to the
     top ({!hoisted_structs}); an element the concepts cannot be read without
     travels with them -- decided by label, because that is what the element
     knows about itself, against the plan ({!plan_concept_prerequisites}); and
     everything else stays where it is.  Placing an element gives what
     stays and what it moved ({!moved}), the concepts it declares, which go
     to the top of the file, among them. *)
  let forwarded_structs =
    if is_header then List.map (fun (f : Leaf_plan.forward_declaration) -> f.ref) !file_layout.forward_decls else []
  in
  Base.State.bind Leaf_plan.forwarded_structs forwarded_structs @@ fun () ->
  (* The body of each wrapper module the header writes into a struct a
     declaration writes around an inductive, by the struct's name. *)
  let wrapper_bodies parts =
    if not is_header then []
    else
      List.filter_map
        (fun h ->
          Option.map (fun w -> (h.wrapper, w.Wrapper_render.specs))
            (List.find_opt (fun (w : Wrapper_render.t) -> ModPath.equal w.module_ h.wrapped) parts) )
        !file_layout.wrapper_homes
  in
  let place ~wrapper_bodies ctx ~source ((l, se) as x) =
    let defined = if is_header then declarations [(source, [x])] else [] in
    let homed =
      List.filter_map (fun h -> if List.memq h.home defined then Some h.wrapper else None) !file_layout.wrapper_homes in
    let element = element_position source ctx in
    let {text = p; concepts = c; asserts = _} = element_of source (f element ~module_:source x) in
    if is_header && Base.Probe.checking () then begin
      let absorbed = Cpp_ast.wrapper_structs p in
      if absorbed <> homed then
        Base.Probe.violation "wrapper homes"
          Pp.(
            str "an element wrote the declarations of the wrappers "
            ++ prlist_with_sep pr_comma str absorbed
            ++ str " into its structs, and was planned to write those of "
            ++ prlist_with_sep pr_comma str homed )
    end;
    let hoists =
      is_header
      && (not ctx.in_struct)
      && (not (Cpp_ast.is_empty p))
      && match se with
         | Core.Module.Structure_item.Module {Core.Module.expr = Core.Module.Expr.Structure {path = body_mp; _}; _} ->
           struct_hoists cx body_mp (Cpp_ast.fill_wrappers wrapper_bodies p)
         | _ -> false
    in
    (* A struct's member is not a chunk at namespace scope: the struct is. *)
    let p = if ctx.in_struct then p else Cpp_ast.top_level p in
    if hoists then (Cpp_ast.empty, {nothing_moved with hoisted = [p]; concepts = c})
    else if
      is_header && Core_plan.Module_plan.is_concept_prerequisite u.modules l && is_modfile source && not (Cpp_ast.is_empty p)
    then (
      (* The prerequisites are asked for by label, of the files' top-level
         elements: a flattened child's element sharing the label is not one.
         A top-level element of a file a collision struct holds is a member
         of the struct, which cannot come first, its members naming the
         concepts: it moves out ahead of them all the same, the only order in
         which the concepts can be read, and leaves behind a member alias of
         each type it declares, through which the struct, and every
         reference qualified by it, still names it. *)
      let moved = {nothing_moved with prereqs = [p]; concepts = c} in
      if not ctx.in_struct then (Cpp_ast.empty, moved)
      else
        let stand_ins = Leaf_plan.stand_ins u.modules p in
        if Base.Probe.checking () && stand_ins = [] then
          Base.Probe.violation "concept prerequisites"
            Pp.(
              str "the element " ++ Names.Id.print l ++ str " of the module " ++ str (ModPath.to_string source)
              ++ str
                " is a member of a struct written ahead of the concepts, outside it, and nothing stands in for it" );
        (Cpp_ast.elements ~source (Cpp_ast.concat Pp.fnl stand_ins), moved) )
    else (p, {nothing_moved with concepts = c})
  in
  Entities.start_render ~file;
  (* [ppl] writes each module's elements in the visibility planned for it
     ({!Unit_plan.Cpp_state.element_position}); what follows only assembles what was written
     there. *)
  let wrapper_parts, deferred_definitions, p, moved =
    let analysis = get_structure_analysis cx in
    let wrapper_names =
      List.map
        (fun (mi : Core_plan.Structure.module_info) ->
          ((mi.modpath, mi.sels), mi.wrapper_name) )
        analysis.sorted_modules
    in
    (* Each wrapper module contributes up to three fragments: declarations that
       go in its struct, and definitions and lifted helpers that must follow
       it. *)
    let wrapper_parts =
      List.filter_map
        (fun ((mp, sel), wrapper_name) ->
          match wrapper_name with
          | None -> None
          | Some name ->
            let func_sels = List.filter is_func_decl sel in
            let old_decls = !current_structure_decls in
            current_structure_decls := sel;
            let p_specs, p_defs, p_ahead, p_lifted, p_lifted_specs =
              pp_wrapper_module_dual cx ~is_header top mp func_sels
            in
            current_structure_decls := old_decls;
            if is_header && Cpp_ast.body_is_empty p_specs = Option.has_some (unmerged_wrapper u name) then
              Base.Probe.violation "unmerged wrappers"
                Pp.(
                  str "the wrapper " ++ str name
                  ++ str
                       ( if Cpp_ast.body_is_empty p_specs then " was planned to hold declarations and holds none"
                         else " holds declarations it was not planned to" ) );
            Some
              {
                module_ = mp;
                Wrapper_render.name = name;
                specs = p_specs;
                defs = p_defs;
                ahead = p_ahead;
                lifted = p_lifted;
                lifted_specs = p_lifted_specs;
              } )
        wrapper_names
    in
    let deferred_definitions = List.map (fun w -> w.Wrapper_render.defs) wrapper_parts in
    let ppl ((mp, sel), wrapper_name) =
      let wrapper_specs name =
        match List.find_opt (fun w -> String.equal w.Wrapper_render.name name) wrapper_parts with
        | Some w -> w.specs
        | None -> Cpp_ast.module_body mp []
      in
      let place_in source ctx = place ~wrapper_bodies:(wrapper_bodies wrapper_parts) ctx ~source in
      let f = place_in mp in
      let joined_placed sel =
        let stays, moved = gathered (List.map (f top) sel) in
        (Cpp_ast.joined stays, moved)
      in
      let old_decls = !current_structure_decls in
      current_structure_decls := sel;
      let placed =
        match wrapper_name with
        | Some name ->
          let type_sels = List.filter (fun x -> not (is_func_decl x)) sel in
          let type_pp, type_moved = joined_placed type_sels in
          (* The wrapper struct belongs at its module's own place in the
             topological order, whether or not the module also declares types.
             A later module's constant is initialised inside its struct body, so
             a callee's struct has to be complete by then -- emitting the
             wrapper after everything else, as a leftover, is too late.  Unless
             a struct of its name written around an inductive was planned to
             hold its declarations, and has ({!file_layout}). *)
          let wrapper_pp, wrapper_moved =
            let specs = wrapper_specs name in
            if (not is_header) || Cpp_ast.body_is_empty specs
              || List.exists (fun h -> ModPath.equal h.wrapped mp) !file_layout.wrapper_homes then
              (Cpp_ast.empty, nothing_moved)
            else
              let struct_pp = pp_wrapper_struct name specs in
              if struct_hoists cx mp struct_pp then (Cpp_ast.empty, {nothing_moved with hoisted = [struct_pp]})
              else (struct_pp, nothing_moved)
          in
          (* A declaration lifted out of this module -- an instance struct -- is
             due at the same point, and for the same reason: a later module's
             constant may be initialised from it. *)
          let ahead_pp, lifted_pp =
            match List.find_opt (fun (w : Wrapper_render.t) -> ModPath.equal w.module_ mp) wrapper_parts with
            | Some w -> (w.ahead, w.lifted)
            | None -> (Cpp_ast.empty, Cpp_ast.empty)
          in
          (* The wrapper struct and what was lifted out of it are elements of
             their own, assembled here rather than by [f]: an alias they spell
             goes in front of them, not in front of the whole section they end
             up in (see {!Cpp_ast.schedule}). *)
          let ahead_pp = Cpp_ast.top_level ahead_pp in
          let wrapper_pp = Cpp_ast.top_level wrapper_pp in
          let lifted_pp = Cpp_ast.top_level lifted_pp in
          (Cpp_ast.joined [type_pp; ahead_pp; wrapper_pp; lifted_pp], moved_together [type_moved; wrapper_moved])
        | None ->
          (* Which children a name collision forces inside a wrapper struct is
             layout, decided by {!Core_plan.Structure} before any rendering began;
             here we only read the answer back. *)
          let is_colliding_child l _se =
            Core_plan.Module_plan.wrapper_role u.modules (MPdot (mp, l)) = Some Core_plan.Module_plan.Flattened
          in
          (* Whether a wrapper formed is not the same question as which children
             it flattens: a bystander is recorded only when one did, so a child
             in either table says the struct is there to be written. *)
          let is_wrapped_child l = is_wrapped_child cx (MPdot (mp, l)) in
          let has_child_collision = wraps_children cx mp sel in
          if has_child_collision then (
            (* The wrapper's name was chosen with the collision that forced it in
               view, by {!Core_plan.Structure}; each wrapped child records it. *)
            let parent_name =
              List.find_map
                (fun (l, se) ->
                  match se with
                  | Core.Module.Structure_item.Module _ when is_wrapped_child l ->
                    Core_plan.Module_plan.wrapper_struct u.modules (MPdot (mp, l))
                  | _ -> None )
                sel
              |> Option.default
                   (Base.Table.escape_reserved_struct_name
                      (String.capitalize_ascii (string_of_modfile mp)))
            in
            (* The struct holds the module's elements in order, each flattened
               child's where the child is, written with no struct of its own:
               the header only the child's functions, the implementation all
               of it.  Where the child is, because the initialiser of a
               constant is no complete-class context: a function of the child
               it calls has to be declared ahead of it, which Rocq's order
               already ensures. *)
            let flattened (l, se) =
              match se with Core.Module.Structure_item.Module _ -> is_colliding_child l se | _ -> false in
            let child ctx enclosure ~keep (_, se) =
              match se with
              | Core.Module.Structure_item.Module
                {Core.Module.expr = Core.Module.Expr.Structure {path = inner_mp; items = inner_sel}; _} ->
                let stays, moved = gathered (List.map (place_in inner_mp ctx) (List.filter keep inner_sel)) in
                (Cpp_ast.module_ enclosure (Cpp_ast.module_body inner_mp stays), moved)
              | _ -> (Cpp_ast.empty, nothing_moved)
            in
            let body ctx enclosure ~keep sel =
              let stays, moved =
                gathered (List.map (fun x -> if flattened x then child ctx enclosure ~keep x else f ctx x) sel) in
              (Cpp_ast.module_body mp stays, moved)
            in
            if is_header then (
              (* A module type is a concept, and so is a class, and C++ has no
                 member concepts, so one written among a wrapper's elements
                 cannot stay there -- and cannot simply move ahead of the
                 wrapper either, because a functor elsewhere may be constrained
                 by it and be emitted first.  It goes where the concepts of a
                 nested module's typeclasses already go, which is the top of
                 the file, written as an element of the module it is one of,
                 a class's generated as a module's are ({!walk_as_rendered}). *)
              let class_concept (l, r, fields) =
                let d = generated_concept cx ~module_:mp r fields in
                let concept =
                  class_concept_element cx (element_position mp {top with in_struct = true}) ~module_:mp r d in
                Cpp_ast.elements ~source:mp concept
              in
              let concepts_moved =
                List.map
                  (fun ((_, se) as x) ->
                    let concepts, moved =
                      match se with
                      | Core.Module.Structure_item.Module_type _ ->
                        let concept, moved = f top x in
                        ([concept], moved)
                      | _ -> (List.map class_concept (declared_classes [x]), nothing_moved)
                    in
                    {moved with concepts = moved.concepts
                      @ List.filter (fun pp -> not (Cpp_ast.is_empty pp)) concepts} )
                  sel
              in
              let sel =
                List.filter
                  (fun (_, se) -> match se with Core.Module.Structure_item.Module_type _ -> false | _ -> true) sel in
              let body, body_moved =
                let inside = {top with in_struct = true} in
                body inside In_enclosing_scope ~keep:is_func_decl sel
              in
              let moved = moved_together (concepts_moved @ [body_moved]) in
              if Cpp_ast.body_is_empty body then (Cpp_ast.empty, moved)
              else
                ( Cpp_ast.top_level
                    (Cpp_ast.module_
                       (Struct {head = plain_struct (Named parent_name); layout = Block})
                       body ),
                  moved ) )
            else
              let body, moved = body top Out_of_line ~keep:(fun _ -> true) sel in
              (Cpp_ast.module_ Out_of_line body, moved) )
          else
            joined_placed sel
      in
      current_structure_decls := old_decls;
      placed
    in
    let placed = List.map ppl wrapper_names in
    let rendered = List.map2 (fun wn (p, _) -> (wn, p)) wrapper_names placed in
    let rev_rendered = List.rev rendered in
    let main_entry, pre_entries =
      match rev_rendered with
      | ((_, None), p) :: rest -> (Some p, List.rev rest)
      | _ -> (None, rendered)
    in
    let p_pre = joined snd pre_entries in
    let p =
      Cpp_ast.joined
        ( match main_entry with
        | Some main_p -> [p_pre; main_p]
        | None -> [p_pre] )
    in
    (wrapper_parts, deferred_definitions, p, moved_together (List.map snd placed))
  in
  let erased_aliases =
    let imports = if is_header then List.map (fun i -> Cpp_ast.text (str i)) !file_layout.promoted_imports else [] in
    let pads = if is_header then !file_layout.erased_aliases else [] in
    imports @ Entities.render_section top pads
  in
  (* Declared ahead of everything that could call them, which is everything:
     a lifted helper's definition is placed after the struct it came out of,
     and its callers are that struct's members.  This goes after the concepts
     because a helper's constraint may name one, and after the struct forward
     declarations because its parameters may name a struct -- a declaration
     needs those declared, not complete.  Redeclaring a helper that did land
     before its uses is legal and costs a line; deciding which those are would
     cost the property that makes this correct. *)
  let lifted_specs =
    if is_header then
      List.map (fun w -> w.Wrapper_render.lifted_specs) wrapper_parts
      @ Entities.render_section top !file_layout.lifted_specs
    else []
  in
  (* Last of all: a datatype's method whose body names a module's struct, which
     is emitted after every datatype.  Nothing else in the header is later. *)
  let deferred_members = Entities.render_section top (if is_header then !file_layout.member_defs else []) in
  (* Each section a chunk of its own, so that an alias no single element
     claimed -- one whose only use is in a section assembled out of several
     -- still lands in front of the first section that writes it rather than
     in the prologue.  The structs hoisted ahead of the file go alongside the
     lifted helpers and for the same reason, in front of them because a
     helper's own declaration may name one of them. *)
  let unit =
    { Cpp_ast.erased_aliases;
      concept_prerequisites = moved.prereqs;
      concepts = moved.concepts;
      hoisted_structs = moved.hoisted;
      lifted_specs;
      body = p;
      deferred_definitions;
      deferred_members;
      wrapper_bodies = wrapper_bodies wrapper_parts }
  in
  if Base.Probe.checking () then begin
    let written =
      List.concat_map Cpp_ast.wrapper_structs
        ( unit.erased_aliases @ unit.concept_prerequisites @ unit.concepts @ unit.hoisted_structs @ unit.lifted_specs
        @ (unit.body :: unit.deferred_definitions) @ unit.deferred_members )
    in
    let planned = List.map fst unit.wrapper_bodies in
    if List.sort String.compare written <> List.sort String.compare planned then
      Base.Probe.violation "wrapper homes"
        Pp.(
          str "the wrapper structs " ++ prlist_with_sep pr_comma str written
          ++ str " were written around a wrapper module's declarations, and those of "
          ++ prlist_with_sep pr_comma str planned ++ str " were planned to be" )
  end;
  let templates =
    List.map
      (fun a ->
        { Cpp_ast.name = ctor_alias_name a;
          homed = (match a.declared with In_struct_of _ -> true | At_namespace_scope _ -> false);
          holder = Option.has_some a.holder;
          declaration = Leaf_plan.ctor_alias_declaration a } )
      (Leaf_plan.ctor_aliases_declared_in top.plans ~file:(if is_header then Base.Common.Intf else Base.Common.Impl))
  in
  let forwards =
    if is_header then
      List.map
        (fun (f : Leaf_plan.forward_declaration) -> {Cpp_ast.struct_ = f.ref; forward_declaration = f.tree})
        !file_layout.forward_decls
    else []
  in
  let scheduled = Entities.resolve cx ~file (Cpp_ast.schedule ~templates ~forwards unit) in
  check_value_order cx program scheduled;
  (file, scheduled, forwarded_structs, top.plans)

let prepare_file cx u program ~is_header f s =
  Print.start_file_scope_census ();
  let (file, scheduled, forwarded_structs, spelling_plans), uses =
    Cpp_passes.Unit_program.observe_uses (fun () -> schedule_file cx u program ~is_header f s)
  in
  let file_scope_written = Print.file_scope_census () in
  {file; scheduled; forwarded_structs; unit_context = u; spelling_plans; uses; file_scope_written}

let file_uses prepared = prepared.uses

type named = {
  files : ModPath.Set.t;
  customs : Core.Ref.User.Set.t;
  headers : Base.Table.header list;
}

let named_in_header cx u prepared s =
  let unit_files = List.filter_map (fun (mp, _) -> if is_modfile mp then Some mp else None) s in
  let leaves =
    List.map
      (function
        | Cpp_ast.Declaration d -> Cpp_ast.Declaration {d with decl = Member_hoist.declared_only d.decl}
        | Absorbed d -> Absorbed {d with decl = Member_hoist.declared_only d.decl}
        | leaf -> leaf )
      (Cpp_ast.declarations_in_order prepared.scheduled)
  in
  let keys =
    List.concat_map (fun leaf -> List.map snd (Leaf_plan.unprinted_names u leaf @ Concepts.names_requested cx u leaf)) leaves
    @ structure_module_names cx s
  in
  let decls = List.filter_map (function Cpp_ast.Declaration {decl; _} | Absorbed {decl; _} -> Some decl | _ -> None) leaves in
  let types = function
    | Cpp_ast.Fields {fields; _} -> List.map snd fields
    | Synthesised_template {body; _} -> [body]
    | Assertion {subject = Instance {args; _}; _} -> args
    | _ -> []
  in
  let globals = List.concat_map Cpp_passes.Demands.globals_of_decl decls in
  { files =
      ModPath.Set.of_list
        ( List.filter_map (Base.Common.file_named_by ~unit_files) globals
        @ List.filter_map (Unit_plan.Cpp_names.file_named_by_key ~unit_files) keys );
    customs =
      List.fold_left
        (fun customs -> function Unit_plan.Cpp_resolution.Custom_text r -> Core.Ref.User.Set.add r customs | _ -> customs)
        Core.Ref.User.Set.empty keys;
    headers =
      List.sort_uniq Stdlib.compare
        ( List.concat_map (Cpp_passes.Demands.of_decl u) decls
        @ List.concat_map (Cpp_passes.Demands.of_type u) (List.concat_map types leaves)
        @ List.concat_map (Cpp_passes.Demands.of_modtype_concept u) (Entities.generated_concepts ())
        @ List.concat_map (Cpp_passes.Demands.of_type u) (Entities.generated_record_field_types ()) ) }

let print_file prepared =
  Base.State.bind Leaf_plan.forwarded_structs prepared.forwarded_structs @@ fun () ->
  Print.start_ctor_alias_census ();
  Print.start_file_scope_census ~written:prepared.file_scope_written ();
  let write =
    Entities.write_prepared prepared.unit_context prepared.spelling_plans ~file:prepared.file
  in
  let print () = Cpp_ast.print ~write prepared.scheduled in
  let file = print () in
  (* Printing a scheduled unit is a function of it: printed again, with
     nothing reset in between, it gives the same document and decides
     nothing -- no table grows, no name is decided.  [CRANE_RENDER_TWICE]
     checks it: every decision must have been made before printing. *)
  if Sys.getenv_opt "CRANE_RENDER_TWICE" <> None then begin
    let state () = (Base.Table.census (), List.length (Base.Common.names_decided_while_emitting ())) in
    let before = state () in
    if Stdlib.compare (print ()) file <> 0 then
      CErrors.anomaly (str "Crane: printing a scheduled translation unit again gave another document.");
    if state () <> before then
      CErrors.anomaly (str "Crane: printing a scheduled translation unit decided something.")
  end;
  Leaf_plan.check_ctor_alias_plan prepared.spelling_plans ~file:prepared.file;
  Print.check_file_scope_types ~file:prepared.file;
  file ++ fnl ()

(** Prepare the implementation of the given unit. *)
let prepare_impl cx u program s =
  prepare_file cx u program
    ~is_header:false
    (pp_structure_elem cx ~is_header:false (impl_decls cx))
    s

(** Prepare the header of the given unit. *)
let prepare_intf cx u program s =
  prepare_file cx u program
    ~is_header:true
    (pp_structure_elem cx ~is_header:true (header_decls cx))
    s

(** Language descriptor for C++ extraction. *)
let cpp_descr =
  {
    Backend.keywords = keywords;
    global_scope_keywords = c_library_globals;
    file_suffix = ".cpp";
    file_naming = file_of_modfile;
    preamble;
    prepare_impl = (fun cx program s -> prepare_impl cx (Core_to_cpp.Lowering_state.unit_context cx) program s);
    prepare_intf = (fun cx program s -> prepare_intf cx (Core_to_cpp.Lowering_state.unit_context cx) program s);
    print_file;
    sig_suffix = Some ".h";
    sig_preamble = preamble;
    (* A declaration printed on its own is written at the start of an
       implementation, where its module is the only one visible. *)
    pp_decl =
      (fun cx program ~module_ d ->
        Core_to_cpp.Lowering_state.with_finished_program cx program @@ fun () ->
        let u = Core_to_cpp.Lowering_state.unit_context cx in
        let ctx =
          { (file_start u (Core_to_cpp.Lowering_state.plans cx) Base.Common.Impl) with
            visibility = Some (toplevel_visibility [module_]) }
        in
        Cpp_ast.to_pp (pp_decls ctx (impl_decls cx ctx ~module_ d).rendered) );
  }
