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

(** Name resolution and qualification helpers for C++ code generation.

    This module contains all functions related to resolving and qualifying C++
    names for Rocq references: global names, inductive type names, struct
    qualifiers, typename prefixes, and cache-backed lookups. *)

open Pp
open Names
open Base.Table
open Base.Common
open Cpp_state

(** {2 Global name printing} *)

(* The resolver's naming of a key at a position ({!live_name}), for the
   checks below only: it is defined last, since it names through the
   functions here. *)
let live_name_for_checks : (render_ctx -> Cpp_resolution.key -> Base.Cpp_name.t) ref =
  ref
    (fun _ key ->
      CErrors.anomaly Pp.(str "Crane: " ++ Cpp_resolution.pp_key key ++ str " checked before the resolver exists."))

let violation_resolved key n here =
  Base.Probe.violation "names resolved"
    Pp.(
      Cpp_resolution.pp_key key ++ str " was resolved as " ++ str n
      ++ str " where the declaration naming it is written, and is named " ++ str here ++ str " where it is printed" )

(* [n], resolved for [key] where the declaration naming it is written;
   under CRANE_CHECK_IR it must be [key]'s name at [c], where it is
   printed. *)
let checked c key n =
  ( if Base.Probe.checking () then
      let here = !live_name_for_checks c key in
      if not (Base.Cpp_name.equal n here) then violation_resolved key (Base.Cpp_name.to_string n) (Base.Cpp_name.to_string here) );
  n

(* The resolver's writing of a global type's head at a position, for the
   check in {!type_head}, set beside {!live_name_for_checks}. *)
let live_head_for_checks : (render_ctx -> Cpp_resolution.head_form -> GlobRef.t -> Cpp_resolution.head) ref =
  ref (fun _ form r ->
      CErrors.anomaly
        Pp.(str "Crane: " ++ Cpp_resolution.pp_key (Type_head (form, r)) ++ str " checked before the resolver exists."))

(* The resolver's answer to a key that is not a name, for the checks of
   {!answered}, set beside {!live_name_for_checks}. *)
let live_value_for_checks : (render_ctx -> Cpp_resolution.key -> Cpp_resolution.value) ref =
  ref (fun _ key ->
      CErrors.anomaly Pp.(str "Crane: " ++ Cpp_resolution.pp_key key ++ str " checked before the resolver exists."))

let unresolved key =
  CErrors.anomaly Pp.(str "Crane: " ++ Cpp_resolution.pp_key key ++ str " was printed before it was resolved.")

let name_from c names frame key =
  match Cpp_resolution.find names frame key with
  | Found n -> checked c key n
  | Unresolved -> unresolved key
  | Not_requested ->
    CErrors.anomaly
      Pp.(str "Crane: a declaration names " ++ Cpp_resolution.pp_key key ++ str ", which resolving it did not ask for.")

(* The visibility [v] with the struct of the inductive [r] entered: a layer
   whose path names nothing a reference could be declared in, holding the
   constructors' struct names. *)
let inside_inductive_struct r v =
  match r with
  | GlobRef.IndRef ((kn, i) as ind) ->
    let ctors =
      List.init (Option.default 0 (Base.Table.get_ind_nb_ctors_opt kn i)) (fun j ->
          Base.Type_util.ctor_struct_id_of_ref (GlobRef.ConstructRef (ind, j + 1)) )
    in
    let scope =
      Id.of_string (Printf.sprintf "%sstruct_%s_%d" Base.Common.crane_local_prefix (Id.to_string (MutInd.label kn)) i)
    in
    let innermost =
      match visible_mps v with mp :: _ -> mp | [] -> CErrors.anomaly (Pp.str "Crane: no scope is visible.") in
    inside ~members:(Id.Set.of_list ctors) (ModPath.MPdot (innermost, scope)) [] v
  | _ -> v

(* The visibility [v] with the scope [entered] entered: a layer for an
   anonymous signature and for an inductive's struct, which declare names;
   none for the others. *)
let layer (entered : Cpp_resolution.entered) v =
  match entered with
  | Signature {signature; parameters} -> inside signature parameters v
  | Inductive_struct r -> inside_inductive_struct r v
  | In_struct | In_template | Function _ -> v

let visibility_at (c : render_ctx) what =
  match c.visibility with
  | Some v -> List.fold_right layer c.frame v
  | None -> CErrors.anomaly Pp.(str "Crane: " ++ what ++ str " where nothing planned what is visible.")

let visible_at c key = visibility_at c Pp.(Cpp_resolution.pp_key key ++ str " is named")

(* Naming [key] where nothing says what names are read off: everything
   written, planning's spelling included, resolves its names first, and only
   the resolver names live. *)
let named_nowhere key =
  CErrors.anomaly
    Pp.(str "Crane: " ++ Cpp_resolution.pp_key key ++ str " is named where nothing resolved the names written.")

(* [key]'s name at the position [c]: from the names resolved for what is
   being written, at the frame printing it has entered; at the resolver's
   position, as the resolver names it. *)
let named (c : render_ctx) key =
  match c.names with
  | Naming_live live -> live.key c key
  | No_names -> named_nowhere key
  | Names_resolved names -> name_from c names c.frame key

let pp_head (h : Cpp_resolution.head) =
  Pp.string_of_ppcmds (Base.Cpp_name.pp_scopes h.outer) ^ Base.Cpp_name.to_string h.head

(** How the global [r] is written as a type's head in the form [form] at the
    position [c]: as resolved for what is being written, at the frame
    printing has entered; at the resolver's position, as the resolver
    writes it. *)
let type_head (c : render_ctx) form r =
  let key = Cpp_resolution.Type_head (form, r) in
  match c.names with
  | Naming_live live -> live.head c form r
  | No_names -> named_nowhere key
  | Names_resolved names -> (
    match Cpp_resolution.find_head names c.frame form r with
    | Found h ->
      ( if Base.Probe.checking () then
          let here = !live_head_for_checks c form r in
          if here <> h then violation_resolved key (pp_head h) (pp_head here) );
      h
    | Unresolved -> unresolved key
    | Not_requested ->
      CErrors.anomaly
        Pp.(str "Crane: a declaration names " ++ Cpp_resolution.pp_key key
            ++ str ", which resolving it did not ask for.") )

let live_custom_text r =
  match written_custom_text r with
  | Some text -> Base.Cpp_name.foreign text
  | None -> CErrors.anomaly Pp.(str "Crane: " ++ GlobRef.print r ++ str " has no custom mapping to write.")

(* The text [r] is written as where it has an inline custom mapping. *)
let live_inline_custom_text r =
  if to_inline r && is_custom r then Some (Base.Cpp_name.to_string (live_custom_text r)) else None

let inline_custom_text (c : render_ctx) r =
  match c.names with
  | Naming_live live -> live.inline r
  | No_names -> named_nowhere (Inline_custom r)
  | Names_resolved names ->
    let text =
      match Cpp_resolution.find_inline names c.frame r with
      | Found text -> text
      | Not_requested ->
        CErrors.anomaly
          Pp.(str "Crane: a declaration names " ++ GlobRef.print r
              ++ str ", whose inline custom mapping resolving it did not ask about.")
      | Unresolved -> unresolved (Inline_custom r)
    in
    ( if Base.Probe.checking () then
        let here = live_inline_custom_text r in
        if here <> text then
          violation_resolved (Inline_custom r) (Option.default "no inline custom text" text)
            (Option.default "no inline custom text" here) );
    text

let custom_texts_named globals =
  List.filter_map (fun r -> if is_custom r then Some (Cpp_resolution.Custom_text r) else None) globals

(* Asked of every global, inline or not, so that a global no request
   covered is a miss and not a global written otherwise; asked without
   reading the text: a request writes nothing ({!Base.Table.check_written_custom}). *)
let inline_customs_named globals = List.map (fun r -> Cpp_resolution.Inline_custom r) globals

(** The name of a global reference at the position [c]: the replacement text
    of an inline custom mapping, otherwise as resolution settles it there.
    @param k  the extraction key category (e.g. [Type] or [Term])
    @param r  the global reference to name *)
let global_name c k r =
  match c.names with
  | Naming_live live -> live.global c k r
  | No_names -> named_nowhere (Global (k, r))
  | Names_resolved _ -> (
    match inline_custom_text c r with
    | Some custom_str -> Base.Cpp_name.foreign custom_str
    | None -> named c (Unmapped (k, r)) )

(* {!global_name} as the resolver names it at [c]. *)
let live_global_name c k r =
  match live_inline_custom_text r with
  | Some custom_str -> Base.Cpp_name.foreign custom_str
  | None -> Base.Common.resolve_ref_name (visible_at c (Unmapped (k, r))) k r

(** {!global_name} as text. *)
let str_global c k r = Base.Cpp_name.to_string (global_name c k r)

(** The short name of [r] at the position [c] ({!Cpp_resolution.Short}):
    its name in its own scope, unqualified. *)
let short_name c k r = Base.Cpp_name.to_string (named c (Short (k, r)))

(** The name [r] is declared under, wherever it is declared, written at the
    position [c]: the replacement text of an inline custom mapping, as
    resolved there ({!inline_custom_text}), otherwise its own short name. *)
let declared_name c k r = match inline_custom_text c r with Some custom_str -> custom_str | None -> short_name c k r

(** {!declared_name}, read to compare it with another name rather than to
    write it. *)
let declared_spelling k r =
  match Base.Table.inline_custom_text r with Some custom_str -> custom_str | None -> Base.Common.pp_global_name k r

(** The name of the struct wrapping [id] at namespace scope, its declared
    name [declared] as [declared] spells it: an inductive's wrapper is named
    after the inductive, capitalised; anything else is spelled as itself. *)
let wrapper_name_from declared id =
  Base.Table.escape_reserved_struct_name
    (match id with GlobRef.IndRef _ -> String.capitalize_ascii (declared Type id) | _ -> declared Type id)

(** {!wrapper_name_from} of {!declared_spelling}: the wrapper's name read to
    compare it with another. *)
let wrapper_spelling id = wrapper_name_from declared_spelling id

(** {!global_name} as a document. *)
let pp_global c k r = Base.Cpp_name.pp (global_name c k r)

(** The name a typeclass concept is declared and referenced under.  A concept
    may only appear at namespace scope, so it is hoisted out of every
    enclosing struct and carries no struct qualifier -- neither at its
    declaration nor at its uses.  A use in another file still names the file's
    namespace. *)
let concept_name c r = named c (Class_concept r)

(* {!concept_name} as the resolver names it where [v] is visible. *)
let live_concept_name layout v r =
  let name =
    match Core_plan.Module_plan.concept_name layout r with
    | Some name -> name
    | None -> Base.Common.pp_global_name Type r
  in
  match Base.Common.resolve_file_qualifier v Type r with
  | Some file -> Base.Cpp_name.name [Base.Cpp_name.Namespace file] name
  | None -> Base.Cpp_name.unqualified name

(** {!concept_name} as text. *)
let concept_name_of_ref c r = Base.Cpp_name.to_string (concept_name c r)

(** {!concept_name} as a document. *)
let pp_concept_name_of_ref c r = Base.Cpp_name.pp (concept_name c r)

let module_struct_name_of name =
  let raw = Base.Cpp_name.pp name in
  let s = Pp.string_of_ppcmds raw in
  let escaped = Base.Table.escape_reserved_struct_name s in
  if String.equal s escaped then raw else Pp.str escaped

let module_declared_name mp = Base.Table.escape_reserved_struct_name (Base.Common.emitted_module_name mp)

(** Whether the inductive [r] is promoted at the position [c]: promoted by
    the unit's plan, which nothing demotes in place, and not demoted in the
    body of the module whose element is being written
    ({!Module_frame.demoted_around}). *)
let promoted_at (c : render_ctx) r =
  Context.is_promoted_inductive c.unit r
  &&
  match c.module_ with
  | Some mp -> not (List.exists (globref_equal r) (Module_frame.demoted_around c.plans c.unit.scopes mp))
  | None -> true

(** Whether the inductive [r]'s namespace wrapper is merged with its struct
    at the position [c]: [r] is promoted there ({!promoted_at}), or no
    declaration was queued against its wrapper.  A merged wrapper is spelled
    [List<A>], an unmerged one [List::list<A>]. *)
let merged_at c r = promoted_at c r || not (in_unmerged_wrapper c.unit r)

(** {2 Name predicates and inductive/enum naming} *)

(** [mp_encloses outer mp] is whether [mp] is [outer] itself or a module
    nested inside it. *)
let rec mp_encloses outer mp =
  ModPath.equal outer mp
  ||
  match mp with
  | Names.ModPath.MPdot (parent, _) -> mp_encloses outer parent
  | _ -> false

(** How the module a reference was declared in stands to the module the struct
    being rendered came from. *)
type mp_relation =
  | Member  (** declared in that module, or in one nested inside it *)
  | Ancestor  (** declared in a module that encloses it *)
  | Unrelated  (** neither encloses the other *)

(** [mp_relation_to ~struct_mp r] classifies [r] against [struct_mp].  The
    three cases are exhaustive and mutually exclusive, which is what says that
    a reference the struct does not contain and that does not contain the
    struct is simply not a member of it. *)
let mp_relation_to ~struct_mp r =
  let r_mp = modpath_of_r r in
  if mp_encloses struct_mp r_mp then Member
  else if mp_encloses r_mp struct_mp then Ancestor
  else Unrelated

(** Whether [r] is a record type rather than an inductive with
    constructors.  A record gets no namespace wrapper, so it keeps its
    original case. *)
let is_record_inductive r =
  match r with
  | GlobRef.IndRef _ -> Base.Table.get_record_fields r <> []
  | _ -> false

(** Whether [r] is an inductive spelled bare at the position [c]: one the body
    of the module whose element is being written spells bare, as planned
    ({!Core_plan.Scope_plan.local_inductives}); none where no module's element is. *)
let local_at (c : render_ctx) r =
  match c.module_ with
  | None -> false
  | Some mp -> (
    match Core_plan.Scope_plan.local_inductives c.unit.scopes mp with
    | Some local -> List.exists (globref_equal r) local
    | None ->
      CErrors.anomaly
        Pp.(str "Crane: the body of the module " ++ str (ModPath.to_string mp)
            ++ str " has no planned local inductives.") )

(** [String.capitalize_ascii] of the name's text: the first character of its
    outermost qualifier, or of its base when it has none. *)
let capitalize_initial n =
  let cap = String.capitalize_ascii in
  match n with
  | Base.Cpp_name.Name {scopes = []; base} -> Base.Cpp_name.unqualified (cap base)
  | Base.Cpp_name.Name {scopes = Base.Cpp_name.Global :: _; _} -> n
  | Base.Cpp_name.Name {scopes = s :: rest; base} ->
    let s =
      match s with
      | Base.Cpp_name.Namespace t -> Base.Cpp_name.Namespace (cap t)
      | Base.Cpp_name.Class t -> Base.Cpp_name.Class (cap t)
      | Base.Cpp_name.Parameter t -> Base.Cpp_name.Parameter (cap t)
      | Base.Cpp_name.Global -> Base.Cpp_name.Global
    in
    Base.Cpp_name.name (s :: rest) base
  | Base.Cpp_name.Foreign text -> Base.Cpp_name.foreign (cap text)

(** The name with its final component capitalized. *)
let capitalize_base = Base.Cpp_name.map_base String.capitalize_ascii

(** A type's struct name is its own, capitalized: under separate
    extraction's full qualification that is the final component; otherwise
    the name's initial, which is the final component's whenever the name is
    unqualified. *)
let capitalize_struct n =
  if Base.Common.get_force_cross_file_qualification () then capitalize_base n else capitalize_initial n

(** Whether capitalizing [base_name], the name of the inductive [r], would
    collide with its parent module's struct name. *)
let collides_with_parent base_name r =
  match r with
  | GlobRef.IndRef (kn, _) ->
    let capitalized = String.capitalize_ascii base_name in
    let parent_mp = Names.MutInd.modpath kn in
    ( match parent_mp with
    | Names.ModPath.MPdot (_, label) ->
      String.equal
        capitalized
        (String.capitalize_ascii (Names.Id.to_string label))
    | _ -> false )
  | _ -> false

(** Whether the inductive [r] is a member of the struct its own capitalized
    name would repeat: one named as its module, case aside, that is not
    promoted to the module's struct.  C++ allows no member its class's name,
    so such a one is spelled as it is declared, [Outer::Stack::stack], under
    separate extraction as under any other. *)
let keeps_declared_name ~promoted r =
  collides_with_parent (Base.Common.pp_global_name Type r) r && not (promoted r)

(** {!capitalize_base}, of the name [n] of the inductive [r] at the position
    [ctx], unless it keeps its declared name ({!keeps_declared_name}). *)
let capitalize_member ctx r n =
  if keeps_declared_name ~promoted:(promoted_at ctx) r then n else capitalize_base n

(** The name of the inductive [r] at the position [ctx], and whether it is
    a non-local inductive's, which stands for its namespace wrapper:
    {ul
    {- an eponymous record: its module's struct's name, capitalized;}
    {- a promoted inductive: its struct's name, capitalized ({!capitalize_struct});}
    {- a local inductive: its own name (e.g. [list], [EvenTree]), capitalized
       under separate extraction's full qualification;}
    {- any other inductive: its name capitalized (e.g. [List], [Nat]), the
       one case answering [true].}}
    Any other global is named as {!global_name} names it. *)
let inductive_name ctx r =
  let n, needs_ns =
    match r with
    | GlobRef.IndRef _ when Core_plan.Module_plan.is_eponymous_record ctx.unit.modules r ->
      (Base.Cpp_name.unqualified (Base.Common.pp_type_name_capitalized r), false)
    | GlobRef.IndRef _ when promoted_at ctx r ->
      (capitalize_struct (global_name ctx Type r), false)
    | GlobRef.IndRef _ when local_at ctx r ->
      if Base.Common.get_force_cross_file_qualification () then
        (capitalize_member ctx r (Base.Cpp_name.unqualified (Base.Common.pp_global_name Type r)), false)
      else (global_name ctx Type r, false)
    | GlobRef.IndRef _ when Base.Common.get_force_cross_file_qualification () ->
      (capitalize_member ctx r (global_name ctx Type r), true)
    | GlobRef.IndRef _ -> (capitalize_initial (global_name ctx Type r), true)
    | _ -> (global_name ctx Type r, false)
  in
  (n, needs_ns)

let enum_name_collides_with_parent r = collides_with_parent (Base.Common.pp_global_name Type r) r

(** Capitalize an enum type name, avoiding collision with parent module.
    @param s the base (unqualified) name string of the enum type
    @param r the [GlobRef] of the enum inductive, used for collision detection
    @return [s] unchanged if capitalization would collide with the parent
            module's struct name; otherwise [String.capitalize_ascii s] *)
let capitalize_enum_name s r =
  if enum_name_collides_with_parent r then
    s
  else
    String.capitalize_ascii s

(** An enum's name, its final component capitalized unless that would collide
    with its parent module's struct name. *)
let enum_name n r = if enum_name_collides_with_parent r then n else capitalize_base n

(** {!enum_name}, its short name read at the position [c]. *)
let enum_name_at c n r = if collides_with_parent (short_name c Type r) r then n else capitalize_base n

(** The name of a promoted inductive (one that IS its module struct), from its
    resolved name: the inductive's own label goes when it is its parent
    module's, case aside, so that [Foo::foo] is [Foo] and [Ns::Trie::trie] is
    [Ns::Trie]; otherwise the final component is capitalized. *)
let promoted_name n =
  match n with
  | Base.Cpp_name.Name {scopes; base} -> (
    match List.rev scopes with
    | (Base.Cpp_name.Namespace parent | Base.Cpp_name.Class parent | Base.Cpp_name.Parameter parent) :: rev_outer
      when String.equal (String.lowercase_ascii parent) (String.lowercase_ascii base) ->
      Base.Cpp_name.name (List.rev rev_outer) (String.capitalize_ascii parent)
    | _ -> capitalize_base n )
  | Base.Cpp_name.Foreign _ -> capitalize_base n

(** The name without a trailing [A::A]: when its innermost qualifier is its
    final component, the qualifier goes -- if another qualifier is left in
    front of it ([X::A::A] is [X::A]), or [allow_bare] allows none ([A::A] is
    [A]).  A leading [::] names the global scope and is no qualifier here. *)
let dedup_tail ?(allow_bare = false) n =
  match n with
  | Base.Cpp_name.Name {scopes; base} -> (
    let global, inner =
      match scopes with Base.Cpp_name.Global :: rest -> ([Base.Cpp_name.Global], rest) | s -> ([], s)
    in
    match List.rev inner with
    | last :: rev_outer
      when last <> Base.Cpp_name.Global
           && String.equal (Base.Cpp_name.scope_text last) base
           && (rev_outer <> [] || allow_bare) ->
      Base.Cpp_name.name (global @ List.rev rev_outer) base
    | _ -> n )
  | Base.Cpp_name.Foreign _ -> n

(** The C++ type name for an inductive reference, handling eponymous records,
    promoted inductives, enums, locals, and merged/unmerged wrappers. *)
let inductive_type_name ctx r =
  let force = Base.Common.get_force_cross_file_qualification () in
  match r with
  | GlobRef.IndRef _ when Core_plan.Module_plan.is_eponymous_record ctx.unit.modules r ->
    let cap_name = Base.Common.pp_type_name_capitalized r in
    if force && Base.Cpp_name.is_qualified (global_name ctx Type r) then
      Base.Cpp_name.name [Base.Cpp_name.Class cap_name] cap_name
    else Base.Cpp_name.unqualified cap_name
  | GlobRef.IndRef _ when promoted_at ctx r ->
    if local_at ctx r then
      Base.Cpp_name.unqualified (String.capitalize_ascii (Base.Common.pp_global_name Type r))
    else promoted_name (global_name ctx Type r)
  | GlobRef.IndRef _ when is_record_inductive r -> global_name ctx Type r
  | GlobRef.IndRef _ when is_enum_inductive r ->
    let n = global_name ctx Type r in
    enum_name
      (if Base.Cpp_name.is_qualified n then n
       else Base.Cpp_name.unqualified (Base.Common.pp_global_name Type r))
      r
  | GlobRef.IndRef _ when local_at ctx r ->
    if force then capitalize_member ctx r (global_name ctx Type r) else global_name ctx Type r
  | GlobRef.IndRef _ when force && keeps_declared_name ~promoted:(promoted_at ctx) r -> global_name ctx Type r
  | GlobRef.IndRef _ ->
    let n = global_name ctx Type r in
    if Base.Cpp_name.is_qualified n then
      if not force then n
      else if merged_at ctx r then promoted_name n
      else capitalize_base n
    else if merged_at ctx r then capitalize_initial n
    else Base.Cpp_name.inside (capitalize_initial n) (fun s -> Base.Cpp_name.Class s) n
  | _ -> global_name ctx Type r

(** Whether the name [n] needs [typename] at the position [ctx]: C++
    requires it in front of a qualified, possibly dependent, type name inside
    a class template. *)
let needs_typename (ctx : render_ctx) n = ctx.in_template && Base.Cpp_name.is_qualified n

(** Whether template arguments after the qualified name [n] need the
    [template] disambiguator at the position [ctx]: inside a class template,
    where any qualifier may name one of its members, or where a qualifier of
    [n] is dependent wherever it is written. *)
let needs_template_keyword (ctx : render_ctx) n = ctx.in_template || Base.Cpp_name.dependent n

(** The [typename] prefix the name [n] needs at the position [ctx]
    ({!needs_typename}). *)
let typename_prefix_for (ctx : render_ctx) n =
  if needs_typename ctx n then str "typename " else mt ()

(** Whether the qualifiers [quals], outermost first, are written in [n],
    one after another. *)
let names_through n quals =
  let texts = List.map Base.Cpp_name.scope_text (Base.Cpp_name.scopes n) in
  let rec starts_with = function
    | _, [] -> true
    | t :: ts, q :: qs -> String.equal t q && starts_with (ts, qs)
    | [], _ :: _ -> false
  in
  let rec somewhere = function
    | [] -> quals = []
    | _ :: rest as ts -> starts_with (ts, quals) || somewhere rest
  in
  match n with
  | Base.Cpp_name.Foreign text -> Base.Common.contains_substring text (String.concat "::" quals ^ "::")
  | Base.Cpp_name.Name _ -> somewhere texts

(** The struct qualifiers to write in front of [r]'s type name [n] when
    generating out-of-struct definitions.

    In a [.cpp] file, types defined inside the enclosing struct need to be
    qualified (e.g. [MyStruct::NestedType]) because the return-type position
    is outside the class scope.
    @param r the global reference whose C++ type name may need a struct
             qualifier
    @param n the name [r] is otherwise written under
    @return the qualifiers, outermost first, when qualification is required,
            or none otherwise *)
let struct_scopes_for (ctx : render_ctx) r n =
  match ctx.scope with
  | Some {scope = scope; _} when not ctx.in_struct ->
    let classes = List.map (fun s -> Base.Cpp_name.Class s) in
    let struct_scopes = classes scope.Core_plan.Scope_plan.qualifier in
    (* How [r]'s module stands to the struct's, by kernel path: the textual
       tests below fire on a sibling module whose path merely contains the
       struct's name -- a file named after its module. *)
    let relation = mp_relation_to ~struct_mp:scope.Core_plan.Scope_plan.module_ r in
    let member_of_struct () = relation = Member in
    (* Already qualified by the struct -- nothing to add. *)
    if names_through n scope.Core_plan.Scope_plan.qualifier then []
    (* An inductive promoted to the struct, and an eponymous record merged
       into it, is the struct, and qualified by its own name it would name
       the struct's constructor; it takes the qualifier the struct itself is
       written with. *)
    else if
      (promoted_at ctx r || Core_plan.Module_plan.is_eponymous_record ctx.unit.modules r)
      && ModPath.equal (modpath_of_r r) scope.Core_plan.Scope_plan.module_
    then
      match List.rev struct_scopes with
      | _ :: (_ :: _ as enclosing) -> List.rev enclosing
      | _ -> []
    (* Eponymous records are merged into the module struct at global scope,
       so they don't get an extra wrapper prefix.  However, when the record
       itself lives inside the current struct (nested sub-module), we must
       still qualify it in the [.cpp] file. *)
    else if Core_plan.Module_plan.is_eponymous_record ctx.unit.modules r then
      if member_of_struct () then struct_scopes else []
    (* Non-local records are placed at C++ global scope (before the struct),
       so they never need the struct prefix. *)
    else if is_record_inductive r && not (local_at ctx r) then []
    (* Enums at global scope need no prefix; those inside the struct do. *)
    else if Base.Table.is_enum_inductive r then
      if Core_plan.Module_plan.is_global_scope_enum ctx.unit.modules r then []
      else if member_of_struct () then struct_scopes
      else []
    (* A name the struct's module contributes to global scope rather than to
       the struct is never a member of it: a [using T = ...] alias, which C++
       puts outside, and a type class instance, which Crane lifts out so that
       a concept's template argument can be written unqualified.  Both are
       recorded by the module layout, which knows where the declaration goes;
       the kernel module path consulted below only knows where it came from,
       and for these two answers [Member]. *)
    else if Core_plan.Module_plan.is_global_scope_type ctx.unit.modules r then []
    (* The kernel module path settles the question: the type is a member of
       this struct exactly when it was declared in the module the struct came
       from, or in one nested inside it.  Comparing the struct's C++ name with
       the type's Rocq path instead gives up whenever the module was emitted
       under a different name -- a duplicate-avoidance rename ([Pos] and
       [Coq_Pos]) or a collision suffix -- and fires spuriously when the paths
       merely share a prefix, as they do when the enclosing library is named
       after the module.  A type declared in a module that neither contains
       nor is contained by this struct's is not a member of it, so it takes no
       qualifier at all. *)
    else (
      match relation with
      | Member -> struct_scopes
      | Unrelated -> []
      (* A name declared in a module that encloses this struct is qualified by
         that module, never by the struct -- and only when the module is
         emitted as a struct of its own.  The extraction root is not: its
         members sit at global scope, so the bare name is already right.  A
         module that is a struct is named as its plan qualifies its
         out-of-line members ({!Core_plan.Scope_plan.qualifier}). *)
      | Ancestor -> (
        match Core_plan.Scope_plan.of_module ctx.unit.scopes (modpath_of_r r) with
        | Some sc when Base.Common.is_struct_module (modpath_of_r r) -> classes sc.Core_plan.Scope_plan.qualifier
        | _ -> [] ) )
  | _ -> []

(** The global-scope qualifier [::] in front of a type name when a
    module-local inductive of the same name shadows it.

    A user inductive named [Nat] is rendered inside its module struct as
    [Nat], which is exactly the name Crane gives the runtime [nat] at C++
    global scope.  Unqualified lookup from inside the struct then finds the
    user's type, so [static Nat toNat(const Nat &n)] declares the wrong return
    type.  Naming the global one [::Nat] is unambiguous wherever it appears --
    including inside the global struct itself -- so no other name has to move.

    The nested names are the plan's, in the unit's context [u] before
    anything is printed ({!Context.t.nested_structs}); the printer checks, under
    [CRANE_CHECK_IR], that it printed exactly those. *)
let global_scopes_for u r n =
  match r with
  | GlobRef.IndRef _ when not (Base.Cpp_name.is_qualified n) ->
    if Cpp_state.is_shadowed_global_name u (Base.Cpp_name.to_string n) r then [Base.Cpp_name.Global] else []
  | _ -> []

let wrapper_qualify = Cpp_state.wrapper_qualify

(** The name a type is written under, from outside the struct that owns it.

    A module a name collision forced into a struct keeps its declarations
    there, so a use of one from elsewhere has to say which struct -- the same
    answer {!Cpp_state.wrapper_qualify} already gives the {i term} printer for
    a call into such a module.  Only the term printer was asking: an inductive
    reaches the reader through {!inductive_name}, which qualifies for its own
    reasons, and everything else a wrapped module declares -- a type class
    instance above all, named as a concept's template argument -- came out
    bare.

    The exceptions are the ones {!struct_scopes_for} already makes, and for
    its reasons: a [using T = ...] alias and a {i lifted} instance are
    contributed to namespace scope rather than to the struct, so the module
    path they came from does not say where they went.

    An inductive is excluded outright.  It reaches the reader through
    {!inductive_name} and the [Tnamespace] machinery, which qualify it for
    their own reasons and by their own spelling; asking here as well turns a
    settled [List<A>] into [Datatypes::template List<A>].  A type class is
    excluded for the reason {!concept_name_of_ref} gives: a concept may only be
    declared at namespace scope, so it is never inside the struct to begin
    with.

    Inside the struct the qualifier must not be written at all.  The class is
    incomplete while its own body is being printed, so [Wrapper::member] there
    names nothing -- and the member is in scope unqualified anyway. *)
let wrapper_qualified_type_name (ctx : render_ctx) r n =
  match r with
  | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> n
  | _ when Base.Table.is_typeclass r -> n
  | _ when Core_plan.Module_plan.is_global_scope_type ctx.unit.modules r -> n
  | _ -> if ctx.in_struct then n else wrapper_qualify ctx.unit.modules r n

(** Whether the global [x] needs a [::] prefix at the position [ctx]: in an
    out-of-line definition of a struct's member, an unqualified call of a
    function declared outside that struct's module would otherwise name the
    struct's own member of that name. *)
let needs_global_qualifier (ctx : render_ctx) x =
  match ctx.scope with
  | Some {scope = scope; _} ->
    (not (Base.Cpp_name.is_qualified (global_name ctx Term x)))
    && not (mp_encloses (modpath_of_r x) scope.Core_plan.Scope_plan.module_)
  | None -> false

(* The answer [key] resolved to, read off it by [read], at the position
   [c]: as resolved for what is being written ([find] in its table), at the
   frame printing has entered; at the resolver's position, as the resolver
   answers it.  Under CRANE_CHECK_IR the resolved answer must be the
   resolver's where it is printed. *)
let answered (c : render_ctx) key ~find ~read ~equal ~pp =
  match c.names with
  | Naming_live live -> read (live.value c key)
  | No_names -> named_nowhere key
  | Names_resolved names -> (
    match find names c.frame with
    | Cpp_resolution.Found a ->
      ( if Base.Probe.checking () then
          let here = read (!live_value_for_checks c key) in
          if not (equal a here) then
            violation_resolved key (Pp.string_of_ppcmds (pp a)) (Pp.string_of_ppcmds (pp here)) );
      a
    | Unresolved -> unresolved key
    | Not_requested ->
      CErrors.anomaly
        Pp.(str "Crane: a declaration names " ++ Cpp_resolution.pp_key key
            ++ str ", which resolving it did not ask for.") )

let not_answered key =
  CErrors.anomaly Pp.(str "Crane: the resolver did not answer " ++ Cpp_resolution.pp_key key ++ str ".")

let reference_equal (a : Cpp_resolution.reference) (b : Cpp_resolution.reference) =
  match (a, b) with
  | Named_value a, Named_value b -> Base.Cpp_name.equal a.name b.name && a.type_arguments = b.type_arguments
  | Record_member a, Record_member b -> Base.Common.globref_equal a.record b.record && a.type_params = b.type_params
  | _ -> false

(** How the constant or constructor [r] is written as a value at the
    position [c] ({!Cpp_resolution.Value_reference}). *)
let value_reference c r =
  let key = Cpp_resolution.Value_reference r in
  answered c key
    ~find:(fun names frame -> Cpp_resolution.find_reference names frame r)
    ~read:(function Cpp_resolution.Reference a -> a | _ -> not_answered key)
    ~equal:reference_equal ~pp:Cpp_resolution.pp_reference

(** How a value naming [r] reads it at the position [c]
    ({!Cpp_resolution.Value_access}). *)
let access c r =
  let key = Cpp_resolution.Value_access r in
  answered c key
    ~find:(fun names frame -> Cpp_resolution.find_access names frame r)
    ~read:(function Cpp_resolution.Access a -> a | _ -> not_answered key)
    ~equal:( = ) ~pp:Cpp_resolution.pp_access

(** Whether [key], a {!Cpp_resolution.Read_by_a_function} or a
    {!Cpp_resolution.Held_back_concept}, holds at the position [c]. *)
let holds c key =
  answered c key
    ~find:(fun names frame -> Cpp_resolution.find_holds names frame key)
    ~read:(function Cpp_resolution.Holds b -> b | _ -> not_answered key)
    ~equal:Bool.equal ~pp:Pp.bool

(** The struct a definition of [owner] written outside every struct body at
    the position [c] is a member of ({!Cpp_resolution.Out_of_line_scope}). *)
let out_of_line_scope c owner =
  let key = Cpp_resolution.Out_of_line_scope owner in
  answered c key
    ~find:(fun names frame -> Cpp_resolution.find_scope names frame owner)
    ~read:(function Cpp_resolution.Scope s -> s | _ -> not_answered key)
    ~equal:
      (Option.equal (fun (s : Core_plan.Scope_plan.scope) (s' : Core_plan.Scope_plan.scope) ->
           ModPath.equal s.module_ s'.module_ && List.equal String.equal s.qualifier s'.qualifier ))
    ~pp:(function Some s -> Pp.str (Core_plan.Scope_plan.qualifier s) | None -> Pp.str "no scope")

(* {!value_reference} as the resolver answers it at [ctx]: through the
   eponymous template record a member of one is written through; otherwise
   by its name, qualified by the collision wrapper holding it, or with [::]
   from an out-of-line definition of a struct that does not enclose it. *)
let live_value_reference ctx x : Cpp_resolution.reference =
  match Core_plan.Module_plan.eponymous_record_containing ctx.unit.modules x with
  | Some {Core_plan.Module_plan.record; type_params} when type_params > 0 -> Record_member {record; type_params}
  | containing ->
    let name = global_name ctx Term x in
    let qualified = wrapper_qualify ctx.unit.modules x name in
    let name =
      if not (Base.Cpp_name.equal qualified name) then qualified
      else if needs_global_qualifier ctx x then Base.Cpp_name.within Base.Cpp_name.Global name
      else name
    in
    Named_value {name; type_arguments = Option.is_empty containing}

(** [functor_app_body u mp]: the module whose body [mp] has, through
    aliases and functor applications: [P] for [R := P D].  A child of an
    application is the functor body's child. *)
let rec functor_app_body (u : Context.t) mp =
  match Core_plan.Module_plan.functor_app_source u.modules mp with
  | Some source -> functor_app_body u source (* iterate to fixpoint *)
  | None -> (
    match mp with
    | ModPath.MPdot (parent, lbl) ->
      (* The child of a resolved parent may be an application in turn --
         [SLLS.SLLP] is [SoundFn.SLLP] once [SLLS] is [SoundFn], and that
         is [PredFn] -- so it is resolved again. *)
      let resolved_parent = functor_app_body u parent in
      if ModPath.equal resolved_parent parent then mp else functor_app_body u (ModPath.MPdot (resolved_parent, lbl))
    | _ -> mp )

(* {!access} as the resolver answers it: the accessors planned before
   rendering ({!Emit.Files.plan_accessors}), recorded by module and label, and by
   canonical name. *)
let live_access (u : Context.t) x : Cpp_resolution.access =
  let x_mp = modpath_of_r x in
  let x_lbl = label_of_r x in
  let resolved_x_mp = functor_app_body u x_mp in
  let planned =
    List.exists
      (fun (reg_mp, reg_lbl) -> Id.equal x_lbl reg_lbl
        && (ModPath.equal x_mp reg_mp || ModPath.equal resolved_x_mp reg_mp))
      (Cpp_state.template_static_accessor_names u)
  in
  (* A constant reached through a module alias is the target's own, which
     its canonical name says.  One reached through a functor parameter has
     whatever shape the argument gives it, and the use accepts both: any
     accessor of the same name makes it one. *)
  let accessor =
    planned
    || (match x with
       | GlobRef.ConstRef c -> Cpp_state.is_template_static_accessor_constant u c
       | _ -> false)
    || Base.Common.under_mp_bound x_mp
       && List.exists (fun (_, reg_lbl) -> Id.equal x_lbl reg_lbl) (Cpp_state.template_static_accessor_names u)
  in
  if not accessor then Variable else if Base.Common.under_mp_bound x_mp then Either_form else Accessor

(** {2 Name-resolution cache and cached predicates} *)

(* These query the precomputed {!Core_plan.Name_resolution} cache, where the unit's
   context holds it ({!Context.t.names}), for how an inductive is classified:
   eponymous record, enum, record.  The names themselves are produced by the
   functions above ({!inductive_type_name}, {!inductive_name}), which depend
   on the position being written; the cache only answers the questions that
   decide how a name is rendered. *)

(** [cached_lookup] of the name-resolution cache where the unit's context
    [u] holds one; otherwise [fallback].
    @param cached_lookup function applied to the [Core_plan.Name_resolution.t] cache and
                         [r] when the cache is available
    @param fallback      function applied to [r] when no cache is present
    @param r             the global reference to classify
    @return the result of [cached_lookup] or [fallback], depending on cache
            availability *)
let with_cache (u : Context.t)
    (cached_lookup : Core_plan.Name_resolution.t -> GlobRef.t -> 'a)
    (fallback : GlobRef.t -> 'a)
    (r : GlobRef.t) : 'a =
  match u.names with
  | Some cache -> cached_lookup cache r
  | None -> fallback r

(** {!Core_plan.Module_plan.is_eponymous_record} of [layout]. *)
let is_eponymous_record_cached layout r = Core_plan.Module_plan.is_eponymous_record layout r

(** {!Core_plan.Module_plan.is_global_scope_enum} of [layout]. *)
let is_global_scope_enum_cached layout r = Core_plan.Module_plan.is_global_scope_enum layout r

(** How [r] is classified: as the unit's cache says, where the unit is
    planned; [External] for an inductive another unit or library declares,
    and before planning (a detached preview), where the tables answer. *)
let classify_cached u : GlobRef.t -> Core_plan.Name_resolution.answer =
  with_cache u Core_plan.Name_resolution.classify (fun _ -> Core_plan.Name_resolution.External)

(** Whether [r] is an enum, as the unit classifies it, or the tables for an
    external one. *)
let is_enum_cached u (r : GlobRef.t) : bool =
  match classify_cached u r with
  | Unit Enum -> true
  | Unit _ -> false
  | External -> is_enum_inductive r

(** Whether [r] is a record, eponymous or not, as the unit classifies it,
    or the tables for an external one. *)
let is_record_cached u (r : GlobRef.t) : bool =
  match classify_cached u r with
  | Unit (Record _ | Eponymous_record _) -> true
  | Unit _ -> false
  | External -> is_record_inductive r

(** How an inductive's struct is spelled where it is declared. *)
type struct_spelling =
  | Eponymous_record_name  (** Its module's struct's name, capitalised. *)
  | Capitalized  (** Its own name, capitalised. *)
  | As_declared  (** Its own name. *)

(** The spelling of [id]'s struct at its declaration, [local] where the
    declaration is rendered among the inductives local to it: a promoted
    inductive, and one a reference sees as merged, take the merged spelling. *)
let struct_spelling (u : Context.t) ~merged ~promoted ~local id =
  match id with
  | GlobRef.IndRef _ when is_eponymous_record_cached u.modules id -> Eponymous_record_name
  | GlobRef.IndRef _ when promoted id -> Capitalized
  | GlobRef.IndRef _ when is_record_cached u id -> As_declared
  | GlobRef.IndRef _ when Base.Common.get_force_cross_file_qualification () ->
    if keeps_declared_name ~promoted id then As_declared else Capitalized
  | GlobRef.IndRef _ when (not local) && merged id ->
    (* An inductive written straight into an enclosing struct has no
       namespace wrapper to be merged with, so nothing capitalised its
       declaration -- but a reference to it, being neither local nor behind
       an unmerged wrapper, spells the merged name.  One struct cannot be
       declared [dval] and named [Dval]; the reference is what every other
       file sees, so the declaration follows it. *)
    Capitalized
  | _ -> As_declared

(** An enum's name where it is declared: its own, unqualified there. *)
let enum_declaration_name r = capitalize_enum_name (Base.Common.pp_global_name Type r) r

(** {!struct_spelling} as a string. *)
let struct_declaration_name u ~merged ~promoted ~local id =
  match struct_spelling u ~merged ~promoted ~local id with
  | Eponymous_record_name -> Base.Common.pp_type_name_capitalized id
  | Capitalized -> String.capitalize_ascii (Base.Common.pp_global_name Type id)
  | As_declared -> Base.Common.pp_global_name Type id

(** Look up method info for a function reference in the method registry,
    where every candidate a render collects is registered
    ({!Core_plan.Method_registry.planned_candidate}): the position of the receiver
    argument where [n] is a method, [None] otherwise.

    The answer is in the numbering of the arguments a C++ call site writes,
    not of the Core type's arrows: a candidate records the Core position, which is
    what reading its body wants, and an erased argument -- a dictionary, a
    [void] -- separates the two; the registry records the C++ one. *)
let lookup_method_this_pos n = Option.map snd (is_registered_method n)

let method_type_args d n tys =
  match tys with
  | [] -> []
  | _ ->
    (* The dictionaries come first, as for a free function; the positions
       carried and dropped count the function's variables after them. *)
    let instances =
      match Core_plan.Callable_abi.lookup d n with
      | Some abi ->
        List.length
          (List.filter
             (fun (p : Core_plan.Callable_abi.template_parameter) ->
               match p.origin with From_instance _ -> true | _ -> false )
             (Core_plan.Callable_abi.template_head abi) )
      | None -> 0
    in
    let carried = lookup_method_ind_tvar_positions n in
    let dropped = Core_plan.Callable_abi.dropped_positions d n in
    List.filteri
      (fun i _ -> i < instances || not (List.mem (i - instances) carried || List.mem (i - instances) dropped))
      tys

module IdSet = Set.Make (Names.Id)

(** {2 What a declaration not yet printed names} *)

let module_written (c : render_ctx) =
  match c.module_ with
  | Some mp -> mp
  | None -> CErrors.anomaly (Pp.str "Crane: templates were read off something written as no module's element.")

let functor_concept_scope mp =
  List.find_map (fun (m, scope) -> if ModPath.equal m mp then Some scope else None) !functor_concept_scopes

(* The concept scope of the module declaring the module type [kn], if its
   concept is a functor's. *)
let concept_scope_of = function ModPath.MPdot (mp0, _) -> functor_concept_scope mp0 | MPfile _ | MPbound _ -> None

let concept_extra_args kn = match concept_scope_of kn with Some scope -> scope.args | None -> []

let modtype_concept_name layout mp =
  let base = Core_plan.Structure.concept_name_of_label in
  match (mp, concept_scope_of mp) with
  | ModPath.MPdot (_, l), Some {functor_ = MPdot (_, fl); _} -> base fl ^ "_" ^ base l
  | MPdot (_, l), _ -> Option.default (base l) (Core_plan.Module_plan.modtype_concept_name layout mp)
  | (MPfile _ | MPbound _), _ ->
    CErrors.anomaly (Pp.str "modtype_concept_name: a module type is a member of a structure")

(* The concept of the module type [kn], as a reference written at the
   position [ctx], which sees [v], names it.  In separate extraction a
   concept lives in its file's namespace, so a reference from another file
   is qualified. *)
let modtype_concept_ref ctx v kn =
  match (kn, concept_scope_of kn) with
  | _, Some {functor_; _} -> (
    (* Declared at the file scope of the functor declaring it, and named
       after the functor. *)
    let name = modtype_concept_name ctx.unit.modules kn in
    match Base.Common.resolve_module_file_qualifier v functor_ with
    | Some file -> Base.Cpp_name.name [Base.Cpp_name.Namespace file] name
    | None -> Base.Cpp_name.unqualified name )
  | MPdot (mp0, _), None when Base.Common.get_force_cross_file_qualification () ->
    (* A top-level module type of another file is a concept in a namespace
       of the same name, which from outside the namespace names the
       namespace: [C::C].  The file is the one holding the module whose
       element is being written, which the plan says, not the visibility in
       effect. *)
    let resolved = Base.Common.resolve_module_in v kn in
    let rec file_of = function
      | ModPath.MPfile _ as mp -> mp
      | MPdot (mp, _) -> file_of mp
      | MPbound _ -> mp0
    in
    let foreign_file =
      match mp0 with MPfile _ -> not (ModPath.equal mp0 (file_of (module_written ctx))) | _ -> false
    in
    if foreign_file && not (Base.Cpp_name.is_qualified resolved) then
      Base.Cpp_name.inside resolved
        (fun s -> Base.Cpp_name.Namespace s)
        (Base.Cpp_name.unqualified (modtype_concept_name ctx.unit.modules kn))
    else resolved
  | MPdot _, None ->
    (* Monolithic extraction: resolving the module records the file it names;
       the short label is the concept's name everywhere in the one file. *)
    ignore (Base.Common.resolve_module_in v kn);
    Base.Cpp_name.unqualified (modtype_concept_name ctx.unit.modules kn)
  | (MPfile _ | MPbound _), None -> Base.Common.resolve_module_in v kn

let file_named_by_key ~unit_files : Cpp_resolution.key -> ModPath.t option = function
  | Module mp | Module_in_expression mp -> Base.Common.file_of_module_named ~unit_files mp
  | Modtype_concept kn -> (
    match concept_scope_of kn with
    | Some {functor_; _} -> Base.Common.file_of_module_named ~unit_files functor_
    | None -> Base.Common.file_of_module_named ~unit_files kn )
  | Global (_, r)
  | Unmapped (_, r)
  | Inductive_scope r
  | Type_head (_, r)
  | Value_reference r
  | Built_struct r
  | Enumerator_qualifier (_, r) ->
    Base.Common.file_named_by ~unit_files r
  | Module_declared _ | Short _ | Inductive_value _ | Class_concept _ | Modtype_concept_declared _ | Definition _
  | Custom_text _ | Inline_custom _ | Value_access _ | Read_by_a_function _ | Held_back_concept _
  | Out_of_line_scope _ ->
    None

let struct_definition_name ctx id =
  let local = local_at ctx id and merged = merged_at ctx and promoted = promoted_at ctx in
  match struct_spelling ctx.unit ~merged ~promoted ~local id with
  | As_declared -> Base.Cpp_name.unqualified (declared_name ctx Type id)
  | Eponymous_record_name | Capitalized ->
    Base.Cpp_name.unqualified (struct_declaration_name ctx.unit ~merged ~promoted ~local id)

let enum_definition_name ctx r =
  match r with GlobRef.IndRef _ -> inductive_type_name ctx r | _ -> global_name ctx Type r

let next (entered : Cpp_resolution.entered) (c : render_ctx) =
  let c =
    match entered with
    | Signature _ | Inductive_struct _ -> c
    | In_struct -> {c with in_struct = true}
    | In_template -> {c with in_template = true}
    | Function {defines; scope; _} ->
      let out_of_line ol_scope =
        {Cpp_state.Out_of_line.scope = ol_scope; file_scope_aliases = header_file_scope_aliases ()}
      in
      {c with scope = (if defines && not c.in_struct then Option.map out_of_line scope else None)}
  in
  {c with frame = entered :: c.frame}

let enter_from c (entered : Cpp_resolution.entered) k =
  k (next entered c)

let rec entering_from c l k =
  match l with [] -> k c | entered :: rest -> enter_from c entered (fun c' -> entering_from c' rest k)

let rec at_frame c (frame : Cpp_resolution.frame) k =
  match frame with [] -> k c | entered :: outer -> at_frame c outer (fun c -> enter_from c entered k)

(* The name the inductive type [x] is written under as a value: the
   struct a constructor's value is built through. *)
let inductive_value_name ctx v x =
  let ns_name, needs_ns = inductive_name ctx x in
  let type_name = global_name ctx Type x in
  let force = Base.Common.get_force_cross_file_qualification () in
  (* Check eponymous record FIRST because they can also be local *)
  if is_eponymous_record_cached ctx.unit.modules x then Base.Cpp_name.unqualified (Base.Common.pp_type_name_capitalized x)
  else if promoted_at ctx x then
    dedup_tail (if force then capitalize_base type_name else capitalize_initial type_name)
  else if Base.Cpp_name.is_qualified type_name then
    let cap = if force then capitalize_member ctx x type_name else type_name in
    if merged_at ctx x then
      let allow_bare =
        let ref_base = base_mp (modpath_of_r x) in
        List.exists (ModPath.equal ref_base) (visible_mps v)
      in
      dedup_tail ~allow_bare cap
    else cap
  else if needs_ns then
    if merged_at ctx x then
      (* Merged non-local inductive: use capitalized name directly *)
      List.fold_right Base.Cpp_name.within (global_scopes_for ctx.unit x ns_name) ns_name
    else (* Unmerged non-local inductive: Wrapper::inner *)
      Base.Cpp_name.inside ns_name (fun s -> Base.Cpp_name.Class s) type_name
  else if force then capitalize_member ctx x type_name
  else (* Local inductive: use original name directly *)
    type_name

let inductive_value ctx x = named ctx (Inductive_value x)

(** The struct a value of the type [r] is built through, named at the
    position [ctx]. *)
let built_struct ctx r = named ctx (Built_struct r)

(** The enum an enumerator of the inductive [r] is named through at the
    position [ctx], at the site given. *)
let enumerator_qualifier ctx site r = named ctx (Enumerator_qualifier (site, r))

(** Whether the concept of the type class [r] is held back at the
    position [ctx] ({!Cpp_resolution.Held_back_concept}). *)
let held_back_concept ctx r = holds ctx (Held_back_concept r)

(** Whether a function body reads the variable [r]
    ({!Cpp_resolution.Read_by_a_function}), at the position [ctx]. *)
let read_by_a_function ctx r = holds ctx (Read_by_a_function r)

(** The name the type [r] is defined under at the position [ctx], declared
    as [definition] says. *)
let definition_name ctx definition r = named ctx (Definition (definition, r))

(** The struct a member of the inductive type [r] is named through at the
    position [ctx]. *)
let inductive_scope ctx r = named ctx (Inductive_scope r)

let unqualified_head head : Cpp_resolution.head = {outer = []; head; typename = false; templated = false}

(* The head of the type [Core.Type.Global_app (r, _, _)] that no custom mapping inlines. *)
let rec live_glob_head ctx r : Cpp_resolution.head =
  match r with
  (* Under cross-file qualification (separate extraction), an inductive
     spelled bare where it was lowered (in its own module) is the same type
     as the one its namespace qualifies: written where it is not local, it
     is qualified as that one is, with its file's namespace. *)
  | GlobRef.IndRef _
    when Base.Common.get_force_cross_file_qualification ()
         && snd (inductive_name ctx r)
         && (not (is_record_inductive r))
         && not (is_enum_inductive r) ->
    live_inductive_head ctx r
  | _ -> live_bare_glob_head ctx r

and live_bare_glob_head ctx r : Cpp_resolution.head =
  let bare = inductive_type_name ctx r in
  let enclosing = struct_scopes_for ctx r bare @ global_scopes_for ctx.unit r bare in
  (* The wrapper qualifier is the last resort: the two qualifiers above say
     where the name lives whenever they say anything, and stacking this one
     on top of them spells the same struct twice. *)
  let name = if enclosing = [] then wrapper_qualified_type_name ctx r bare else bare in
  {outer = enclosing; head = name; typename = needs_typename ctx name; templated = needs_template_keyword ctx name}

(* The head of the inductive type [Tnamespace (r, Core.Type.Global_app (r, _, _))].

   DESIGN: Namespace-qualified types for inductive types. Rocq's
   inductives live in wrapper structs (e.g., type 'list' in struct 'List').
   Local inductives don't need namespace wrapping; non-local ones get the
   prefix. EXCEPTION: Eponymous records are merged into the module struct,
   so we use just the capitalized name without namespace qualification
   (CHT, not CHT::cHT). *)
and live_inductive_head ctx r : Cpp_resolution.head =
  let name, needs_ns = inductive_name ctx r in
  let class_ s = Base.Cpp_name.Class s in
  let type_name = global_name ctx Type r in
  (* Check eponymous record FIRST because they can also be local *)
  if is_eponymous_record_cached ctx.unit.modules r then
    let cap_name = Base.Common.pp_type_name_capitalized r in
    if Base.Common.get_force_cross_file_qualification () && not (local_at ctx r)
    then unqualified_head (Base.Cpp_name.name [class_ cap_name] cap_name)
    else unqualified_head (Base.Cpp_name.unqualified cap_name)
  else if is_enum_cached ctx.unit r then
    (* Enum types at global scope need no struct qualification. Enums inside
       structs (e.g., Comparison::cmp) need it. *)
    let head = enum_name type_name r in
    let qualifier =
      if is_global_scope_enum_cached ctx.unit.modules r then global_scopes_for ctx.unit r head
      else struct_scopes_for ctx r type_name
    in
    {(unqualified_head head) with outer = qualifier}
  else if Base.Cpp_name.is_qualified type_name then
    let cap =
      if Base.Common.get_force_cross_file_qualification () then capitalize_member ctx r type_name else type_name
    in
    let cap =
      if merged_at ctx r then dedup_tail ~allow_bare:(Base.Table.modular () && not needs_ns) cap
      else cap
    in
    (* The qualified name is relative to the enclosing module struct, so
       out-of-line definitions -- whose return type precedes the qualified
       function name, and so sits outside that struct's scope -- need the
       struct prefix in front of it. *)
    { outer = struct_scopes_for ctx r cap;
      head = cap;
      typename = needs_typename ctx cap;
      templated = ctx.in_template }
  else if merged_at ctx r && not (local_at ctx r) then
    (* A local inductive is a sibling member of the enclosing module struct,
       so it is in scope under its own name; the merged-wrapper spelling
       ([Opt] for [opt]) names nothing there. *)
    let cap = capitalize_initial type_name in
    if needs_ns && Base.Table.modular () then unqualified_head (Base.Cpp_name.inside cap class_ cap)
    else
      (* A file whose declarations were folded into a struct keeps its
         inductives there too, so the struct is their scope -- the same
         qualifier a call into that file already gets. *)
      let qualified =
        if Cpp_state.is_nested_struct_ref ctx.unit r then wrapper_qualify ctx.unit.modules r cap else cap
      in
      if not (Base.Cpp_name.equal qualified cap) then unqualified_head qualified
      else {(unqualified_head cap) with outer = global_scopes_for ctx.unit r cap}
  else if needs_ns then unqualified_head (Base.Cpp_name.inside name class_ type_name)
  else
    (* A local inductive is spelled as {!inductive_name} spells it, which is
       capitalised under cross-file qualification ([F_] for [f_], separate
       extraction), as its struct is declared and its other uses name it. *)
    let n = if local_at ctx r then name else type_name in
    {(unqualified_head n) with outer = global_scopes_for ctx.unit r n}

(* {!type_head} as the resolver writes it at [c]. *)
let live_type_head c (form : Cpp_resolution.head_form) r =
  match form with Glob_head -> live_glob_head c r | Inductive_head -> live_inductive_head c r

let rec live_name c (key : Cpp_resolution.key) =
  let ctx = {c with names = Naming_live live_namers} in
  let v = visible_at c key in
  match key with
  | Module mp -> Base.Common.resolve_module_in v mp
  | Module_declared mp -> Base.Cpp_name.unqualified (module_declared_name mp)
  | Module_in_expression mp -> (
    (* The wrapper's name in front of the module's, unless already there.
       Only a bystander: the wrapper nests it under its own name, so that
       name is what needs re-rooting; a flattened child has no struct to
       name, and an ordinary wrapper's children are spelled right already.
       Whether an argument needs [typename] is decided on the module's own
       name ({!Cpp_resolution.Module}): a bystander's struct is a concrete
       one, never dependent. *)
    let n = Base.Common.resolve_module_in v mp in
    match Core_plan.Module_plan.wrapper c.unit.modules mp with
    | Some (struct_name, Core_plan.Module_plan.Bystander)
      when not (String.starts_with ~prefix:(struct_name ^ "::") (Base.Cpp_name.to_string n)) ->
      Base.Cpp_name.within (Base.Cpp_name.Class struct_name) n
    | _ -> n )
  | Global (k, r) -> live_global_name ctx k r
  | Unmapped (k, r) -> Base.Common.resolve_ref_name v k r
  | Inductive_value r -> inductive_value_name ctx v r
  | Short (k, r) -> Base.Cpp_name.unqualified (Base.Common.pp_global_name k r)
  | Class_concept r -> live_concept_name c.unit.modules v r
  | Modtype_concept mp -> modtype_concept_ref ctx v mp
  | Modtype_concept_declared mp -> Base.Cpp_name.unqualified (modtype_concept_name c.unit.modules mp)
  | Definition (Enum_definition, r) -> enum_definition_name ctx r
  | Definition (Struct_definition, r) -> struct_definition_name ctx r
  | Definition (Alias_definition, r) -> live_global_name ctx Type r
  | Custom_text r -> live_custom_text r
  | Inline_custom r -> (
    match live_inline_custom_text r with
    | Some text -> Base.Cpp_name.foreign text
    | None -> CErrors.anomaly Pp.(str "Crane: " ++ GlobRef.print r ++ str " has no inline custom mapping."))
  | Inductive_scope r -> fst (inductive_name ctx r)
  | Built_struct r -> (
    match r with GlobRef.IndRef _ when is_eponymous_record_cached c.unit.modules r -> inductive_value ctx r
      | _ -> global_name ctx Type r )
  | Enumerator_qualifier (site, r) ->
    let n =
      match site with
      | Enumerator_value -> enum_name_at ctx (global_name ctx Type r) r
      | Case_label -> (type_head ctx Glob_head r).head
    in
    List.fold_right Base.Cpp_name.within (global_scopes_for c.unit r n) n
  | Type_head _ | Value_reference _ | Value_access _ | Read_by_a_function _ | Held_back_concept _
  | Out_of_line_scope _ ->
    CErrors.anomaly Pp.(str "Crane: " ++ Cpp_resolution.pp_key key ++ str " is not a name.")

(* The resolver's namers, which the naming functions shared with the printer
   call at its position. *)
and live_namers =
  { key = (fun c key -> live_name c key);
    global = live_global_name;
    inline = live_inline_custom_text;
    head = (fun c form r -> live_type_head {c with names = Naming_live live_namers} form r);
    value = (fun c key -> live_value c key) }

(** What [key] resolves to at the position [c], as the resolver resolves
    it: a type's head for a {!Cpp_resolution.Type_head}, the text for a
    {!Cpp_resolution.Inline_custom}, a reference for a
    {!Cpp_resolution.Value_reference}, an access for a
    {!Cpp_resolution.Value_access}, a truth value for a
    {!Cpp_resolution.Read_by_a_function} or a
    {!Cpp_resolution.Held_back_concept}, a name for anything else. *)
and live_value c (key : Cpp_resolution.key) : Cpp_resolution.value =
  match key with
  | Type_head (form, r) -> Head (live_namers.head c form r)
  | Inline_custom r -> Inline (live_inline_custom_text r)
  | Value_reference r -> Reference (live_value_reference {c with names = Naming_live live_namers} r)
  | Value_access r -> Access (live_access c.unit r)
  | Read_by_a_function r -> Holds (Cpp_state.read_by_a_function r)
  | Held_back_concept r -> Holds (class_concept_held_back c r)
  | Out_of_line_scope r -> Scope (Core_plan.Scope_plan.of_declaration c.unit.modules c.unit.scopes r)
  | _ -> Name (live_name c key)

let () =
  live_name_for_checks := live_name;
  live_head_for_checks := live_namers.head;
  live_value_for_checks := live_value
