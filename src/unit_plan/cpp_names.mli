(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** This module turns Rocq [GlobRef.t]s and inductive references into their
   C++ names and qualified paths. It provides string and [Pp.t] renderings of
   globals, field names, and inductive/enum type names, together with the
   namespace and struct qualification needed to reference them from a given
   context. Cached predicates over the name-resolution cache ([with_cache],
   [*_cached]) keep repeated lookups cheap.

   It sits between the C++ printer and name resolution: every name the
   printer writes is asked of a position ({!Cpp_state.render_ctx}), and is
   read off the table {!Cpp_resolution} filled for the declaration being
   written before it was printed.  The functions named [live_*] are the
   resolver's own answers, which fill that table and, under
   [CRANE_CHECK_IR], check what is printed against it. *)

(** {2 Names of globals} *)

(** The text [r] is written as at the position [c], where it has an inline
    custom mapping: as resolved for the declaration being written
    ({!Cpp_resolution.Inline_custom}, asked of every global it names, so a
    global it was not asked of is an anomaly in every mode); at the
    resolver's position, as the resolver reads it.  Under [CRANE_CHECK_IR]
    the resolved answer is compared with the mapping. *)
val inline_custom_text : Cpp_state.render_ctx -> Names.GlobRef.t -> string option

(** The custom texts writing [globals] may write. *)
val custom_texts_named : Names.GlobRef.t list -> Cpp_resolution.key list

(** Whether each of [globals] is written as an inline custom text: one
    question for each, inline or not. *)
val inline_customs_named : Names.GlobRef.t list -> Cpp_resolution.key list

(** The name of a global at the position: the replacement text of an inline
    custom mapping, otherwise as resolution settles it there. *)
val global_name : Cpp_state.render_ctx -> Base.Common.kind -> Names.GlobRef.t -> Base.Cpp_name.t

(** The name a global is declared under, wherever it is declared: the
    replacement text of an inline custom mapping, otherwise its own short
    name. *)
val declared_name : Cpp_state.render_ctx -> Base.Common.kind -> Names.GlobRef.t -> string

(** The short name of the global at the position, as resolved there
    ({!Cpp_resolution.Short}): its name in its own scope, unqualified. *)
val short_name : Cpp_state.render_ctx -> Base.Common.kind -> Names.GlobRef.t -> string

(** {!declared_name}, read to compare it with another name rather than to
    write it. *)
val declared_spelling : Base.Common.kind -> Names.GlobRef.t -> string

(** The name of the struct wrapping the global at namespace scope, its
    declared name spelled by the function given: an inductive's wrapper is
    named after the inductive, capitalised; anything else as itself. *)
val wrapper_name_from : (Base.Common.kind -> Names.GlobRef.t -> string) -> Names.GlobRef.t -> string

(** {!wrapper_name_from} of {!declared_spelling}: the wrapper's name read to
    compare it with another rather than to write it. *)
val wrapper_spelling : Names.GlobRef.t -> string

(** {!global_name} as text. *)
val str_global : Cpp_state.render_ctx -> Base.Common.kind -> Names.GlobRef.t -> string

(** {!global_name} as a document. *)
val pp_global : Cpp_state.render_ctx -> Base.Common.kind -> Names.GlobRef.t -> Pp.t

(** The name a typeclass concept is declared and referenced under at the
    position: its short name, since a concept may only appear at namespace
    scope and so carries no struct qualifier; a use in another file names
    that file's namespace. *)
val concept_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** {!concept_name} as text. *)
val concept_name_of_ref : Cpp_state.render_ctx -> Names.GlobRef.t -> string

(** {!concept_name_of_ref} as a [Pp.t]. *)
val pp_concept_name_of_ref : Cpp_state.render_ctx -> Names.GlobRef.t -> Pp.t

(** {2 Module names} *)

(** The name of the struct the module resolution names [name] is written
    as: escaped where it is reserved. *)
val module_struct_name_of : Base.Cpp_name.t -> Pp.t

(** The name the struct the module [mp] is written as, or the alias
    standing for it, is declared under: the module's, escaped where it is
    reserved ({!Cpp_resolution.Module_declared}). *)
val module_declared_name : Names.ModPath.t -> string

(** The module whose body [mp] has, through aliases and functor
    applications: [P] for [R := P D]; a child of an application is the
    functor body's child. *)
val functor_app_body : Context.t -> Names.ModPath.t -> Names.ModPath.t

(** {2 Inductive references} *)

(** Whether the inductive is promoted at the position: promoted by the
    unit's plan, and not demoted by a frame around the body of the module
    whose element is being written. *)
val promoted_at : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** Whether the inductive's namespace wrapper is merged with it at the
    position: it is promoted there, or no declaration was queued against
    its wrapper. *)
val merged_at : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** {2 Name predicates and inductive/enum naming} *)

(** Whether the inductive is a record. *)
val is_record_inductive : Names.GlobRef.t -> bool

(** Whether the inductive is spelled bare at the position: the body of the
    module whose element is being written spells it bare, as planned. *)
val local_at : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** The name with its final component capitalized. *)
val capitalize_base : Base.Cpp_name.t -> Base.Cpp_name.t

(** [String.capitalize_ascii] of the name's text: the first character of its
    outermost qualifier, or of its base when it has none. *)
val capitalize_initial : Base.Cpp_name.t -> Base.Cpp_name.t

(** An inductive's name, and whether it is a non-local inductive's, which
    is capitalized and stands for the inductive's namespace wrapper. *)
val inductive_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t * bool

(** Whether an enum name collides with its parent's name. *)
val enum_name_collides_with_parent : Names.GlobRef.t -> bool

(** Capitalize an enum's (unqualified) declared name for the given global. *)
val capitalize_enum_name : string -> Names.GlobRef.t -> string

(** An enum's name, its final component capitalized unless that collides
    with its parent module's struct name. *)
val enum_name : Base.Cpp_name.t -> Names.GlobRef.t -> Base.Cpp_name.t

(** {!enum_name}, the enum's short name read at the position as resolved
    there. *)
val enum_name_at : Cpp_state.render_ctx -> Base.Cpp_name.t -> Names.GlobRef.t -> Base.Cpp_name.t

(** The name of a promoted inductive, which is its module's struct, from its
    resolved name. *)
val promoted_name : Base.Cpp_name.t -> Base.Cpp_name.t

(** The name without a trailing [A::A] qualifier repeating its final
    component; [allow_bare] also collapses an unqualified-but-for-it [A::A]
    to [A]. *)
val dedup_tail : ?allow_bare:bool -> Base.Cpp_name.t -> Base.Cpp_name.t

(** The C++ type name of an inductive. *)
val inductive_type_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** How an inductive's struct is spelled where it is declared. *)
type struct_spelling =
  | Eponymous_record_name  (** Its module's struct's name, capitalised. *)
  | Capitalized  (** Its own name, capitalised. *)
  | As_declared  (** Its own name. *)

(** The spelling of an inductive's struct at its declaration, [local] where
    the declaration is rendered among the inductives local to it; [merged]
    says whether its namespace wrapper is merged with it, as a reference
    sees it ({!merged_at}), and [promoted] whether it is promoted where it
    is declared; in the unit of context given. *)
val struct_spelling :
  Context.t ->
  merged:(Names.GlobRef.t -> bool) ->
  promoted:(Names.GlobRef.t -> bool) ->
  local:bool ->
  Names.GlobRef.t ->
  struct_spelling

(** An enum's name where it is declared ({!inductive_type_name} there). *)
val enum_declaration_name : Names.GlobRef.t -> string

(** {!struct_spelling} as a string. *)
val struct_declaration_name :
  Context.t ->
  merged:(Names.GlobRef.t -> bool) ->
  promoted:(Names.GlobRef.t -> bool) ->
  local:bool ->
  Names.GlobRef.t ->
  string

(** The [typename] prefix the name needs at the position [ctx]: where it
    is qualified inside a class template. *)
val typename_prefix_for : Cpp_state.render_ctx -> Base.Cpp_name.t -> Pp.t

(** Whether template arguments after the qualified name [n] need the
    [template] disambiguator at the position [ctx]: inside a class template,
    or where a qualifier of [n] is dependent wherever it is written. *)
val needs_template_keyword : Cpp_state.render_ctx -> Base.Cpp_name.t -> bool

(** {2 Struct and namespace qualification} *)

(** The struct qualifiers needed in front of a global's type name, written
    otherwise as given, at the position the render context says: outside a
    struct's body, in the out-of-line definition of one of its members. *)
val struct_scopes_for : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t -> Base.Cpp_name.scope list

(** The global-scope qualifier needed in front of an inductive's type name,
    written otherwise as given, where a nested struct of the unit given
    shadows it. *)
val global_scopes_for : Context.t -> Names.GlobRef.t -> Base.Cpp_name.t -> Base.Cpp_name.scope list

(** {!Cpp_state.wrapper_qualify}. *)
val wrapper_qualify : Core_plan.Module_plan.layout -> Names.GlobRef.t -> Base.Cpp_name.t -> Base.Cpp_name.t

(** The name a type is written under from outside the wrapper struct that owns
    it; the name unchanged while that struct's own body is being printed, as
    the render context says. *)
val wrapper_qualified_type_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t -> Base.Cpp_name.t

(** Whether the global must be referenced with a global-scope qualifier at
    the position [ctx]: from the out-of-line definition of a member of a
    struct that does not enclose it. *)
val needs_global_qualifier : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** How the constant or constructor is written as a value at the position
    given ({!Cpp_resolution.Value_reference}). *)
val value_reference : Cpp_state.render_ctx -> Names.GlobRef.t -> Cpp_resolution.reference

(** How a value naming the global reads it at the position given
    ({!Cpp_resolution.Value_access}). *)
val access : Cpp_state.render_ctx -> Names.GlobRef.t -> Cpp_resolution.access

(** The struct a definition of the declaration written outside every struct
    body at the position is a member of, as its plan's scope names it
    ({!Cpp_resolution.Out_of_line_scope}): what entering the function's
    {!Cpp_resolution.Function} frame carries. *)
val out_of_line_scope : Cpp_state.render_ctx -> Names.GlobRef.t -> Core_plan.Scope_plan.scope option

(** The struct a value of the type is built through, named at the position
    given ({!Cpp_resolution.Built_struct}). *)
val built_struct : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** The enum an enumerator of the inductive is named through at the position
    given, at the site given ({!Cpp_resolution.Enumerator_qualifier}). *)
val enumerator_qualifier :
  Cpp_state.render_ctx -> Cpp_resolution.enumerator_site -> Names.GlobRef.t -> Base.Cpp_name.t

(** Whether the concept of the type class is held back at the position
    given ({!Cpp_resolution.Held_back_concept}). *)
val held_back_concept : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** Whether a function body reads the variable, as resolved at the position
    given ({!Cpp_resolution.Read_by_a_function}). *)
val read_by_a_function : Cpp_state.render_ctx -> Names.GlobRef.t -> bool

(** {2 Name-resolution cache and cached predicates} *)

(** Run a resolver against the name-resolution cache the unit's context
    holds, falling back otherwise. *)
val with_cache :
  Context.t ->
  (Core_plan.Name_resolution.t -> Names.GlobRef.t -> 'a) ->
  (Names.GlobRef.t -> 'a) -> Names.GlobRef.t -> 'a

(** Whether the global is an eponymous record, in the layout given. *)
val is_eponymous_record_cached : Core_plan.Module_plan.layout -> Names.GlobRef.t -> bool

(** Whether the global is a global-scope enum, in the layout given. *)
val is_global_scope_enum_cached : Core_plan.Module_plan.layout -> Names.GlobRef.t -> bool

(** How the unit classifies [r] ({!Core_plan.Name_resolution.classify});
    [External] before the unit is planned. *)
val classify_cached : Context.t -> Names.GlobRef.t -> Core_plan.Name_resolution.answer

(** Cached in the unit's context: whether the global is an enum. *)
val is_enum_cached : Context.t -> Names.GlobRef.t -> bool

(** Cached in the unit's context: whether the global is a record. *)
val is_record_cached : Context.t -> Names.GlobRef.t -> bool

(** {2 Method receivers} *)

(** The position of the [this] argument for a method global, if any. *)
val lookup_method_this_pos : Names.GlobRef.t -> int option

(** [method_type_args d n tys] -- of the type arguments [tys] a reference to
    the method [n] was instantiated at, the ones a call must write: the
    receiver's struct carries its own parameters, and the parameters the
    method's plan drops are not in its signature at all.  The dictionaries
    lead [tys], as they lead the method's head, and are all written. *)
val method_type_args : Core_plan.Callable_abi.decided -> Names.GlobRef.t -> 'a list -> 'a list

(** Sets of identifiers ([Names.variable]). *)
module IdSet : Set.S with type elt = Names.variable

(** {2 What a declaration not yet printed names} *)

(** The module whose element is being written at the position: what the
    plan reads off something written there is keyed by it. *)
val module_written : Cpp_state.render_ctx -> Names.ModPath.t

(** Where the concepts of the module types [mp] declares are declared, if a
    functor declares them: [mp] is the functor's body, an application of it
    or an alias of the application ({!Cpp_state.functor_concept_scopes}). *)
val functor_concept_scope : Names.ModPath.t -> Core_plan.Module_plan.concept_scope option

(** The arguments, after the constrained module, of the concept of the module
    type [kn]: the parameters of the functor declaring it, if [kn] is in its
    body, or the arguments of the application [kn] is reached through. *)
val concept_extra_args : Names.ModPath.t -> Names.ModPath.t list

(** The C++ identifier of the concept the module type at [mp] becomes, at
    its declaration and at every reference: named after the functor whose
    body declares it, where one does ({!functor_concept_scope}); qualified
    with its module where another concept shares its name
    ({!Core_plan.Module_plan.modtype_concept_name}); and otherwise its label
    ({!Core_plan.Structure.concept_name_of_label}).  Every site naming a
    module-type concept goes through this, so no two can disagree.  The
    names are planned in [layout]. *)
val modtype_concept_name : Core_plan.Module_plan.layout -> Names.ModPath.t -> string

(** The file whose namespace a name, written for [key] in the unit of the
    files [unit_files], reaches into: what resolving it notes
    ({!Base.Common.check_written_files}).  A module-type concept a functor's body
    declares is named at file scope, unqualified. *)
val file_named_by_key : unit_files:Names.ModPath.t list -> Cpp_resolution.key -> Names.ModPath.t option

(** The name the struct of the inductive is defined under at the position:
    {!struct_spelling}, read there. *)
val struct_definition_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** The name the scoped enum of the inductive is defined under at the
    position ({!inductive_type_name} there). *)
val enum_definition_name : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** The name the inductive type is written under as a value: the struct a
    constructor's value is built through, at the position. *)
val inductive_value : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** The name the type is defined under at the position, declared as the
    definition says, as resolved there ({!Cpp_resolution.Definition}). *)
val definition_name : Cpp_state.render_ctx -> Cpp_resolution.definition -> Names.GlobRef.t -> Base.Cpp_name.t

(** The struct a member of the inductive type is named through at the
    position, as resolved there ({!Cpp_resolution.Inductive_scope}). *)
val inductive_scope : Cpp_state.render_ctx -> Names.GlobRef.t -> Base.Cpp_name.t

(** How the global is written as a type's head in the form given at the
    position, as resolved there ({!Cpp_resolution.Type_head}); under
    [CRANE_CHECK_IR], as the resolver writes it there. *)
val type_head : Cpp_state.render_ctx -> Cpp_resolution.head_form -> Names.GlobRef.t -> Cpp_resolution.head

(** [checked c key n] is [n], the name the resolution pass gave [key];
    under [CRANE_CHECK_IR], the name the resolver gives it at [c], where it
    is printed ({!live_name}), must be the same. *)
val checked : Cpp_state.render_ctx -> Cpp_resolution.key -> Base.Cpp_name.t -> Base.Cpp_name.t

(** An anomaly: [key] was printed before it was resolved. *)
val unresolved : Cpp_resolution.key -> 'a

(** [name_from c names frame key] is the name [names] gives [key] at
    [frame], {!checked} at [c].  A table not yet resolved, or one that was
    but not for this, is an anomaly. *)
val name_from :
  Cpp_state.render_ctx -> Cpp_resolution.table -> Cpp_resolution.frame -> Cpp_resolution.key -> Base.Cpp_name.t

(** [next entered c] is the position [c] is after entering the scope
    [entered] inside it: a function of the two. *)
val next : Cpp_resolution.entered -> Cpp_state.render_ctx -> Cpp_state.render_ctx

(** [enter_from c entered k] is [k] of the position after entering the
    scope [entered] from [c] ({!next}), what is visible there included. *)
val enter_from : Cpp_state.render_ctx -> Cpp_resolution.entered -> (Cpp_state.render_ctx -> 'a) -> 'a

(** [entering_from c l k] is [k] of the position after entering each scope
    of [l] from [c], in order ({!enter_from}). *)
val entering_from : Cpp_state.render_ctx -> Cpp_resolution.entered list -> (Cpp_state.render_ctx -> 'a) -> 'a

(** What is visible at the position [c] ({!Cpp_state.render_ctx.visibility}),
    where [what] happens; an anomaly where nothing planned it. *)
val visibility_at : Cpp_state.render_ctx -> Pp.t -> Base.Common.visibility

(** [at_frame c frame k] is [k] of the position after entering each scope
    of [frame] from [c], outermost first ({!enter_from}): how resolving what
    a declaration names at a frame enters it. *)
val at_frame : Cpp_state.render_ctx -> Cpp_resolution.frame -> (Cpp_state.render_ctx -> 'a) -> 'a

(** [key] named at the position [c], from what is visible there
    ({!Cpp_state.render_ctx.visibility}), whatever declaration is being
    written: what {!Cpp_resolution.resolve} is given, at each frame, and
    what a printed name is checked against.  A position nothing planned the
    visibility of is an anomaly. *)
val live_name : Cpp_state.render_ctx -> Cpp_resolution.key -> Base.Cpp_name.t

(** What [key] resolves to at the position [c], as the resolver resolves it
    ({!live_name} for a name; a head, an inline custom text, a reference, an
    access or a truth value for the keys that are not names): what
    {!Cpp_resolution.resolve} is given. *)
val live_value : Cpp_state.render_ctx -> Cpp_resolution.key -> Cpp_resolution.value
