(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The mutable, per-extraction state and registries shared by the C++
   printing modules ({!Emit.Files}, {!Emit.Print}, {!Emit.Entities}, {!Cpp_names},
   {!Emit.Leaf_plan}), which print the finished CppIR program.  It defines the
   position type every writer is handed ({!render_ctx}), and owns the method
   and name-resolution registries, the [std::]-namespace name configuration
   ({!std_names}), eponymous-record tracking, and the wrapper, nested-struct
   and concept-placement tables.  Much of the surface is mutable global state
   (refs and hashtables) that {!reset_cpp_state} empties between extractions;
   it lives here so the other [cpp_*] modules can share it without depending
   on each other.  The facts a unit's plan decides -- the accessors, the
   unmerged wrappers, the nested struct names -- are not here: they are
   fields of the unit's context ({!Context.t}), which the queries
   below are handed. *)

(** {2 Owned cells}

    A cell made by one of these is emptied by {!reset_cpp_state}, enrolled where
    it is defined.  [census] reports the size to {!Base.Table.census}. *)

(** [owned_table name] is a fresh hash table emptied on reset, reported to
    the census under [name] unless [~census:false]. *)
val owned_table : ?census:bool -> string -> ('a, 'b) Hashtbl.t

(** [owned_list name] is a fresh list ref emptied on reset; [census] as for
    {!owned_table}. *)
val owned_list : ?census:bool -> string -> 'a list ref

(** [owned_ref init] is a ref restored to [init] on reset; it holds one
    value, so it is not censused. *)
val owned_ref : 'a -> 'a ref

(** {2 Method registry} *)

(** The unit's method registry, built once per extraction pass by scanning
    the [Core.Program.t]; read through {!get_method_registry}. *)
val method_registry : Core_plan.Method_registry.t option ref

(** Pre-built registry from the full [Core.Program.t], used in separate extraction
    so cross-module method calls are recognised. [None] when unset; cleared by
    [reset_cpp_state]. *)
val global_method_registry : Core_plan.Method_registry.t option ref

(** Set [global_method_registry] to [Some] the given registry. *)
val set_global_method_registry : Core_plan.Method_registry.t -> unit

(** Reset [global_method_registry] to [None]. *)
val clear_global_method_registry : unit -> unit

(** Return the contents of [method_registry].
    @raise CErrors.Anomaly if the registry has not been initialized. *)
val get_method_registry : unit -> Core_plan.Method_registry.t

(** Print a type variable by its name. *)
val pp_tvar : Names.variable -> Pp.t

(** Print type variables as a boxed tuple, followed by a space when the list is
    non-empty. *)
val pp_parameters : Names.variable list -> Pp.t

(** Print already-rendered parameter strings as a boxed tuple, followed by a
    space when the list is non-empty. *)
val pp_string_parameters : string list -> Pp.t

(** Reserved C++ keywords that identifiers must avoid. *)
val keywords : Names.Id.Set.t

(** C and POSIX library functions, refused only to a declaration that reaches
    global scope: there a Crane name of another kind -- a type alias, a
    variable, a struct -- redefines the library's rather than overloading it.
    Inside a namespace or struct they are ordinary names. *)
val c_library_globals : Names.Id.Set.t

(** {2 Output modules} *)

(** The module paths that produce output files in separate extraction.
    Empty means every module does. *)
val valid_output_modules : (Names.ModPath.t, unit) Hashtbl.t

(** Replace the contents of [valid_output_modules] with the given module paths;
    afterwards only those modules yield [#include] lines from [pp_open]. *)
val set_valid_output_modules : Names.ModPath.t list -> unit

(** Empty [valid_output_modules], re-enabling [#include] emission for every
    module. *)
val clear_valid_output_modules : unit -> unit

(** {2 Wrappers} *)

(** {2 Preamble} *)

(** [#include "m.h"] for the module, followed by a newline; nothing if
    {!valid_output_modules} is non-empty and does not contain it. *)
val pp_open : Names.ModPath.t -> Pp.t

(** The text as C++ line comments, one per line. *)
val pp_comment : string -> Pp.t

(** Print an optional header comment followed by a blank line; empty for
    [None]. *)
val pp_header_comment : string option -> Pp.t

(** Append a newline to the document unless it is empty. *)
val then_nl : Pp.t -> Pp.t

(** Build the preamble of an implementation or a header file: the optional
    header comment followed by one [pp_open] line per used module. The first
    and last arguments are ignored. *)
val preamble : 'a -> string option -> Names.ModPath.t list -> 'b -> Pp.t

(** {2 Render context} *)

(** Where a synthesised template is declared: inside the struct of a
    module, as its members are written, or at namespace scope, beneath the
    unit's files, innermost last -- the files as the module whose element
    first spelled it sees them. *)
type declared_in = In_struct_of of Names.ModPath.t | At_namespace_scope of Names.ModPath.t list

(** A parameter of a holder ({!ctor_alias}), as its body writes it: a
    captured variable written applied to the alias's own argument, a type
    constructor ([template <typename> class F0]); one written bare, or a
    class instance the body reads a type out of, a type ([typename P1]). *)
type holder_parameter = Constructor_parameter of Names.Id.t | Type_parameter of Names.Id.t

(** What a holder is applied to where it is written, the argument for each
    of its parameters in order: a type variable of the enclosing declaration
    its body captures, by index (and the name it is written by, where it
    carries one), or a class instance its body reads a type out of. *)
type holder_argument = Captured_variable of int * Names.Id.t option | Captured_instance of Names.Id.t

(** A template synthesised for a type constructor with no template name of
    its own, where it is spelled as a template template argument
    ([Emit.Leaf_plan.ctor_alias_at]). *)
type ctor_alias = {
  base : string;  (** What its name is made from. *)
  holder : holder_parameter list option;
      (** A holder's parameters, in order, where it is one; none where it is
          a plain alias. *)
  declared : declared_in;  (** Where it is declared ([Emit.Leaf_plan.ctor_alias_declared]). *)
  body : string;
      (** The type it abbreviates, as written where it is declared, with the
          sentinel where the template's own parameter goes. *)
  type_ : Cpp_ir.Resolved.Type.t;  (** That type. *)
  vars : Names.Id.t list;  (** The names of the variables it names by index. *)
  uses : tyctor_use list;
      (** How its body writes the type constructors in it, decided where the
          body was planned: what printing its declaration reads. *)
}

(** How a type constructor written as a template template argument is
    written, decided where it is planned ([Emit.Leaf_plan.ctor_alias_at]). *)
and tyctor_use = {
  constructor : Cpp_ir.Resolved.Type.t;
      (** The constructor: the type with its arguments stripped
          ([Emit.Print.tyctor_constructor]). *)
  vars : Names.Id.t list;  (** The names of the type variables it names by index. *)
  alias : (ctor_alias * holder_argument list) option;
      (** The template synthesised for it, with the arguments a holder is
          applied to, if it has no template name of its own. *)
}

(** The out-of-line definition being written: the scope it is a member
    of, as planned, which a name written outside that struct's body is
    qualified by; and the promoted type variables whose alias the header
    declares at file scope ({!header_file_scope}), which such a variable
    written in it means instead of a member of that struct. *)
module Out_of_line : sig
  type t = {
    scope : Core_plan.Scope_plan.scope;  (** The scope it is a member of. *)
    file_scope_aliases : Names.Id.Set.t;
        (** The promoted type variables whose alias the header declares at
            file scope. *)
  }
end

(** A concept a frame is holding back until after the struct it was written
    in, identified by whatever declares it. *)
type held_concept =
  | Modtype of Names.ModPath.t  (** a module type's concept *)
  | Class of Names.GlobRef.t  (** a type class's concept *)

(** Where the header declares one of a module's concepts.  No concept can
    be declared inside a struct, so a module nested in one declares its
    concepts at file scope.  Otherwise a concept goes ahead of the module's
    struct, whose body may constrain a functor with it, unless it names one
    of the struct's members, when it follows the struct.
    {ul {- [Ahead_of_struct]: ahead of the module's struct.}
        {- [After_struct]: after the struct, because it names a member.}
        {- [At_file_scope]: at file scope, because the module is nested in
           a struct.}} *)
type concept_placement = Ahead_of_struct | After_struct | At_file_scope

(** The concepts of a module's classes and module types, planned ahead of
    the files: where each is declared, and which the struct's body treats as
    not declared yet ({!concept_held_back}). *)
type concept_plan = {
  placements : (held_concept * concept_placement) list;
      (** The class concepts, then the module-type concepts, in declaration
          order. *)
  held_back : held_concept list;
      (** The concepts declared after the struct, which its body may not
          name. *)
}

(** A module's frame, as the render enters its body ({!Module_frame}): its
    eponymous inductive and record, the functions that become methods of
    it, whether its concepts collide with its struct, and the variables a
    promoted inductive's body is generated over. *)
type module_frame = {
  eponymous_type : Names.GlobRef.t option;
  eponymous_record : (Names.GlobRef.t * Core.Record.Field.t list * Core.Inductive.Packet.t) option;
  method_candidates : Core_plan.Method_registry.method_candidate list;
  concept_collision : bool;
  promoted : Names.Id.t list option;
}

(** What a file writes that places the templates it writes: a declaration,
    or the fields of the eponymous record merged into a module's struct,
    which no declaration holds. *)
type written = Written_declaration of Cpp_ir.Resolved.Decl.t | Written_fields of Names.GlobRef.t

(** What a file writes, in the module it is written in. *)
module Written : Hashtbl.S with type key = Names.ModPath.t * written

(** The synthesised templates each file writes, planned before either is
    rendered ([Emit.Files.plan_ctor_aliases]): each file's, in the order it first
    writes them, and those each declaration it writes writes, with how it
    writes its type constructors. *)
type ctor_alias_plan = {
  intf : ctor_alias list;
  impl : ctor_alias list;
  intf_writes : (ctor_alias list * tyctor_use list) Written.t;
  impl_writes : (ctor_alias list * tyctor_use list) Written.t;
}

(** What the C++ backend's passes decided about the unit, for the passes
    after them and the renders: a value each pass's result is added to,
    held beside the unit's context ({!Core_to_cpp.Lowering_state.unit_facts}) and
    on each position ({!render_ctx}). *)
type plans = {
  analysis : Core_plan.Structure.t option;
      (** What analysing the structure concluded ([Emit.Files.prepare_structure]). *)
  frames : module_frame Names.ModPath.Map.t;
      (** Each module's frame, as the walk that plans the unit's callables
          entered it ([Emit.Files.plan_callables]). *)
  concepts : concept_plan Names.ModPath.Map.t;
      (** Each module's concepts, planned by the same walk. *)
  ctor_aliases : ctor_alias_plan option;
      (** The synthesised templates each file writes; none until planned
          ([Emit.Files.plan_ctor_aliases]): a declaration rendered before then, for
          its text, or on its own, places none. *)
}

(** The plans of a unit no pass has planned yet. *)
val no_plans : plans

(** What the names written at a position are read off. *)
type naming =
  | No_names
      (** Nothing: naming anything here is an anomaly.  Every position
          starts so ({!file_start}). *)
  | Naming_live of live_namers
      (** The program, where the resolver names a key where it stands
          ({!Cpp_names.live_name}): the one position that names live, with
          the namers it hands the naming functions it shares with the
          printer, which name nothing live themselves. *)
  | Names_resolved of Cpp_resolution.table
      (** The names of what is being written, resolved before it is
          written: a leaf of the tree ({!Cpp_ast.unprinted.names}), or what
          planning spells, which it resolves first. *)

(** How the resolver names, at a position, a key, a global, and the inline
    custom text of a global, if it has one, writes a global type's head,
    and answers any key. *)
and live_namers = {
  key : render_ctx -> Cpp_resolution.key -> Base.Cpp_name.t;
  global : render_ctx -> Base.Common.kind -> Names.GlobRef.t -> Base.Cpp_name.t;
  inline : Names.GlobRef.t -> string option;
  head : render_ctx -> Cpp_resolution.head_form -> Names.GlobRef.t -> Cpp_resolution.head;
  value : render_ctx -> Cpp_resolution.key -> Cpp_resolution.value;
}

(** Where the type printer reads how a type constructor is written. *)
and tyctor_plan =
  | Unplanned  (** Nowhere: writing one here is an anomaly. *)
  | Deciding of tyctor_decision
      (** Off planning, which decides it where it is spelled and notes the
          decision: what planning reads off what it plans. *)
  | Planned of tyctor_use list
      (** Off the plan of the leaf being printed; an anomaly if it has none
          for the constructor. *)

(** How planning decides, at a position, how a type constructor naming the
    given variables is written, and the uses it has decided, in the order
    first spelled: the printer decides none. *)
and tyctor_decision = {
  decide : render_ctx -> Names.Id.t list -> Cpp_ir.Resolved.Type.t -> (ctor_alias * holder_argument list) option;
      (** The decision ([Emit.Leaf_plan.ctor_alias_at]). *)
  noted : tyctor_use list ref;  (** The uses decided so far, in the order first spelled. *)
}

(** Where in the output something is written or planned: a value, handed
    to whatever writes there and derived as each scope is entered
    ({!Cpp_names.next}).  No position is installed anywhere for a reader to
    find. *)
and render_ctx = {
  file : Base.Common.file;  (** The file being written. *)
  in_struct : bool;
      (** Inside a struct body; affects how nested type references are
          qualified and whether a held-back concept may be named. *)
  concepts_hoisted : bool;
      (** The type class concepts of the current module are already
          written. *)
  scope : Out_of_line.t option;
      (** The out-of-line definition being written, if one is. *)
  in_template : bool;
      (** Inside a template struct (a functor); affects [typename]
          insertion and how a module-level value is written. *)
  module_ : Names.ModPath.t option;
      (** The module whose element is being written, if one is: the one
          whose struct a synthesised template it writes may be declared in
          ([Emit.Leaf_plan.ctor_alias_home]). *)
  frame : Cpp_resolution.frame;
      (** The scopes printing the declaration being written has entered
          inside the one it is written in, innermost first
          ({!Cpp_names.enter_from}). *)
  names : naming;  (** What the names written here are read off ({!naming}). *)
  visibility : Base.Common.visibility option;
      (** The scopes whose names are visible where the declaration being
          written is written, innermost first: its planned visibility
          ({!Core_plan.Scope_plan.visibility}); none where nothing planned it, where
          naming anything is an anomaly: no visibility is installed for a
          name to fall back on.  The scopes printing has entered inside it
          ({!render_ctx.frame}) that declare names add their layers where the
          resolver reads it ({!Cpp_names.visibility_at}): printing a
          resolved name needs none of them. *)
  aliases : ctor_alias list ref option;
      (** Where the synthesised templates spelled from here are collected,
          in the order first spelled, by what asked which ones its text
          spells ([Emit.Leaf_plan.ctor_aliases_found]); none where nothing
          collects them.  Every position derived from this one collects into
          the same list, a template's body written where it is declared
          included. *)
  tyctors : tyctor_plan;
      (** How the type constructors written from here are written
          ({!tyctor_plan}). *)
  unit : Context.t;  (** The unit the file is of. *)
  plans : plans;  (** What the backend's passes decided about the unit. *)
}

(** The context at the start of the file [file] of the unit [u], whose
    backend's passes planned [plans]: file scope, outside every struct. *)
val file_start : Context.t -> plans -> Base.Common.file -> render_ctx

(** What a file declares at file scope: the types, by the entity each
    declaration declares, and the promoted type variables among them, by
    the name their one alias is declared under ({!Base.Table.promoted_type_var_field}). *)
module File_scope : sig
  type t = {
    types : Core.Ref.Can.Set.t;  (** The types it declares at file scope. *)
    aliases : Names.Id.Set.t;  (** The promoted type variables among them, by alias name. *)
  }
end

(** What the header declares at file scope, planned with its layout
    ({!Emit.Leaf_plan.file_scope_types}); [None] until planned, which file
    layout planning's own questions are asked before.  The implementation
    declares no type of its own. *)
val header_file_scope : File_scope.t option ref

(** The types the file [file] declares at file scope, as planned: none
    before they are planned. *)
val file_scope_types_of : Base.Common.file -> Core.Ref.Can.Set.t

(** The promoted type variables whose alias the header declares at file
    scope, as planned: none before they are planned.  Both files see them,
    the implementation through its include of the header. *)
val header_file_scope_aliases : unit -> Names.Id.Set.t



(** Equality on {!held_concept}. *)
val held_concept_equal : held_concept -> held_concept -> bool

(** The modules whose module types are file-scope concepts over a
    functor's parameters ({!Core_plan.Module_plan.concept_scope}): a functor's body,
    an application of the functor, or an alias of the application, each by
    its path, with the functor and its argument modules. *)
val functor_concept_scopes : (Names.ModPath.t * Core_plan.Module_plan.concept_scope) list ref

(** Whether a concept is one the current frame is holding back. *)
val is_held_back_in : held_concept list -> held_concept -> bool



(** The concepts [plans] has for the module [mp]; an anomaly if none were
    planned. *)
val concept_plan : plans -> Names.ModPath.t -> concept_plan

(** [planned_held_back plans scopes ~file mp] is what the concepts held back
    around the body of the module [mp] are in [file], innermost first: in
    the header, those each module frame around it ({!Core_plan.Scope_plan.frames} of
    [scopes]) holds back,
    as [plans] has them ({!concept_plan}); in the implementation, which
    declares no concept, none. *)
val planned_held_back : plans -> Core_plan.Scope_plan.bound -> file:Base.Common.file -> Names.ModPath.t -> held_concept list

(** Whether the struct the position is in holds concept [c] back: declared
    after it, so a constraint inside it cannot name [c] yet.  What is held
    back is planned around the module the position writes an element of, in
    the file it is written in ({!planned_held_back}). *)
val concept_held_back : render_ctx -> held_concept -> bool

(** Whether the concept of type class [r] is held back by the struct the position is
    in: declared after it, so nothing inside may name it.  A
    [static_assert] is deferred with it, and a template parameter it would
    constrain is left a plain [typename], which the deferred assertion still
    checks for every instance. *)
val class_concept_held_back : render_ctx -> Names.GlobRef.t -> bool

(** [element_position mp c] is the position [c] writing an element of the
    module [mp]: in the visibility planned for its body. *)
val element_position : Names.ModPath.t -> render_ctx -> render_ctx

(** {2 What function bodies read} *)

(** [plan_function_reads s]: [s] is every global a function body of the
    unit names, from the unit's installed declarations
    ({!Cpp_passes.Unit_program.finished}), before either file is rendered.
    The program-wide set from {!note_program_reads} is added to it. *)
val plan_function_reads : Core.Ref.Can.Set.t -> unit

(** [note_program_reads s], before any unit of a separate extraction is
    generated: [s] is every global another declaration of the program names.
    A function of a later unit, not yet generated when an earlier one is
    planned, may read a value of the earlier one; each unit's
    {!plan_function_reads} counts all of [s]. *)
val note_program_reads : Core.Ref.Can.Set.t -> unit

(** Whether a function body of the unit names [r] (as planned by
    {!plan_function_reads}; nothing does before it is planned).  A header's
    [static inline] variable such a body reads is written [[[gnu::used]]]:
    see the CppIR [Variable] case of {!Emit.Print}'s declaration printer. *)
val read_by_a_function : Names.GlobRef.t -> bool

(** [note_constants_apart s], before any unit of a separate extraction is
    generated: [s] is the constants no initialiser of the program reads
    ({!Core_passes.Initialisation.analyse}). *)
val note_constants_apart : Core.Ref.Can.Set.t -> unit

(** Whether the constant [r] is defined in its unit's implementation file
    and declared [extern] in the header, rather than defined in the header
    and initialised by every unit including it.  None is unless
    {!note_constants_apart} says so. *)
val defined_apart : Names.GlobRef.t -> bool

(** {2 Template static accessors} *)

(** The definitions written as function accessors (Meyers singletons)
    instead of static inline variables, to avoid template static
    initialisation order problems: by module path and label, and by the
    canonical kernel name of a constant, which is what a constant reached
    through a module alias is ({!Core_plan.Struct_plan.accessors}). *)
type accessors = Core_plan.Struct_plan.accessors

(** No accessors. *)
val no_accessors : accessors

(** [a] with the definition [lbl] of [mp] an accessor. *)
val add_accessor : accessors -> Names.ModPath.t -> Names.Id.t -> accessors

(** {!add_accessor} for a global reference, which also records the
    constant's kername for cross-functor matching. *)
val add_accessor_ref : accessors -> Names.GlobRef.t -> accessors

(** The module paths and labels of the accessors of the unit given: those
    its plan decided ([Emit.Files.plan_accessors]), every earlier unit's of a
    separate extraction, and those its pre-scan of the whole program
    found ({!Context.t.accessors}). *)
val template_static_accessor_names : Context.t -> (Names.ModPath.t * Names.Id.t) list

(** Whether the constant's canonical kernel name is an accessor's in the
    unit given. *)
val is_template_static_accessor_constant : Context.t -> Names.Constant.t -> bool

(** Whether the definition [lbl] of [mp] is an accessor in the unit
    given. *)
val is_template_static_accessor : Context.t -> Names.ModPath.t -> Names.Id.t -> bool

(** {2 Eponymous records} *)

(** The eponymous type of the module being rendered: an inductive [m] in a
    module [M], whose functions taking an [m] become methods of it.  Reset
    by {!with_module_frame} and {!reset_cpp_state}. *)
val eponymous_type_ref : Names.GlobRef.t option ref

(** Set during module rendering when the eponymous inductive should be promoted
    into the module struct; [cpp_ind.ml] then renders its fields flat instead of
    inside a wrapping struct. Reset to [None] by [reset_cpp_state]. *)
val eponymous_promote_ref : Names.GlobRef.t option ref

(** Method candidates collected for the current eponymous type, as
    [(function_ref, body, type, this_position)] where [this_position] is the
    0-based index of the first argument matching the eponymous type. Reset to
    [[]] by [reset_cpp_state]. *)
val method_candidates :
  (Names.GlobRef.t * Core.Expr.t * Core.Type.t * int) list ref

(** The eponymous record of the module being rendered, as
    [(record_ref, field_refs, ind_packet)], whose fields are merged into the
    module struct. Reset to [None] by [reset_cpp_state]. *)
val eponymous_record :
  (Names.GlobRef.t * Core.Record.Field.t list * Core.Inductive.Packet.t)
  option ref

(** {2 Scoped render state} *)

(** [with_module_frame f] renders [f] as a module frame: it starts with no
    eponymous type, no eponymous record and no method candidates of its own, and
    leaves the enclosing frame's untouched, however [f] leaves -- returning or
    raising. *)
val with_module_frame : (unit -> 'a) -> 'a

(** [setting cell v f] runs [f] with [cell] holding [v] and puts the enclosing
    contents back on the way out, however [f] leaves -- returning or raising. *)
val setting : 'a ref -> 'a -> (unit -> 'b) -> 'b

(** {2 std:: names} *)

(** Configurable names for the [std::] symbols emitted by the extractor.
    Each is the [std::] or [bsl::] spelling of the field's name unless noted;
    [Crane NonAtomicRc], [Crane FastVariant], [Crane SharedVariant] and
    [CRANE_COUNT_RC] substitute runtime names ({!sn}). *)
type std_names = Context.std_names = {
  shared_ptr : string;  (** the smart pointer for recursive fields *)
  make_shared : string;  (** its factory *)
  move : string;
  forward : string;
  logic_error : string;
  ns : string;  (** the bare namespace, ["std"] or ["bsl"] *)
  string : string;  (** the string class a spliced literal is constructed as *)
  same_as : string;  (** unqualified in the BDE flavor *)
  declval : string;
  convertible_to : string;  (** unqualified in the BDE flavor *)
  holds_alternative : string;
  get_if : string;
  get : string;
  variant : string;  (** the tagged union inductives store alternatives in *)
  variant_header : Base.Table.header;  (** the header declaring {!variant} *)
  enable_from_this : string;  (** the base a type that hands out pointers to itself derives from *)
  unreachable : string;
      (** what a switch over every constructor ends in: [std::unreachable], or
          [crane::unreachable] where the build predates C++23 (BDE) *)
  unreachable_header : Base.Table.header;  (** the header [unreachable] is declared in *)
  placeholder : bool;
      (** whether an unread structured binding is written as the placeholder
          [_], which may repeat only from C++26; a build that predates it
          (BDE) writes the binding's own name *)
}

(** The plain [std::] flavor of {!std_names}. *)
val default_std_names : std_names

(** Build a name set for a namespace prefix. ["bsl::"] yields the BDE flavor;
    any other prefix yields [default_std_names]. *)
val mk_std_names : string -> std_names

(** The bare namespace of the standard library configured
    ([Base.Table.std_lib ()]): ["bsl"] for BDE, ["std"] otherwise; the [ns] of
    every unit's {!sn}. *)
val std_namespace : unit -> string

(** The names a file of the unit [u] is written with, computed: the BDE flavor when
    [Base.Table.std_lib ()] is ["BDE"], otherwise the [std::] flavor; then, under
    [Base.Table.fast_variant ()] or [Base.Table.shared_variant ()], the [crane::]
    variant accessors (and, for the former, [crane::variant]); then, under
    [Base.Table.unit_config.count_rc], the counting pointer, or else under
    [Base.Table.unit_config.non_atomic_rc], [crane::rc] / [crane::make_rc] /
    [crane::enable_rc_from_this], in [u]'s configuration. *)
val std_names_of : Context.t -> std_names

(** The names the unit's context carries ({!Context.t.std_names}),
    computed where the unit is configured ({!with_std_names}): what the
    printer reads, a fact it is handed rather than one it asks the table. *)
val sn : Context.t -> std_names

(** [u] carrying the names a file of it is written with ({!std_names_of}). *)
val with_std_names : Context.t -> Context.t

(** {2 Wrapper and scope tables} *)

(** The module the wrapper struct of this name wraps, where it holds
    declarations and therefore cannot be merged with the module's
    inductive, among the unit's: its own, planned
    ([Emit.Files.plan_unmerged_wrappers]), and every earlier unit's of a separate
    extraction ({!Context.t.unmerged_wrappers}). *)
val unmerged_wrapper : Context.t -> string -> Names.ModPath.t option

(** Whether an inductive's struct is written inside a wrapper that holds
    other declarations, and so is spelled [List::list] rather than [List]: a
    property of its declaration, the same wherever a use is written.  The
    wrappers are the unit's ({!unmerged_wrapper}). *)
val in_unmerged_wrapper : Context.t -> Names.GlobRef.t -> bool

(** {!in_unmerged_wrapper}, the inductive's short name given. *)
val in_unmerged_wrapper_named : Context.t -> string -> Names.GlobRef.t -> bool

(** What a nested struct name was emitted for ({!Core_plan.Struct_plan.nested_struct_owner}). *)
type nested_struct_owner = Core_plan.Struct_plan.nested_struct_owner =
  | Global of Names.GlobRef.t
  | Module of Names.ModPath.t

(** The inductives a module's rendering promoted, under [CRANE_CHECK_IR]. *)
val rendered_promotions : Names.GlobRef.t list ref

(** Record that a module's rendering promoted the inductive, under
    [CRANE_CHECK_IR]: the planned ones must be exactly the rendered ones. *)
val rendered_promotion : Names.GlobRef.t -> unit

(** Equality on {!nested_struct_owner}. *)
val nested_struct_owner_equal : nested_struct_owner -> nested_struct_owner -> bool

(** The nested structs the printer printed, under [CRANE_CHECK_IR]. *)
val printed_nested_structs : (string * nested_struct_owner) list ref

(** Record that the printer printed [owner] as a nested struct named
    [name], under [CRANE_CHECK_IR]: the planned ones must be exactly the
    printed ones. *)
val printed_nested_struct : string -> nested_struct_owner -> unit

(** [m] with the owner emitted as a nested struct under the given C++
    name. *)
val add_nested_struct_name :
  nested_struct_owner list CString.Map.t -> string * nested_struct_owner -> nested_struct_owner list CString.Map.t

(** Whether the reference is itself emitted as a struct nested in another,
    among the nested structs of the unit given: its own, planned
    ([Emit.Files.plan_nested_structs]), and every earlier unit's of a separate
    extraction ({!Context.t.nested_structs}). *)
val is_nested_struct_ref : Context.t -> Names.GlobRef.t -> bool

(** Whether a reference rendered unqualified under the given name is shadowed
    by a nested struct of that name in the unit given: a nested struct
    shadows any global-scope type of the same name. False for the shadower
    itself. *)
val is_shadowed_global_name : Context.t -> string -> Names.GlobRef.t -> bool

(** Qualify a C++ name with its wrapper struct when the reference's module path
    is a wrapper module. [VarRef] references (lifted declarations) are never
    qualified, and already-qualified names are only rewritten for
    collision-wrapped modules, whose child qualifier is replaced by the wrapper
    struct name.  The wrappers are those [layout] plans.
    @return the possibly-qualified name *)
val wrapper_qualify : Core_plan.Module_plan.layout -> Names.GlobRef.t -> Base.Cpp_name.t -> Base.Cpp_name.t

(** {2 Method registration} *)

(** The candidate a function, given its body and type, is as a method of an
    eponymous type, where the registry made it one
    ({!Core_plan.Method_registry.planned_candidate}); the render adds no method. *)
val planned_method_candidate :
  Names.GlobRef.t ->
  Names.GlobRef.t ->
  Core.Expr.t -> Core.Type.t -> Core_plan.Method_registry.method_candidate option

(** Look up a function in the method registry.
    @return [Some (eponymous_type, this_position)] if it is registered as a
      method, [None] otherwise *)
val is_registered_method : Names.GlobRef.t -> (Names.GlobRef.t * int) option

(** Number of value parameters a registered method takes, receiver included;
    [0] when unknown. *)
val lookup_method_arity : Names.GlobRef.t -> int

(** Return the 0-based positions, in a registered method's type-variable list,
    of the inductive's own template parameters: those deducible from the
    receiver and thus omitted from explicit template arguments. *)
val lookup_method_ind_tvar_positions : Names.GlobRef.t -> int list

(** Whether the method's return type is erased to [std::any]
    ({!Core_plan.Method_registry.method_returns_any}). *)
val method_returns_any : Names.GlobRef.t -> bool

(** {2 Current structure} *)

(** Declarations of the structure currently being emitted, scanned for
    methods defined by sibling modules of the same Rocq module. *)
val current_structure_decls :
  (Names.Id.t * Core.Module.Structure_item.t) list ref

(** {2 Per-run reset} *)

(** Reset all mutable state between extraction units. *)
val reset_cpp_state : unit -> unit

(** {2 Projections} *)

(** Whether the reference is a projection of the eponymous record
    ({!eponymous_record}), redundant once its fields are merged into the
    module struct. *)
val is_eponymous_record_projection : Names.GlobRef.t -> bool

(** [true] for a projection that [higher_order] does not say is used as a
    function value, and so should not be rendered as a standalone
    function. *)
val is_suppressed_projection : higher_order:(Names.GlobRef.t -> bool) -> Names.GlobRef.t -> bool

(** Drop from a [Core.Decl.Recursive_group] group the entries that are inline customs, local or
    globally registered method candidates, eponymous-record projections, or
    suppressed projections ({!is_suppressed_projection}).  What is left is
    a list, and may be empty. *)
val filter_dfix :
  higher_order:(Names.GlobRef.t -> bool) ->
  Core.Recursion.Definition.t Core.Nonempty.t ->
  Core.Recursion.Definition.t list
