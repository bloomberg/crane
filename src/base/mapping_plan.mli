(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Compiled type mappings: what the pipeline reads
    of a [TypeMapping] instance.

    A plan is compiled once per mapped head, from the instance that maps the
    head applied to one fresh variable per parameter: the plan is generic,
    and a type argument of a use stands for the parameter it instantiates.
    A component's logical type must be one of the head's parameters (a
    [KnownType] or [SourceType] naming it, or a [FieldType] whose field is
    declared at it), so that its physical type at a use is the C++ type
    Crane chose for that type argument.

    Another instance of the head whose pattern fixes some type arguments
    to mapped types without parameters ([TypeMapping (array bool)] beside
    [TypeMapping (array A)]) is compiled with it, as a specialisation, and
    read at the uses whose arguments are those types ({!at}); a component
    may name a fixed argument.  Every plan query at a use's type arguments
    goes through {!at}, so both mappings of one head coexist in a unit.

    Templates are compiled into the hole vocabulary of
    {!Cpp_ir.Foreign_template}: [%stored(x)] becomes the [%tN] of the
    parameter component [x] is, and an algebraic interface's case tests and
    projections become one match template.  The canonical type is never
    text: {!cpp_type} builds a structured CppIR type. *)

open Mapping_descriptor

type type_expr =
  | Name of string
  | Int of Cpp_ir.Integer_type.t  (** [Int t]: the fixed-width integer type [t] *)
  | Apply of string * argument list
  | Parameter of int  (** the head's type argument [i], from 0, counting type parameters only *)
  | Pointer of type_expr
  | Const of type_expr
  | Verbatim of string  (** [UnsafeVerbatim] *)
  | Boxed of int * type_expr
      (** [BoxedComponent]: the type argument [i], or the box around it
          where the element recurses through the mapped type *)

and argument = Type of type_expr | Value of string

type view = {
  requirement : observation_requirement;
  test : string;  (** a match condition over [%scrut] *)
  fields : (int * projection) list;  (** templates compiled *)
  field_types : (int * string) list;
      (** a field whose C++ type the plan spells, and its spelling in the
          legacy vocabulary: [%tN] for a field declared at one of the head's
          type parameters, [%ty] (the matched value's type) for a recursive
          field; a projection's [%ret] is compiled to it *)
  field_heads : (int * Names.GlobRef.t) list;
      (** a field of another inductive type, applied to no argument:
          spelled as that type's typed mapping writes it, where it has one *)
}

(** How a constructor is built: a term or block template, or an event's
    statements ({!Mapping_operation.statements} compiles them). *)
type build = Template of string | Statements of Mapping_descriptor.Cpp.stmt list

type constructor = {
  source : Names.constructor;
  build : build;
  view : view option;
}

type interface = Abstract | Algebraic of constructor list

(** A read view or a writable view. *)
type view_kind = Read_view | Write_view

(** Whether a view escaping its owner is copied into a canonical value, by
    a term template of [%a0], the view; or may not escape. *)
type escape = Materialise of string | Borrow_only

type view_plan = {
  view_type : type_expr;
  from_canonical : string;
      (** a term template of [%a0], a live canonical lvalue ([%value]) *)
  escape : escape;
  view_headers : string list;
}

(** No view, a read view, or a read and a writable view. *)
type views = {
  read : view_plan option;
  write : view_plan option;
  read_from_write : string option;
      (** narrows the writable view [%a0] to the read view *)
}

(** A numeral descriptor compiled: the action of each
    numeral constructor, by its index from 1. *)
type numerals = {
  cases : (int * numeral_action) list;
  emitter : numeral_emitter;
  converters : Names.GlobRef.t list;
}

(** A [LocalStorage] instance compiled: the type of the local, over the
    head's type arguments, the spelling of its views ([%value] the local),
    and the initialiser of each operation creating an identity that is
    held so ({!initialisers}). *)
type local = {
  local_type : type_expr;
  local_view : string;
  constructions : initialisers;
}

(** An initialiser for each of some operations creating a value, a
    structured body in the operation's vocabulary
    ({!Mapping_operation.initialiser} compiles it). *)
and initialisers = (Names.GlobRef.t * Mapping_descriptor.Cpp.term) list

type t = {
  instance : Names.GlobRef.t;
  head : Names.GlobRef.t;
  canonical : type_expr;
  transparent : int option;
      (** the binder of the type argument the canonical type is, where it is
          one ([itree E R] mapped to [R]): a reader looking for a mapped type
          looks through it *)
  type_arity : int;  (** how many type arguments a use of the head takes *)
  components : (string * int) list;
      (** name, and the position of its parameter among the type arguments
          of a use (an instance or a value parameter takes none) *)
  component_binders : (string * int) list;
      (** name, and the position of its parameter among all the binders of
          the head, as the Rocq type applies them *)
  copy : copy_model;
  access : access_model;
  value_model : value_model;
  lifetime : lifetime_model;
  release : release_plan;
  interface : interface;
  views : views;
  specialisations : specialisation list;
      (** the plans of the head's instances for particular type arguments
          ([TypeMapping (array bool)]), each read at the uses whose
          arguments its conditions hold of ({!at}) *)
  type_headers : string list;  (** the canonical type's own headers *)
  headers : string list;  (** the views' and the specialisations' headers included *)
  numerals : numerals option;
  local : local option;  (** where the head declares [LocalStorage] *)
  constructions : initialisers;
      (** the canonical value built by each operation whose body is
          [ConstructResult], from the [CanonicalConstructions] instance *)
  machine_integer : string option;
      (** the term template of [%a0], a canonical value, reading it as a C++
          integer, where the head declares [MachineInteger] *)
}

(** A [TypeMapping] instance for particular type arguments of a head with a
    generic one: the C++ type the argument at each fixed position is, and
    its plan, which agrees with the generic one on everything but its C++
    spellings (checked when the head is compiled). *)
and specialisation = { conditions : (int * type_expr) list; plan : t }

(** Whether [g] heads a type with a [TypeMapping] instance. *)
val is_type_head : Names.GlobRef.t -> bool

(** Rocq's primitive string type, where a typed mapping maps it. *)
val mapped_prim_string : unit -> Names.GlobRef.t option

(** Whether [g] is a mapped head or a constructor of one: what the legacy
    tables would call custom. *)
val is_mapped : Names.GlobRef.t -> bool

(** Whether [s] names the canonical type of a compiled plan whose copy
    model neither copies bits nor copies components ({!copies_cheaply}
    false at any arguments): an instantiated type ([External (s, _)])
    no longer names its head, so this is what tells a reader that
    [mpz_class] or [std::string] is not a literal type. *)
val duplicates_name : string -> bool

(** Every plan this extraction has compiled. *)
val compiled : unit -> t list

(** The numeral converters the instance mapping [g] declares, resolved
    without compiling or caching its plan; none where [g] has no instance
    that applies uniformly, or it fails to compile. *)
val numeral_converters : Names.GlobRef.t -> Names.GlobRef.t list

(** The plan of a mapped head (or of a constructor's inductive); a user error
    when no instance applies uniformly to the head's parameters, or the
    instance uses what this stage does not compile. *)
val find : Names.GlobRef.t -> t

(** The canonical C++ type of [p] at the type arguments [tys] ({!at}), the
    type argument [i] boxed where [boxed i]. *)
val cpp_type : ?boxed:(int -> bool) -> t -> 'p Cpp_ir.Type.t list -> 'p Cpp_ir.Type.t

(** [e], a type of the plan, at the type arguments [tys]. *)
val instantiate : ?boxed:(int -> bool) -> type_expr -> 'p Cpp_ir.Type.t list -> 'p Cpp_ir.Type.t

(** The box of [p]'s boxed component, its element written [%t0], where the
    canonical type boxes one. *)
val wrapper_text : t -> string option

(** The [DrainWith] statement of [p]'s release plan, if any. *)
val drain_text : t -> string option

(** The plan of [p] at a use at the type arguments [tys]: the most
    specific of its [specialisations] whose conditions hold of [tys] -- the
    argument at each fixed position known to be that C++ type, a mapped head
    standing for its canonical type -- or [p] where none does.  A type
    argument C++ only knows when it instantiates a template holds no
    condition.  A user error where two hold and neither's conditions
    include the other's. *)
val at : t -> 'p Cpp_ir.Type.t list -> t

(** Whether the type argument [i] of [tys] is known to be the closed type
    [e], a mapped head standing for its canonical type. *)
val argument_is : 'p Cpp_ir.Type.t list -> int -> type_expr -> bool

(** The view of kind [k] [p] declares at the type arguments [tys], if
    any ({!at}). *)
val view : t -> view_kind -> 'p Cpp_ir.Type.t list -> view_plan option

(** Whether [p] declares a view of kind [k], the same at every use. *)
val has_view : t -> view_kind -> bool

(** The conversion of [p]'s writable view to its read view at the type
    arguments [tys]. *)
val read_from_write : t -> 'p Cpp_ir.Type.t list -> string option

(** The type of [p]'s view [k] at the type arguments [tys]; an anomaly when
    [p] declares no such view. *)
val view_type : t -> view_kind -> 'p Cpp_ir.Type.t list -> 'p Cpp_ir.Type.t

(** The type arguments a type of [p]'s view [k] was instantiated at, read
    back from it, as far as the view type names them ([Any] for the
    others), trying each plan ({!at}) whose view type it is an instance of
    and which those arguments select; [None] when there is none. *)
val view_arguments : t -> view_kind -> 'p Cpp_ir.Type.t -> 'p Cpp_ir.Type.t list option

(** Whether [g] heads an event family: a mapped type with no C++ type
    ([event_family]), each constructor the C++ that performs the event. *)
val is_event_family : Names.GlobRef.t -> bool

(** Whether [g] is a constructor of an {!is_event_family}: its text
    performs the event, so it is an effect, not a value. *)
val is_event_constructor : Names.GlobRef.t -> bool

(** The canonical type in the legacy type-template vocabulary
    ([std::optional<%t0>]), for the readers that reason about a mapping's
    text; the type itself is built by {!cpp_type}. *)
val type_text : t -> string

(** A type in the legacy type-template vocabulary: [Parameter i] is [%ti]. *)
val text_of_type_expr : type_expr -> string

(** How a mapped constructor is built; a user error for a constructor of an
    abstract type or one the interface does not map. *)
val constructor_build : Names.constructor -> build

(** The template of {!constructor_build}, which is not an event's
    statements. *)
val constructor_template : Names.constructor -> string

(** The number of constructors of an inductive. *)
val constructor_count : Names.inductive -> int

(** Whether some constructor of the inductive, mapped with its constructors,
    is mapped to be built only: no match on it can be written. *)
val lacks_view : Names.inductive -> bool

(** The match template of a mapped inductive, from its constructor views; a
    user error for an abstract type, a constructor without a view, or a
    [ReadViewProjection]. *)
val match_template : Names.inductive -> string

(** The canonical type of [p], where it is written [Int t]: an operation's
    structured body knows an argument of the type is a [t]. *)
val integer : t -> Cpp_ir.Integer_type.t option

(** The integer type a mapped constructor is the successor on, [S n] being
    [n + 1]: one its type's numerals build by [NumeralSuccessor 0], of a type
    whose canonical type is written [Int t].  Its one field is then the
    predecessor, [n - 1], of a value it matched. *)
val successor : Names.constructor -> Cpp_ir.Integer_type.t option

(** Whether copying a value of [p] is cheap, [argument i] saying whether
    copying its type argument [i] is: [BitCopy] is, [CopyComponents] is when
    each named component is, anything else is not. *)
val copies_cheaply : t -> argument:(int -> bool) -> bool

(** Whether a canonical read of [p] passes it by value, [argument i] saying
    whether type argument [i] is read by value: [ReadByValue] and
    [HandleByValue] do, [ReadByComponents] does when each named component
    is read by value, the reference forms do not. *)
val read_by_value : t -> argument:(int -> bool) -> bool

(** A physical parameter form the access model asks for, when
    it is not the canonical read form ([As_read]). *)
type physical =
  | As_read
  | Physical_value
  | Physical_const_reference
  | Physical_mutable_reference
  | Physical_view of view_kind  (** the view, by value *)

(** The canonical write-through form of [p]: [T&] for a
    mutable value, the read form for a handle (writing through a handle
    does not need to reseat it), and [explicit_write] for [ExplicitAccess]
    ([ExactParameter] is not supported and falls back to the read form). *)
val write_through : t -> physical

(** The form a parameter of [p] whose representation may be replaced takes:
    [T&], or [explicit_replace] for [ExplicitAccess]. *)
val replace_form : t -> physical

(** The headers of the mapped head [g], or of the inductive of the mapped
    constructor [g]. *)
val headers : Names.GlobRef.t -> string list

(** The headers the written type [t] needs as an instance of a compiled
    mapping's types, read off its head: a canonical type its mapping's own
    headers, a view type its view's. *)
val written_headers : 'p Cpp_ir.Type.t -> string list
