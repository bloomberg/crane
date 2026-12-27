(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Compiled operation mappings: what the
    pipeline reads of an [OperationMapping (Ref source)] instance.

    A plan is compiled once per operation, from the instance that maps the
    operation applied to one fresh variable per binder of its type.  The
    binders are classified as Crane's erasure classifies them
    ({!Mapping_discovery.operation_binders}): type parameters, retained
    runtime arguments, and erased binders (proofs, type-class instances,
    [Crane Extraction Implicit] positions).  The contract's [ArgumentSpec]s
    are bound to the retained runtime binders one to one, in source order
    (checked by {!Mapping_validate} when the mapping is resolved).

    The template is compiled into the legacy term-template vocabulary of
    {!Cpp_ir.Foreign_template}, so that a call is lowered by the existing
    inline-call path: [%arg(x)] becomes the [%aN] of the binder [x] is bound
    to (N counts the retained runtime binders), [%stored(c)] the [%tN] of the
    type parameter component [c] is stored at, and a [WithBody] the block
    template [%result = init; body].  [%stored(c)] is resolved against the
    mapped types of the arguments, in source order, and then of the result
    (looking inside the result type, so that a monadic result is searched
    too): the first mapped type declaring a component [c] decides, and that
    component's type argument there must be one of the operation's type
    parameters.

    A call evaluates every retained argument once, in source order, before
    the template is expanded ({!Cpp_passes.Shared_args}). *)

open Mapping_descriptor

type purity = Pure | Effectful | Opaque

(** The conversions of one view, each a term template of [%a0] in the
    operation's vocabulary: its [%tN] are the call's type arguments. *)
type view_texts = {
  from_canonical : string;  (** the view of the canonical value [%a0] *)
  read_from_write : string option;  (** a writable view [%a0] narrowed to the read view *)
  materialise : string option;
      (** the canonical value copied out of the view [%a0], where the view
          is [MaterialiseView] *)
}

(** How an argument or a result taken as a view is converted
    ({!Cpp_passes.View_args}): at a call whose type arguments ([%tN]) hold
    the conditions of a specialisation of the mapped type
    ({!Mapping_plan.at}), by its texts; by [texts] otherwise. *)
type view_conversions = {
  kind : Mapping_plan.view_kind;  (** the view the template is given *)
  mapped : Names.GlobRef.t;  (** the mapped type the view is of *)
  texts : view_texts;
  specialised : ((int * Mapping_plan.type_expr) list * view_texts) list;
}

type argument = {
  name : string;
  use : input_use;
  position : int;  (** among the retained runtime binders: its [%aN] *)
  binder : int;  (** among all the binders of the operation's type *)
  in_place : bool;
      (** the template receives it as a mutable lvalue: a [Replace] of a
          mapped type, or a write of one whose write-through form is [T&]
          ({!Mapping_plan.write_through}); never one given as a view *)
  view : view_conversions option;
      (** the view the template is given the argument as: a [Read] of a
          type with a read view, a [Write] of one with a writable view *)
  integer : Cpp_ir.Integer_type.t option;
      (** the integer type of the argument, where its mapped type's
          canonical type is written [Int t] *)
  machine_integer : (Names.GlobRef.t * string) option;
      (** the mapped type of the argument and its
          {!Mapping_plan.t.machine_integer}, where it has one *)
}

(** What a call in Core passes at one of its arguments: a retained runtime
    argument, or a type-class instance (the binder's index among all the
    operation's binders), which the template does not name. *)
type call_slot = Argument of argument | Instance of int

(** An operation's C++ body: a [Structured] one compiled and folded, from
    which a call is lowered ({!Cpp_passes.Structured_operation}); one of
    statements, written in place at a call ({!Cpp_passes.Mapping_statements});
    or a text
    ([Expr], [WithBody]) in the legacy term-template vocabulary; or none, for
    the reason given ({!Core_passes.Unsupported_operations}). *)
type body = Structured of Mapping_term.t | Statements of Mapping_term.stmt list | Text of string | Unsupported of string

type t = {
  instance : Names.GlobRef.t;
  source : Names.GlobRef.t;
  body : body;
  resolve_initialiser : Mapping_descriptor.Cpp.term -> Mapping_term.t;
      (** an [OperationInitialiser]'s initialiser compiled as a structured
          body over the operation's arguments, naming each at most once
          ({!local_initialiser}, {!construction}) *)
  arguments : argument list;  (** one per retained runtime binder, in order *)
  binder_count : int;  (** every binder of the operation's type *)
  call_slots : call_slot list;
      (** one per argument a call passes in Core, in order: the retained
          runtime binders and the type-class instances (type parameters
          become type variables, proofs and [Extraction Implicit] positions
          are dropped) *)
  result : result_spec;
  result_view : view_conversions option;
      (** for a result borrowed as a read or writable view *)
  facts : operation_fact list;
  purity : purity;
  headers : string list;
}

(** Whether an [OperationMapping] instance names [g]. *)
val is_operation_head : Names.GlobRef.t -> bool

(** The positions, among its value arguments, of the actions the text of the
    operation [g] runs itself ([Perform]). *)
val performed_arguments : Names.GlobRef.t -> int list

(** Every plan this extraction has compiled. *)
val compiled : unit -> t list

(** The plan of the operation [g]; a user error when no instance applies to
    every instantiation of its parameters, or the template uses what this
    stage does not compile. *)
val find : Names.GlobRef.t -> t

(** The statements the mapped operation, or event constructor, [g] is
    performed by; [None] where it is mapped otherwise or not at all. *)
val statements : Names.GlobRef.t -> Mapping_term.stmt list option

(** Whether performing the event constructor [g] yields [unit], so that its
    C++ is a statement. *)
val event_yields_unit : Names.GlobRef.t -> bool

(** Whether the C++ of the mapped operation [g] is one of its arguments and
    nothing more: an injection, [trigger], [embed]. *)
val passes_through : Names.GlobRef.t -> bool

(** What performing the event constructor [g], of a family [E], yields: the
    [T] of the [E T] it builds.  [None] for [unit], and for a [T] that is
    not a closed application of globals. *)
val event_result_type : Names.GlobRef.t -> 'p Cpp_ir.Type.t option

(** The number of retained runtime arguments a call supplies. *)
val arity : t -> int

(** The conversions of [c] at a call at the type arguments [tys]. *)
val texts_at : view_conversions -> 'p Cpp_ir.Type.t list -> view_texts

(** The value of a local holding the fresh identity [p] returns, in place
    of its canonical owner, where [plan] -- the plan of the identity's type
    at the call -- declares an initialiser for [p] in its [LocalStorage]. *)
val local_initialiser : t -> Mapping_plan.t -> Mapping_term.t option

(** The canonical value [p]'s [ConstructResult] builds where [plan] is the
    plan of the result's type at the use: the initialiser its
    [CanonicalConstructions] declares for [p], which names every argument
    exactly once; a user error where it declares none. *)
val construction : t -> Mapping_plan.t -> Mapping_term.t

(** Whether the operation keeps argument [a]: [Take],
    [OpaqueUse], or named by a [RetainsArgument] fact.  [Read],
    [ReadCanonical], [Write], [WriteCanonical], [Replace] and [Ignore] only
    borrow it for the call. *)
val owns : t -> argument -> bool

(** Whether the operation stores argument [a] as a component: the value a
    [WritesComponent] fact writes, or one its fresh result's component is
    initialised from.  Its value becomes the component, of the component's
    type, whatever the text passes it through. *)
val stored : t -> argument -> bool

(** The binder of the operation's type a call slot passes. *)
val slot_binder : call_slot -> int

(** The body in the legacy term-template vocabulary ([%aN], [%tN],
    [%ret]): a structured body's text ({!Mapping_term.text}), for the
    readers that reason about a mapping's text. *)
val text : t -> string

(** How many times the body names the argument at position [i] ([%aN]):
    read off the structured term, or the text. *)
val splices : t -> int -> int

(** Whether the argument a call passes in Core at position [i]
    ([call_slots]) is a type-class instance: the operation's own binders
    say, not the argument's class, which a unit may demote to a struct. *)
val is_instance_slot : t -> int -> bool

(** One flag per argument of a call in Core ([call_slots]), in order:
    whether the operation owns the argument passed there ({!owns}); a
    type-class instance is not owned. *)
val owned_call_arguments : t -> bool list

(** The headers of the operation [g], if it is mapped. *)
val headers : Names.GlobRef.t -> string list

(** The positions ([%aN]) of the arguments the template receives as
    mutable lvalues ([in_place]). *)
val in_place_positions : t -> int list

(** Where the result is a [CanonicalBorrow] of one of the arguments
    ([ReturnBorrowed CanonicalBorrow]), the position among a call's
    arguments in Core ([call_slots]) of the argument it borrows from: the
    result is a place inside that argument, as [fst] is [p.first]. *)
val canonical_borrow_origin : t -> int option
