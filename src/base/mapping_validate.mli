(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** The checks of a typed mapping that need only a decoded descriptor and
    the Rocq environment.  Each failure is a user error naming the instance,
    the mapped type or operation, and the one rule broken.  [UnsafeVerbatim]
    and [ExactParameter] are accepted with the warning
    [crane-mapping-unsafe].

    Template holes are found outside C++ comments and string and character
    literals (raw string literals are not recognised); each template context
    admits the holes the Reference Manual lists for it (Template holes). *)

open Mapping_descriptor

(** Check a type mapping of [source], resolved from [instance]: component
    names unique and every named component declared; canonical and view
    types not top-level references; [ReadWriteViews] only with a mutable
    access model; a raw-pointer canonical type not [NativeRAII]; constructor
    references constructors of the inductive [source] reduces to, each at
    most once, with field positions (from 0, after the parameters) in range;
    template holes available in their context. *)
val type_mapping :
  Environ.env ->
  Evd.evar_map ->
  instance:Names.GlobRef.t ->
  source:EConstr.types ->
  type_mapping ->
  unit

(** A retained runtime binder of an operation: its Rocq name, if it has one,
    and the type mapping of its type, if that type is mapped. *)
type runtime_binder = {
  binder_name : string option;
  binder_mapping : type_mapping option Lazy.t;
}

(** What is known about an operation's runtime binders and result type.
    [runtime_binders] is [None] when the binders are not known (validation
    rule 19.6.2 is then skipped). *)
type operation_context = {
  runtime_binders : runtime_binder list option;
  result_mapping : type_mapping option;
}

val no_context : operation_context

(** [no_hole ~fail where s]: the text [s] a structured body writes as
    [where] (a callee, a type's name, a [Verbatim]) names no template hole,
    or [fail]s. *)
val no_hole : fail:(Pp.t -> unit) -> string -> string -> unit

(** Check an operation mapping of [source], resolved from [instance]:
    argument names unique; the arguments, in order, the retained runtime
    binders of the operation (one per binder, a named binder by its own
    name); a text template's [%arg(x)] names a declared argument that is
    not [Ignore], and its holes are available in an operation template (a
    structured body is checked as it is compiled, {!Mapping_term.resolve}); every argument a
    fact, result or initialiser names declared; a borrowed result has an
    owner; a [PureOperation] has no [Write], [WriteCanonical], [Replace],
    [ReturnFreshIdentity], [WritesComponent], [RetainsArgument],
    [ReleasesIdentity] or [ExternalEffect].  Where [context] knows a type
    mapping: path components declared by the argument's type; [Write] and
    [Replace] allowed by its access model; [ReadViewBorrow] and
    [WritableViewBorrow] backed by the result type's views; a fresh identity
    not [ExternallyOwned] and its initialised components declared. *)
val operation_mapping :
  Environ.env ->
  instance:Names.GlobRef.t ->
  source:declaration ->
  operation_context ->
  operation_mapping ->
  unit
