(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A call to an operation mapping with a structured body
    ({!Base.Mapping_operation.body}), lowered where the mapping's
    applications are instantiated ({!Erasure.instantiate_foreign}): the body
    as CppIR, each [Arg] the call's argument at its position, already
    evaluated once where the body names it more than once
    ({!Shared_args}).

    Folding at a call uses the integer literals the call supplies
    ({!Base.Mapping_term.fold}). For prepared operations, expansion uses
    the folded body that determined the splice counts.

    The lowered body is wrapped in {!Cpp_ir.Expr.Mapped_operation}, which
    names the operation, so that its headers are included. *)

type ty = Cpp_ir.Lowered.Type.t
type expr = Cpp_ir.Lowered.Expr.t

(** The value of an integer literal: a numeral, an integer or a
    [Uint63]. *)
val literal_value : expr -> Z.t option

(** Whether [r] is an operation mapping with a structured body, which a
    call is lowered from. *)
val structured : Names.GlobRef.t -> bool

type prepared


(** The folded bodies associated with lowered call keys in one declaration. *)
type preparations

val create_preparations : unit -> preparations

(** Count splices in the folded body. Return that body for eligible
    structured conditionals so expansion can consume the same decision. *)
val prepare_splices : Names.GlobRef.t -> values:expr list -> (int -> int) * prepared option

val register : preparations -> prepared -> Cpp_ir.Lowered.phase Cpp_ir.Grammar.Call.preparation

val lookup :
  preparations -> Names.GlobRef.t -> Cpp_ir.Lowered.phase Cpp_ir.Grammar.Call.preparation -> prepared

val lower_prepared :
  prepared ->
  instantiate:(expr -> expr) ->
  types:ty list ->
  yields:ty option ->
  values:expr list ->
  expr

(** The typed-mapped head of [t] and its type arguments, through [const]
    and a namespace; [None] where [t] is not a typed-mapped type. *)
val mapped_type : ty -> (Names.GlobRef.t * ty list) option

(** The plan of the typed-mapped type [t] at its type arguments
    ({!Base.Mapping_plan.at}), looking through a type mapped to one of its
    type arguments ([itree E R] to [R]). *)
val plan_of_type : ty -> Base.Mapping_plan.t option

(** The call of [r] to [values], at the type arguments [types], yielding
    [yields], the type [result] instantiated: the plan of [result] spells
    a [ConstructResult] ({!Base.Mapping_operation.construction}).  An
    argument that is a Rocq string literal is given as the
    string object it stands for ({!Deduced_literals.string_object}), as the
    body's operators and member accesses expect, built uninstantiated and
    instantiated by [instantiate], as [values] already are. *)
val lower :
  Names.GlobRef.t ->
  instantiate:(expr -> expr) ->
  types:ty list ->
  result:ty option ->
  yields:ty option ->
  values:expr list ->
  expr

(** The initialiser of a local holding the fresh identity a call of [r] to
    [values], at the type arguments [types], returns, where [plan] -- the
    plan of the identity's type there -- declares one for [r]
    ({!Base.Mapping_operation.local_initialiser}), lowered as {!lower}
    lowers a body.  Called before the mapping's applications are
    instantiated: [values] are as lowering made them. *)
val lower_local : Names.GlobRef.t -> plan:Base.Mapping_plan.t -> types:ty list -> values:expr list -> expr option

(** Where the statements of a mapping are written, and so what their result
    becomes. *)
type destination =
  | Declared of Names.Id.t * ty * Core.Binder.t option  (** the value a variable is declared at *)
  | Assigned of Names.Id.t  (** the value a declared variable is assigned *)
  | Returned  (** what the function around them returns *)
  | Discarded

(** [lower_statements r body ~fresh ... destination] is the statements
    [body] performing [r] ({!Base.Mapping_operation.statements}), as they
    are written at [destination], for a use at [types], yielding [yields],
    of [values]; [fresh x] names the local [x].  A variable declared at the
    type of the local a body returns takes its place.  [None] where the
    result cannot be written there: a body that only throws gives a variable
    no value, and one with several returns declares it before it has one,
    which [auto], a reference and a [const] do not allow. *)
val lower_statements :
  Names.GlobRef.t ->
  Base.Mapping_term.stmt list ->
  fresh:(string -> Names.Id.t) ->
  instantiate:(expr -> expr) ->
  types:ty list ->
  yields:ty option ->
  values:expr list ->
  destination ->
  Cpp_ir.Lowered.Stmt.t list option
