(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A global call as Core elaborates it, before anything about its C++ is
    decided (its C++ half is planned by translation): its callee,
    the role each argument the call gives the callee has, and the call's
    reading of the callee's scheme variables.  It holds no C++ type and no
    template argument.

    Transitional.  Its roles are elaborated from Core ahead of translation
    ({!Elaborate}) where translation meets the call as written, and
    where it is translated otherwise; the holes its context states are
    resolved, and the callee's types instantiated, by
    {!Elaborate.instantiate} ({!instantiated}), which the C++ part of
    planning the call ({!Core_to_cpp.Calls.plan_call}) starts from. *)

(** The role an argument the call writes has. *)
type role =
  | Dictionary  (** A dictionary the callee takes as a template argument. *)
  | Erased_dictionary
      (** A dictionary the call erased whose parameter the callee still
          declares. *)
  | Regular  (** A value argument at one of the callee's parameters. *)
  | Excess  (** A value argument past the callee's arity, applied to its result. *)
  | Dropped
      (** An argument at no value position: a dummy, or a variable bound at
          an erased type, at a domain the declaration erased. *)

(** One supplied expression and its classification, in source order. *)
type operand = Core.Expr.t * role

(** How the callee numbers its dictionary parameters against the order the
    call writes its dictionaries in. *)
type dictionary_order =
  | Source_order
  | Reversed

type t = private {
  callee : Names.GlobRef.t;
  callee_type : Core.Type.t;  (** As the callee is declared. *)
  args : Core.Expr.t list;  (** The arguments the call writes. *)
  roles : role list;  (** The role of each of {!args}, in order. *)
  primary : Core.Expr.t list;
      (** The arguments the callee takes, dictionaries among them, in
          source order. *)
  excess : Core.Expr.t list;  (** The [Excess] arguments. *)
  instances : Core.Expr.t list;
      (** The [Dictionary] arguments, in the order the callee numbers its
          dictionary parameters. *)
  regular : Core.Expr.t list;  (** The [Regular] arguments. *)
  regular_params : Param_pos.regular_params;
      (** Where the regular arguments, and the parameters past the given
          arguments, stand among the declared parameters, read off {!roles}
          once. *)
  tyargs : Call_tyargs.t;
      (** The callee's scheme variables as the call reads them, before they
          are spelled in the caller's scope. *)
}

(** The call of [callee] to a source-ordered sequence of classified operands. *)
val of_operands :
  callee:Names.GlobRef.t ->
  callee_type:Core.Type.t ->
  dictionaries:dictionary_order ->
  tyargs:Call_tyargs.t ->
  operand list ->
  t

(** [with_tyargs c tyargs] is [c] reading its scheme variables as [tyargs]:
    a reading the call's context has refined. *)
val with_tyargs : t -> Call_tyargs.t -> t

(** Whether [a] and [b] elaborate one call alike: the same callee, the same
    argument nodes, each in the same role. *)
val same_roles : t -> t -> bool

(** The declared position of the call's [i]th regular parameter
    ({!Param_pos.of_regular} of {!regular_params}). *)
val regular_param : t -> int -> Param_pos.orig Param_pos.pos

(** Which regular parameter a declared position is, [None] for a
    dictionary's ({!Param_pos.regular_of}). *)
val regular_index : t -> Param_pos.orig Param_pos.pos -> int option

(** Whether a dictionary stated a scheme variable the call had erased
    ({!Call_tyargs.Argument_heads}): the arguments at it are then built at
    that type, so the call has to write it. *)
val dictionary_filled : t -> bool

(** A call whose reading of its callee's scheme variables is complete, and
    the callee's types at that reading: the semantic half of planning a
    call ({!Elaborate.instantiate}).  It holds no C++ type, and is
    decided before, and without, anything about
    the call's C++: the C++ half of planning
    ({!Core_to_cpp.Calls.plan_call}) reads it and adds to it, never the
    other way.

    Planned ahead of translation by the Core walk
    ({!Elaborate.structure}), in the walk's lexical environment and
    with the Core types it gives the call's position, and taken at the
    argument nodes translation meets ({!at_call}).  Transitional: a call
    translation builds itself is instantiated where it is translated, in the
    traversal's environment and position. *)
type instantiated = private {
  call : t;  (** The call, with the holes its context states resolved. *)
  reading : Call_tyargs.t;
      (** The scheme variables as the call reads them in the end: {!call}'s
          reading, plus a partial application's variables resolved for the
          lambda it is eta-expanded into. *)
  tys : Core.Phase.frozen Base.Core_util.Var_types.t;
      (** {!reading} as substitutions take it ({!Call_tyargs.by_variable}). *)
  callee_type_at_call : Core.Type.t;  (** The callee's type at {!reading}. *)
  params : Param_pos.subst Param_pos.params;  (** The parameters of {!callee_type_at_call}. *)
  params_orig : Param_pos.orig Param_pos.params;  (** The parameters the callee declares. *)
  subst_index_of_orig : Param_pos.orig Param_pos.pos -> Param_pos.subst Param_pos.pos option;
      (** A declared parameter's position among {!params}, where it has one
          ({!Param_pos.subst_of_orig}). *)
}

(** [instantiate call ~reading ~at_call ~expand ~erased] -- [call] reading
    its variables as [reading]: [at_call tys] instantiates a type the
    callee declares at the reading's substitution, [expand] unfolds an
    alias for an arrow, and [erased] says of an instantiated parameter
    whether the instantiation erased it. *)
val instantiate :
  t ->
  reading:Call_tyargs.t ->
  at_call:(Core.Phase.frozen Base.Core_util.Var_types.t -> Core.Type.t -> Core.Type.t) ->
  expand:(Core.Type.t -> Core.Type.t) ->
  erased:(Core.Type.t -> bool) ->
  instantiated

(** Whether [a] and [b] instantiate one call alike: the same callee, its
    arguments in the same roles, the same readings -- each variable's type,
    its holes, and what each resolution was read from -- and the same
    instantiated callee type.  The argument nodes are not compared. *)
val same_instantiation : instantiated -> instantiated -> bool

(** [at_call inst call] -- [inst], planned for an application elsewhere
    built from the same Core, as the instantiation of [call]: its argument
    nodes [call]'s, its readings [inst]'s.  [Invalid_argument] unless both
    have one callee and one role per argument. *)
val at_call : instantiated -> t -> instantiated

(** A class field called as a static member of the instance it projects
    through, rather than through the field's dispatcher. *)
type static_projection = {
  instance : int;  (** The instance's position among the arguments the call writes. *)
  operands : (int * Core.Type.t option) list;  (** Source argument positions paired with their instantiated parameter types, when known. *)
  missing : Core.Type.t list;
      (** The trailing parameters the call gives no operand for, which a
          partial application closes over. *)
  codomain : Core.Type.t option;  (** What the member returns, at the call. *)
}

(** Whether two static projections project through the same argument, at the
    same parameters. *)
val same_static_projection : static_projection -> static_projection -> bool
