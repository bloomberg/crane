(* Copyright 2025 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Positions in a callee's value-parameter list, one type per numbering.

    A call site reaches the callee's parameters through three numberings, and
    an index of one used as an index of another reads a neighbouring
    parameter's type without any error:

    - an argument's place among the call's regular arguments, the class
      dictionaries partitioned out of it ([int]);
    - a position of the {e declared} parameter list ({!orig}): the callee's Core
      domains with the [Core.Type.Erased] ones dropped, dictionary parameters included,
      erased ones too;
    - a position of the {e instantiated} list ({!subst}): the same after the
      call's type arguments are substituted, which can turn a parameter into
      [Core.Type.Erased] and so drop it -- the [m A] of a [bind] whose instance erases
      [m].

    The two lists are kept as distinct types, and so are their positions, so
    reading one list at the other's position does not compile. *)

(** The kind of the declared parameter list. *)
type orig

(** The kind of the instantiated parameter list. *)
type subst

(** A position in a parameter list of kind ['k]. *)
type 'k pos

(** A parameter list of kind ['k]. *)
type 'k params

(** The value parameters of a Core function type: its domains up the arrow
    spine, definitional-class aliases expanded, the [Core.Type.Erased] ones dropped.
    [~expand] expands an alias that stands for a function type. *)
val orig_params :
  expand:(Core.Type.t -> Core.Type.t) -> Core.Type.t -> orig params

(** {!orig_params} of an instantiated function type. *)
val subst_params :
  expand:(Core.Type.t -> Core.Type.t) -> Core.Type.t -> subst params

val to_list : 'k params -> Core.Type.t list
val length : 'k params -> int

(** The parameter at a position, [None] past the end. *)
val nth : 'k params -> 'k pos -> Core.Type.t option

(** Every parameter with its position. *)
val positioned : 'k params -> ('k pos * Core.Type.t) list

(** Where a call's regular arguments stand among the declared parameters.
    A dictionary need not lead: a section's value parameter comes before an
    instance the section declares after it. *)
type regular_params

(** [regular_params occupants] -- each argument the call gives the callee,
    excess ones not included, in order, as it stands in the declared list:
    [`Regular] at the next position, [`Dictionary] at a position no regular
    argument takes (an erased instance too), [`Nothing] at none (a dummy at a
    domain the declaration erased).  The declared parameters past the given
    arguments are regular. *)
val regular_params : [`Regular | `Dictionary | `Nothing] list -> regular_params

(** The declared position of the call's [i]th regular parameter: a given
    argument's, then those past the given arguments in order. *)
val of_regular : regular_params -> int -> orig pos

(** [regular_of r pos] inverts {!of_regular}; [None] for a position a
    dictionary occupies. *)
val regular_of : regular_params -> orig pos -> int option

(** The instantiated position of a declared one, [None] where the
    instantiation erased the parameter outright -- so that no neighbour is
    returned in its place.  [~erased] says whether a declared parameter type
    is [Core.Type.Erased] once instantiated.

    The count is taken over the declared list's own elements rather than by
    walking the two arrow spines side by side: substitution can uncover an
    alias whose expansion has a different arity, and paired spines then drift
    against each other. *)
val subst_of_orig :
  erased:(Core.Type.t -> bool) -> orig params -> orig pos -> subst pos option

(** Positions at which a custom mapping's parameters are read: its text
    takes the arguments in declared order, so its instantiated list is read
    at the declared positions.  The one sanctioned crossing. *)
val subst_at_declared : orig pos -> subst pos

(** The declared position of a methodified callee's receiver, as the method
    registry records it. *)
val of_receiver : int -> orig pos

(** The source index of the binder at a declared position, among a
    definition's leading binders [binder_tys] in source order -- each binder
    a position, as an erased one is not in the declared list.  [None] past
    the binders. *)
val source_index : Core.Type.t list -> orig pos -> int option

(** [of_source_index binder_tys i] inverts {!source_index}: the declared
    position of the binder at source index [i], [None] for an erased binder
    or one past the binders. *)
val of_source_index : Core.Type.t list -> int -> orig pos option

(** Whether two positions of one list are the same. *)
val equal : 'k pos -> 'k pos -> bool
