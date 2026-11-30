(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether evaluating an expression may have an effect: do something an
    order of evaluation could reveal, or dropping the expression could lose.
    The one model every finishing pass that drops, reorders or duplicates an
    evaluation reads ({!Shared_args}, {!Local_storage}, {!Dead_stores},
    {!Single_uses}, {!Branch_tails}).

    The value of a Rocq term has no effect; what has one is an action -- a
    computation in a monad Crane runs directly rather than building as a
    tree -- and an operation mapping that says so.  So an
    expression may have an effect iff it

    - calls a global, a method or a mapping's text that {!callee} classifies
      {!Effectful};
    - invokes a lambda in place ([[&]() { ... }()]) whose body's statements,
      or whose arguments, may have one;
    - calls a function value -- a local, a field, a member, an erased or
      tolerant callable -- in a declaration whose type says one may run an
      action ({!of_decl});
    - has a subexpression, or holds a statement, that may.

    Nothing at a function value's call says what it does: its C++ type is an
    [F0] or a [std::function], alike for a function returning [int] and one
    returning an [IO int] run directly.  What does say is the Core type of
    the declaration the call is in: a function value its body can call is a
    parameter of a type that type mentions, a value of a global classified
    by {!callee}, or a lambda the body builds, and a body whose type
    mentions no action has none to run.

    A lambda not called where it is written evaluates nothing of its body
    there.  A constructor, a factory, an allocation and Crane's runtime
    helpers compute a value.  An [Abort] throws, but only where Rocq reached
    something unreachable or an axiom, which no evaluation the passes keep
    may skip to: it is taken as no effect. *)

(** What calling a callee does beyond computing its result. *)
type call =
  | Pure  (** a value: dropped, moved or repeated alike *)
  | Effectful  (** a computation to run once, in its place *)

(** What a declaration says of the function values its bodies call. *)
type t

(** The classification of a function value's call in the bodies of [d]:
    {!Pure} where every function, method and global variable [d] defines
    runs no action, and [d] defines one; {!Effectful} otherwise.  A body
    runs none where the Core type registered for what it defines mentions
    no action -- not as a domain, a codomain, a type argument, or
    inside an alias's expansion; a helper lifted out of a definition, which
    has no registered type, is read by that definition's
    ({!Base.Lifted.origin}); a method naming no global is one Crane writes (a
    factory, an accessor, a conversion), which calls no function value of
    the program's.  A type variable is taken as a value; one applied, [M A],
    as possibly an action. *)
val of_decl : Cpp_ir.Lowered.Decl.t -> t

(** [callee fx r] classifies a call of [r] in the declaration [fx] was
    made of: {!Pure} for a constructor; a mapped operation's declared
    purity; for anything else, {!Effectful} exactly when its declared Core
    codomain is an action: a computation, seen through aliases
    ({!Base.Type_util.codomain_monad}), in a monad Crane runs directly --
    any but one kept as a tree ({!Core_plan.Effects.Reified}), whose
    computations are values.  A helper lifted out of a definition has no
    registered type: it is {!Effectful} where the definition's type mentions
    an action, read as {!of_decl} reads it; where no definition is recorded
    (a method's helper), it is the code of the declaration it is called
    from, and classified as that declaration's function values are.  Any
    other global with no registered type is {!Pure} only where it is an
    inline mapping's text, as legacy lowering always took one. *)
val callee : t -> Names.GlobRef.t -> call

(** Whether evaluating [e] may have an effect in the declaration [fx] was
    made of, by the model above. *)
val may_have_effect : t -> Cpp_ir.Lowered.Expr.t -> bool

(** [not (may_have_effect fx e)]: [e] may be dropped, evaluated again, or
    evaluated in another order. *)
val effect_free : t -> Cpp_ir.Lowered.Expr.t -> bool
