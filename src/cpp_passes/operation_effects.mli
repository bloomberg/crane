(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Whether evaluating an expression may do something an evaluation order
    could reveal, or dropping it could lose: it calls an operation mapping
    that is not a [PureOperation].  The rest of what Crane generates is the
    value of a Rocq term, which has no effect to order: the monads sequence
    theirs by statements.  A legacy mapping has no contract to read; it is
    taken as pure, as legacy lowering always took it.

    A lambda's body is not evaluated where the lambda is written, but it is
    where the lambda is called in place ([[&]() { ... }()]): an immediately
    invoked lambda has the effects of its body's statements, and of its
    arguments.  Statements an expression holds are searched too.

    Read by {!Shared_args} (which arguments to order or keep) and
    {!Local_storage} (which initialiser to drop). *)

val may_have_effect : Cpp_ir.Lowered.Expr.t -> bool
