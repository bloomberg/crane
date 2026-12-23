(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** What the branches of a conditional end with, written once.

    {!drop_trailing_returns}: a [return;] that ends a function's body is
    where control goes anyway.  Lowering writes one at the end of every
    branch of a [void] function -- [if (c) { ...; return; } else { return; }]
    -- and a [return;] that is the last statement of the body, or of a branch
    of a conditional or a match that is -- or of a custom match whose
    template ends with its one branch, a pair taken apart -- is dropped.  A branch that would be
    left empty keeps its [return;] -- an early exit reads better than an
    empty branch -- except an [else] branch, which is then not written.

    {!hoist_common_suffixes}: when both branches of an [if] end with the same
    statements, those statements run after the [if] whichever branch is
    taken, and are written there once -- Loopify's [i = (i + 1);] at the end
    of each branch of a loop's body.  Only plain statements move (an
    assignment or an expression), so no [return], [break], [continue] or
    [throw] changes where it jumps from, and only those reading no variable
    either branch declares, so none leaves its variable's scope.  A [then]
    branch left empty takes the [else] branch's place under the negated
    condition, where that is written plainly ([==] for [!=], a variable's
    negation); otherwise nothing is hoisted.

    {!flatten_exits}: an [else] branch after a [then] branch control never
    runs past the end of -- it returns, throws, continues, breaks, or ends
    with a conditional all of whose branches do -- runs exactly when the
    [then] branch does not, so its statements follow the [if] in the
    enclosing block: [if (c) { return; } else { ... }] is [if (c) { return;
    } ...].  Only where no name changes meaning: the branch declares
    nothing at its top level, or the [if] ends its block and every
    declaration of each name the branch declares is in the branch (none
    is a parameter, a sibling's, or an enclosing block's, which it would
    then redeclare or shadow).  Likewise a match of two constructors on a
    variant read through a local or the receiver, whose first branch never
    falls through: it tests the first constructor alone, with nothing to do
    otherwise, and the second branch -- its bindings and its statements --
    follows in the enclosing block, a match of that constructor alone:
    [if (std::holds_alternative<Nil>(l.v())) { return d; } const auto &[x,
    xs] = std::get<Cons>(l.v()); ...].

    {!order_branches}: a match of two constructors, exhaustive, tests the
    one whose branch never falls through where the other's may -- so that
    {!flatten_exits} writes the other after it -- and otherwise the one
    whose branch reads none of what it binds where the other's does: the
    constructor tested is the one no [std::get] follows.

    {!choose_returns}: a block ending [if (c) return a; return b;], or [if
    (c) return a; else return b;], returns [c ? a : b] where [a] and [b]
    are prvalues of one stated type -- a call's result or a mapping's -- and
    each small.  A branch binding a mapped type's field it reads once in the
    value it returns, [const A &x = *o; return f(x);], returns the value
    with the field's read in its place: the binding only names a read of
    the scrutinee the test held of.  Where [a] and [b] are [true] and
    [false], it returns [c], or its negation ({!negation}) for [false] and
    [true]: where [c] is a [bool] (a comparison, a connective), or the
    return type is stated (a function's, a lambda's declared one) and [c] a
    mapped type's test of a constructor, which converts to the [bool]
    returned as it did to the condition.

    Passes of {!Pipeline}, run through {!Erasure} after the mappings are
    instantiated: a match on a [bool] is a custom match until then, and
    only its instantiation makes it the [if] these passes read. *)

(** The tail of a function's body without the [return;] control reaches its
    end with. *)
val drop_tail : Effects.t -> Cpp_ir.Lowered.Stmt.t list -> Cpp_ir.Lowered.Stmt.t list

val drop_trailing_returns : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
val hoist_common_suffixes : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
val order_branches : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
val flatten_exits : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
val choose_returns : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t

(** The negation of the condition [c], where it is written plainly: an
    equality flipped, a negation dropped, a variable negated, and one
    constructor's test of a mapped type of two constructors the other's,
    each view's test recognising its constructor. *)
val negation : Cpp_ir.Lowered.Expr.t -> Cpp_ir.Lowered.Expr.t option
