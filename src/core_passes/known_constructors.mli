(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A match on a variable already known to hold one constructor is that
    constructor's branch.  Inside the branch of [match x with C a b => ...]
    that binds every field, [x] is [C a b]: a match on [x] there -- an
    inlined definition taking [x] apart again -- takes the branch for [C],
    its fields the variables the outer match bound, and drops the others.
    Only for an inductive of several constructors, whose other branches
    are dead; and only where each field the branch reads is bound outside
    at its type, or at a generic one -- an inlined definition's -- that a
    stated type instantiates.

    A returning branch that reconstructs the same native constructor from
    the original field binders can return the matched value directly.

    Among the core passes, after {!Modutil}, which inlines the definitions
    that bring such matches together. *)

(** The rewrite, over every definition of a structure. *)
val structure : Core.Program.extracted -> Core.Program.extracted
