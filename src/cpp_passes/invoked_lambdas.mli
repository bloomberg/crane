(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A lambda invoked where a statement stands, written as its statements.

    Lowering computes a value that takes statements inside a lambda it
    invokes in place, [[&]() { ...; return e; }()].  Where a statement does
    nothing but give that value away, the lambda's statements can stand for
    it:

    - [return L();] is the body, whose [return]s are the function's: where
      the lambda declares no result type, or the function's own.  A lambda
      around it that deduces its result, from that [return] alone, declares
      the type [L] does;
    - [T x = L();] is the body with [T x = e;] for its [return e;], where
      that is its one [return] and its last statement.  A body that returns
      [x]'s own value from a variable of [x]'s type declares [x] in its
      place.  A body returning on several paths declares [T x;] first and
      assigns it on each: where [T] is stated, and not a reference or
      constant.  Likewise [x = L();], and [auto [a, b] = L();] of a body
      with one [return];
    - [L();] is the body, its [return]s dropped;
    - in a larger expression, [return L() + 1;], a body with one [return]
      stands ahead of the statement where [L] is what the statement
      evaluates first.

    A path that returns out of a loop, or out of the middle of a match, ends
    the lambda alone, so such a body stays one unless it is returned.

    The body's variables join the block the statement is in: one whose name
    the block has, or reads after the statement, is renamed.  They live to
    the block's end rather than the statement's, which nothing generated
    observes: what must be released sooner is in a block of its own.

    A pass of {!Pipeline}: after the mappings are instantiated and their
    statements placed, so that a match on a mapped type is the [if] it is
    written as, and before {!Branch_tails.flatten_exits} and what decides
    the captures of the lambdas left. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
