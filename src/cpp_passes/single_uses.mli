(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A value bound to a variable only to be moved into the statement after
    it is computed there: [List<bool> bs = std::move(_result); _result =
    cons(b, std::move(bs));] is [_result = cons(b, std::move(_result));],
    and [List<A> vs = elems(a); return std::make_pair(n, std::move(vs));]
    returns [std::make_pair(n, elems(a))].  Only where the variable is used
    once, in the very next statement, as the operand of a move, at a place
    that is always evaluated (not inside a lambda, a conditional, [&&] or
    [||]), every other operand evaluated with it is free of effects and
    shares with the value no variable either of them moves -- so no order of
    evaluation changes, and no read meets a move it would have preceded --
    and its declared type is the type of the
    value ([auto], or a value whose type is recorded and the same): nothing
    converts it at the binding.  The value is itself moved or a call's
    result, which a move's operand may be, or an element a pure operation
    reads out of a view ([T x = arr[i]; ... cons(std::move(x), ...)] is
    [cons(arr[i], ...)]): one copy where there were a copy and a move.  An expression this nests deeper
    than a compiler parses is split again by {!Erasure.flatten_depth}, which runs
    after it.

    One of the per-declaration passes of {!Pipeline}, run through
    {!Erasure}. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
