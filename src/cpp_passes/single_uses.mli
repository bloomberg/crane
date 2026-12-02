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
    [cons(arr[i], ...)]): one copy where there were a copy and a move, or a
    value an operation mapping's structured body makes, a call or a
    construction ([std::make_shared<T>(..)]), declared at the operation's
    result type.

    A variable declared by value at the return type and returned by the
    very next statement is the value returned: [uint64_t v = 5; return v;]
    is [return 5;], and the value initialises the result as it did the
    variable -- not a variable moved from, whose [return std::move(z);]
    would keep [z] from being the result.  An expression this nests deeper
    than a compiler parses is split again by {!Erasure.flatten_depth}, which runs
    after it.

    One of the per-declaration passes of {!Pipeline}, run through
    {!Erasure}. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
