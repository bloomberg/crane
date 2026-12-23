(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A local lambda whose [unit] answer nothing reads answers nothing.

    [auto f = [&]() { std::cout << "a"; return std::monostate{}; };], every
    use of which is the statement [f();], returns [void]: what its [return]s
    evaluate runs nothing and is dropped.  Lowering gives a callable the
    answer its type says, [unit] being a value there
    ([docs/Design-Principles.md]); only the uses say no one takes it.

    A [return g();] is then the statement [g();].  The lambda may be declared
    [auto], or as a [crane::fn] answering [unit], which then answers [void].

    A lambda with any other use -- passed on, stored, its answer read -- is
    left as it is, and so is one answering another type, one that calls
    itself, or one a [return] of which computes something other than a
    call.

    A pass of {!Pipeline}: after {!Invoked_lambdas}, which may place the
    uses, and before {!Branch_tails.flatten_exits} and the captures, which
    then see what the body still names. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
