(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Dead stores: a variable declared by value that nothing reads, only
    assigns, is not kept.  Each assignment to it goes -- [x = e;], or a
    mapping's store [%a0 = %a1] on it that scalar replacement left
    ({!Erasure.drop_local_derefs}) -- and so does its declaration, where it is a
    local; a parameter stays, unnamed by the printer as one nothing reads.
    What an assignment or an initialiser computes is still evaluated where
    it may have an effect ({!Effects.may_have_effect}): a call, of a
    function, method or function value, stays as a statement.  Anything
    else that may have an effect keeps the variable.

    Scalar replacement leaves such variables: a reference written and never
    read is a local only ever set, and a loop helper's parameter read only
    by such a write is only ever assigned.  A variable is its binder:
    binders that share a name (locals, parameters, a lambda's, a match's),
    each in its own scope, are told apart, so each local or parameter is
    dropped or kept on its own.  A variable bound otherwise than by a
    declaration or a parameter, or at a reference type, is left alone.  A body is a function's or a method's, or that of the
    lambda computing a variable's initialiser.

    One of the per-declaration passes of {!Pipeline}, run through
    {!Erasure}. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
