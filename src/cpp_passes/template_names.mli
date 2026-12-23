(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Template parameters named for the reader, once nothing else will read
    them: a type class instance [_tcI<k>] after its class, [HashableI]; a
    function's type variable [T<n>], numbered by its place in the Rocq
    scheme, after the Rocq binder it comes from ([A], [K]), capitalised,
    or else numbered densely ([T3], the only one, becomes [T1]); the type
    of a function's callable parameter [F<k>] [F], then [G], ...; a name
    Crane invented ({!Base.Generated_name.role}) after its role, [CraneU0]
    as [U0], in any template head, a polymorphic lambda's included.  Each
    name is clear of the declaration's other parameters and of those of the
    scopes around it, and an invented or callable one also of every name the
    declaration writes.  A polymorphic lambda's parameter spelled as one of
    the templates around it is renamed too, [X] as [X0]: C++ lets none hide
    another.  A struct's own variables are left as they are, since
    its member functions declare theirs beside them, and so are those of a
    function emitted into an inductive's struct, whose variables this pass
    does not see.  Every occurrence in
    the declaration -- its head, its constraint, its body, out-of-line
    definitions -- is renamed with it.

    One of the per-declaration passes of {!Pipeline}, run through
    {!Erasure}, before {!Own_members}, which reads the names it settles. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
