(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A list written out in full -- a chain of a list-shaped inductive's
    constructors ({!Core_plan.List_shape}) ending in the one without fields,
    each element free of variables -- built by the inductive's list factory
    from its elements: [List<uint64_t>::of({5, 4, 3, 2})] rather than
    [List<uint64_t>::cons(5, List<uint64_t>::cons(4, ...))], one line
    rather than a staircase, and an initialiser nested no deeper than an
    element however long the list.  A chain of fewer than three elements
    stays as it is written.

    The elements are copied out of the initialiser list, which is why each
    must be free of variables: none is a value the chain would have moved.

    One of the per-declaration passes of {!Pipeline}, run before
    {!Erasure.flatten_depth}, which a long list then no longer needs. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
