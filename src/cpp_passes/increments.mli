(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A statement stepping a local by one is the step: [x = x + 1;] is
    [++x;] and [x = x - 1;] is [--x;], each operator one a mapping's
    structured body or a successor's build or field wrote
    ({!Cpp_ir.Grammar.Unary_operator.Increment}).  Only as a statement: the
    value of a step is never read.

    The last pass of {!Pipeline} to rewrite statements, so that no pass
    after it asks what a step assigns. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
