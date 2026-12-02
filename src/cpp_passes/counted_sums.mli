(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A loop that adds a constant to a local once per count is the sum:
    [while (n != 0) { x = x + c; n = n - 1; }], [x] and [n] of unsigned
    integer types and [c] a literal, is [x = x + n * c;], and where [x] is
    declared right before the loop, [T x = b;], its initialiser is
    [b + n * c], returned at once where the loop is followed by [return x;]
    and [x]'s type is no narrower than [n]'s.  Both are taken modulo the width of [x]'s type, so the sum
    is the loop's at every count.  [n] is left zero where anything after the
    loop could read it.

    A pass of {!Pipeline}, once the mappings are instantiated: the addition
    a successor's mapping writes is an operator by then.  Before
    {!Erasure.propagate_copies}, which reads [T x = n;] as the copy it is. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
