(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Copies of a local, propagated: [T x = y;], where [x] and [y] are
    variables declared once by value at a type copied as its bits
    ({!Plain_moves.bit_copied}), is dropped, and what follows reads [y] for
    [x], where that reads the same value: nothing after the copy writes [x]
    or takes its address, and [y] is written, if at all, by a statement of
    the same list after which nothing reads [x] -- [uint64_t y_ = y; x =
    y_; y = x_ + y_;] is [x = y; y = x_ + y;].  A lambda reading [x] is
    left alone where [y] is written after it: it may run after the write.
    Scalar replacement leaves such copies: [uint64_t x1 = r1;] for a read of
    a reference kept in a local.

    One of the per-declaration passes of {!Pipeline}, run through
    {!Erasure}. *)

val decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
