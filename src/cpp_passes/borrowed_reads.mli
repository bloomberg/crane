(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A local copied out of storage a variable owns, read through a view, is
    a [const] reference to it while nothing can change that storage:
    [state s = *tbl.cell.get();] is [const state &s = *tbl.cell.get();].

    The read is a pure operation mapping whose text is a dereference of an
    argument it is given as a view and reads a component of ([read_ref]'s
    [*%arg(r)]): what the dereference denotes is that component, in the
    storage of the value the view was taken of.  That value is a path from
    a variable -- members, a pair's components, the view's own conversion
    -- so the storage lives as long as the variable holds it.

    The local is a reference where, up to the last statement that reads it,
    no expression may have an effect ({!Effects}) -- so no call writes the
    storage, through this variable or any alias of it -- and no lambda
    reads it, which could run later; and where, after it, neither the local
    nor the variable is assigned or moved from.  A value copied as cheaply
    as a reference ({!Ownership_ir.Region.worth_moving_cpp} false) is
    copied as it was.

    A pass of {!Pipeline}, once the mappings' texts are instantiated. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
