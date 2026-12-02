(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** In a struct's own body, a type it declares is named bare: the struct
    template [List<A>] names its constructor [Cons] where it is
    [typename List<A>::Cons] elsewhere, the struct's own name at its own
    parameters being in scope there (the injected class name).  Only at
    exactly those parameters -- [List<B>::Cons] is another struct's member
    -- and not in a member defined out of line.

    A pass of {!Pipeline}, after {!Template_names}, which settles the names
    of the template parameters the comparison reads. *)

val transform_decl : Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
