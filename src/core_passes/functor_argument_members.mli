(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A module passed to a functor has every member it declares, inline
    customs included.

    A functor becomes a class template constrained by its parameter's
    concept, and the concept asks the argument's struct for each member the
    parameter's module type declares.  An inline custom is written as its
    replacement text at every use and is no member of its module's struct,
    so [MSetList.Make OrdersEx.Nat_as_OT] under [Mapping.Std.NatInt] finds no
    [Nat::compare] or [Nat::eq_dec].  In a module some functor application
    takes as its argument, directly or through aliases, each monomorphic
    inline custom value, or fixpoint of them, becomes a declaration whose
    body is the custom applied to the member's parameters: a member
    forwarding to the replacement text.  The declaration has the custom's
    user name, so it is written at the member's name, under a canonical name
    no mapping knows; the custom it applies has the canonical name, which
    finds the mapping, under a user name of its own, so the body does not
    read as the member calling itself.  Every other use still names the
    custom.

    Among the core passes, after {!Instance_fields}. *)

(** The rewrite, over every module of a structure. *)
val structure : Core.Program.extracted -> Core.Program.extracted
