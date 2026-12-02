(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A member of its own struct named bare in a member's definition.

    The body of a member defined outside its struct's body is in the
    struct's scope, so a reference there to another member of the same
    struct needs no qualifier: [STHashTable::new_sized<K, A>(n)] in the
    definition of [STHashTable::new_] is [new_sized<K, A>(n)].  A reference
    is written bare ({!Cpp_ir.Expr.Own_member}) where the definition is a
    member of the struct of a module (its path names it alone, under the
    struct's scope, {!Core_plan.Scope_plan.of_declaration}), the global is a
    member of the same struct by its own name (not a mapping, not lifted to
    namespace scope, not a member of an eponymous record, not written through
    a collision wrapper) and no name the definition binds -- a template
    parameter, a parameter, a local or a lambda's parameter, anywhere in it
    -- or reads is its name, which would hide the member.

    A pass of {!Pipeline}, after {!Template_names}, which settles the names
    of the template parameters. *)

val decl : Unit_plan.Context.t -> Cpp_ir.Lowered.Decl.t -> Cpp_ir.Lowered.Decl.t
