(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Every type abstraction's variable named.  Inside a
    {!Core.Expr.Type_lambda} an annotation reads the abstraction's variable
    as a {!Core.Type.Bound}, by its distance, which only a reader tracking
    the abstractions around the annotation can resolve.  This pass, among
    the normalize passes after eta-expansion, gives each abstraction a name
    -- its Rocq binder's, [T] where it has none, fresh against the
    abstractions around it and never a positional template parameter's
    spelling -- records it as the abstraction's binder, and writes every read
    of the variable in the body as {!Core.Type.Skolem} of that name.  Past
    it, a [Bound] is read only under a quantifier of its own type, and every
    reader -- planning and lowering alike -- spells an abstraction's variable
    as the template parameter of its generic lambda without knowing where it
    stands. *)

(** The program with every type abstraction's variable named. *)
val structure : Core.Program.t -> Core.Program.t
