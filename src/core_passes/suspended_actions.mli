(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A parameter of a definition whose type is an action -- a computation in
    a monad run where it is evaluated, an erased [itree] -- takes it
    suspended, as [unit -> M A].  An action is performed where it is
    evaluated, so an action passed as it is would be performed before the
    call, whether or not the callee runs it: [when b t] with
    [when b t := if b then t else Ret tt] ran [t] when [b] was false.
    Suspended, each argument there is [fun _ => a], and each read of the
    parameter in the body runs it, [t tt], where the program performs it.

    Decided by the definition's type alone, so every unit agrees: each
    definition Crane writes the body of (not a mapping, a monad's operation,
    a projection or a constructor), its declared type, its body's binders,
    its declaration in a module type, and every use of it.  A use applied to
    fewer arguments is eta-expanded first, keeping its type as written.
    Among the core passes, before {!Modutil} inlines and simplifies. *)

(** The rewrite, over a whole structure. *)
val structure : Core.Program.extracted -> Core.Program.extracted
