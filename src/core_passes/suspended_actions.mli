(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** An action held as a value is held suspended.  An action -- a computation
    in a monad run where it is evaluated, an erased [itree] -- is performed
    where its C++ is evaluated, so a value of one is performed before
    anything decides to run it: [when b t] with [when b t := if b then t else
    Ret tt] ran [t] when [b] was false.

    So a type has two readings.  As the type of what evaluating a term gives
    -- a definition, a function's result, a class's method -- an action is
    [M A], performed there.  As the type of a value -- a parameter, a let's
    binder, a constructor's field, a type argument ([list (itree E A)]) -- it
    is [unit -> M A].  Where a term of the one stands for the other it is
    converted: an action passed or stored is written [fun _ => a], a held one
    that is run [a tt], and a function whose parameters or result differ so
    is eta-expanded.  A type variable instantiated at an action is a value of
    the declaration's, and suspended.

    What the C++ of is written by hand keeps the reading its text has: a
    mapped operation, a mapped inductive's constructors, and the variable a
    mapped operation only answers ([mk_thread]'s [B] in [(A -> B) -> A ->
    ..]), whose action the call performs.

    Decided by declared types alone, so every unit agrees: the pass rewrites
    the inductives' fields, the aliases, the definitions with their bodies,
    the signatures, and the types {!Base.Table} records of them.  Among the
    core passes, before {!Modutil} inlines and simplifies. *)

(** The rewrite, over a whole structure. *)
val structure : Core.Program.extracted -> Core.Program.extracted
