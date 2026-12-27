(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Refuses a program using an operation its mapping declares [Unsupported],
    as [Monad.ITree] does [interp]: an extraction error naming the operation
    and the definition it is used in, and saying why.  Run on the program
    left once unused definitions are pruned and applications reduced: a
    [case_] at plain functions, reduced to its branches, is no use. *)
val structure : 'p Core.Program.at -> unit
