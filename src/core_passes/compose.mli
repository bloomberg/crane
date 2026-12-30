(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Fuse unary constructor-producing fixpoints into structural consumers
    when a complete, strict traversal can be expressed without building the
    intermediate value. Also combine two compatible structural folds and
    eliminate an intermediate when its consumer observes only the tag.
    Runs before occurrence assignment and recursion
    planning. *)
val structure : Core.Program.extracted -> Core.Program.extracted
