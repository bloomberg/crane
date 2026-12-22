(** A local function takes an action and performs it twice: it takes it
    suspended, as a top-level function does.
    Expected: [t] prints "xx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module LocalClosureActionParameter.
Definition t : itree ioE nat :=
  let w := fun m : itree ioE unit => m ;; m in
  w (print "x") ;; Ret 1.
End LocalClosureActionParameter.

Crane Extraction "local_closure_action_parameter" LocalClosureActionParameter.
