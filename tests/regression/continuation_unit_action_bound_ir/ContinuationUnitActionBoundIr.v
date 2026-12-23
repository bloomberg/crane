(** A polymorphic function in continuation-passing style binds an action and
    hands its answer to the continuation; it is used at an action answering
    [unit].
    Found by cranefuzz round 59 (hand probe).
    Expected: [t] prints "a" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module ContinuationUnitActionBoundIr.
Definition cont (A : Type) : Type := (A -> itree ioE nat) -> itree ioE nat.

Definition clift {A : Type} (m : itree ioE A) : cont A :=
  fun k => x <- m ;; k x.

Definition t : itree ioE nat := clift (print "a") (fun _ => Ret 1).
End ContinuationUnitActionBoundIr.

Crane Extraction "continuation_unit_action_bound_ir" ContinuationUnitActionBoundIr.
