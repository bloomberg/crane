(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the typed fit
    check: a closure put in a slot of a function type (argument, unrelated).
    A polymorphic function in continuation-passing style binds an action and
    hands its answer to the continuation; it is used at an action answering
    [unit].  At [nat] the check accepts, and so it does in a pure program.  The C++
    is right with the check off.
    Found by cranefuzz round 59 (hand probe).
    Expected: extracts; [t] prints "a" and answers 1. *)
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
