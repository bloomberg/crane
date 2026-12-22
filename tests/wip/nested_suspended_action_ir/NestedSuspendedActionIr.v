(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the typed fit check.
    A function passes an action parameter on, inside another suspended action:
    [twice (twice m)].  The C++ is right with the check
    off.
    Found by cranefuzz round 57 (hand probe in round 57).
    Expected: extracts; [t] prints "xxxx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Module NestedSuspendedActionIr.
Definition twice (m : itree ioE unit) : itree ioE unit := m ;; m.
Definition four (m : itree ioE unit) : itree ioE unit := twice (twice m).

Definition t : itree ioE nat := four (print "x") ;; Ret 1.
End NestedSuspendedActionIr.

Crane Extraction "nested_suspended_action_ir" NestedSuspendedActionIr.
