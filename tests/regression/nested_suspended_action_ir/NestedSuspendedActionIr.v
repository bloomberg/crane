(** A function passes an action parameter on, inside another suspended
    action: [twice (twice m)].
    Expected: extracts under [CRANE_CHECK_IR]; [t] prints "xxxx". *)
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
