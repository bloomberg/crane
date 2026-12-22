(** Under [Loopify], a recursive action answering [unit] has [Ret tt] after
    its recursive call.  [p k ;; Ret tt] is [p k], so the call is a tail
    call and the action a loop.
    Expected: extracts under [CRANE_CHECK_IR]; [t] prints "xxx". *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Set Crane Loopify.
Module LoopifyUnitActionThenRetControlIr.
Fixpoint p (n : nat) : itree ioE unit :=
  match n with O => Ret tt | S k => print "x" ;; p k ;; Ret tt end.

Definition t : itree ioE nat := p 3 ;; Ret 1.
End LoopifyUnitActionThenRetControlIr.

Crane Extraction "loopify_unit_action_then_ret_control_ir" LoopifyUnitActionThenRetControlIr.
