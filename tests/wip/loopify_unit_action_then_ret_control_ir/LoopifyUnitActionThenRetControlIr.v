(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the control
    lowering check: "a loop the plan commits to was left as generated".  With
    [Set Crane Loopify], a recursive action answering [unit] has [Ret tt] after
    its recursive call.  The C++ is right with the check off.
    Found by cranefuzz round 57 (FZ_EFF, FZ_CENSUS).
    Expected: extracts; [t] prints "xxx". *)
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
