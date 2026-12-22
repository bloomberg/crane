(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the control
    lowering check: "a loop the plan commits to was left as generated".
    [Loopify]; a function answering [unit] calls itself twice, the second time
    in tail position.  With an inductive type of one constructor in place of
    [unit], the check accepts.  A recursive action, [p k ;; p k], fails in the same
    way.  The C++ is right with the check off.
    Found by cranefuzz round 58 (FZ_EFF, FZ_CENSUS).
    Expected: extracts; [t = 1]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.

Set Crane Loopify.
Module LoopifyUnitTwoSelfCallsControlIr.
Fixpoint p (n : nat) : unit :=
  match n with
  | O => tt
  | S k => match p k with tt => p k end
  end.

Definition t : nat := match p 2 with tt => 1 end.
End LoopifyUnitTwoSelfCallsControlIr.

Crane Extraction "loopify_unit_two_self_calls_control_ir" LoopifyUnitTwoSelfCallsControlIr.
