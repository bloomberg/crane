(** [Loopify] under [CRANE_CHECK_IR=1]: a recursive action calls itself in
    the action of a [bind] that is itself a bind, [p k ;; Ret 1], and again
    in tail position.  The inner bind runs in a lambda invoked in place, so
    its call is no turn of the machine: the machine is entered by the tail
    call only, and its ControlIR agrees.  [t] prints "zzzz" and answers 1. *)
From Corelib Require Import PrimString.
From Crane Require Import Mapping.Std Mapping.Std.NatInt Monad.ITree Mapping.Std.IO.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.
Local Open Scope pstring_scope.
Local Open Scope itree_scope.

Set Crane Loopify.
Module LoopifyBindDiscardedSelfCallControlIr.
Fixpoint p (n : nat) : itree ioE nat :=
  match n with
  | O => print "z" ;; Ret 1
  | S k => (p k ;; Ret 1) ;; p k
  end.

Definition t : itree ioE nat := p 2.
End LoopifyBindDiscardedSelfCallControlIr.

Crane Extraction "loopify_bind_discarded_self_call_control_ir" LoopifyBindDiscardedSelfCallControlIr.
