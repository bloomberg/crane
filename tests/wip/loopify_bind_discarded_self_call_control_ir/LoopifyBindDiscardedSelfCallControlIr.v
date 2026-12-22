(** Crane bug: under [CRANE_CHECK_IR=1] extraction stops in the control IR
    check: "the calls the machine of .. is entered by are not its Continues".
    [Loopify]; a recursive action calls itself in the action of a [bind] with
    more to do there, [p k ;; Ret 1], and again in tail position.  The two calls in one
    sequence are accepted, and so is the pure program.  The C++ is right with the
    check off.
    Found by cranefuzz round 58 (FZ_EFF, FZ_CENSUS).
    Expected: extracts; [t] prints "zzzz" and answers 1. *)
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
