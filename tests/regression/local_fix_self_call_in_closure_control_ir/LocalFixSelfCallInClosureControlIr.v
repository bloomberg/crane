(** A local fixpoint calls itself in tail position with a closure that calls
    it too: [go r (fun n => go r a + n)].  It is no loop, by a decline
    [CRANE_CHECK_IR] accepts.
    Next to [local_fix_partial_self_call_argument], whose argument is a
    partial application instead of a closure.
    Expected: extracts under the check; [t = 5]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LocalFixSelfCallInClosureControlIr.
Definition f (l : list nat) : nat :=
  let fix go (l : list nat) (a : nat -> nat) {struct l} : nat :=
    match l with
    | [] => a 1
    | x :: r => go r (fun n => go r a + n)
    end in
  go l S.

Definition t : nat := f [1; 2].
End LocalFixSelfCallInClosureControlIr.

Crane Extraction "local_fix_self_call_in_closure_control_ir" LocalFixSelfCallInClosureControlIr.
