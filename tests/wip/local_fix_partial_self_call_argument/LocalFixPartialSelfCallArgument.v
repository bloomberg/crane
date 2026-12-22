(** Crane bug: compile error, "variable 'go' declared with deduced type
    'auto' cannot appear in its own initializer".  A local fixpoint passes
    itself, applied to some of its arguments, as the function argument of its
    own tail call: [go r (go r a) (n + x)].  The tail call becomes a loop and
    [go] a plain [auto] lambda, but the closure built for the argument still
    calls [go].  As a top-level fixpoint it compiles.
    Found by cranefuzz round 56 (FZ_MORE).
    Expected: compiles; [t = 9]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module LocalFixPartialSelfCallArgument.
Definition f (l : list nat) : nat :=
  let fix go (l : list nat) (a : nat -> nat) (n : nat) {struct l} : nat :=
    match l with
    | [] => a n
    | x :: r => go r (go r a) (n + x)
    end in
  go l S 3.

Definition t : nat := f [1; 2].
End LocalFixPartialSelfCallArgument.

Crane Extraction "local_fix_partial_self_call_argument" LocalFixPartialSelfCallArgument.
