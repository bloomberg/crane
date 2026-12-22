(** Crane bug, under [CRANE_CHECK_IR] only: extraction of [sumn] fails with
      Crane IR check (typed fit): destination, box, a closure put in a slot
      of type [nary]
    [nary n] is [nat -> ... -> nat] with [n] arguments, computed by a
    fixpoint, and [sumn] returns a lambda at it.  The C++ erases the lambda,
    [return crane_erase_fn([=](uint64_t x) { return sumn(m, acc + x); });],
    and is right without the check.
    Found by a hand probe of cranefuzz round 53.
    Expected: extracts; [t = 7]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module NaryFunctionFamilyTypedFit.
Fixpoint nary (n : nat) : Type :=
  match n with O => nat | S m => nat -> nary m end.

Fixpoint sumn (n acc : nat) : nary n :=
  match n with O => acc | S m => fun x => sumn m (acc + x) end.

Definition t : nat := sumn 2 0 3 4.
End NaryFunctionFamilyTypedFit.

Crane Extraction "nary_function_family_typed_fit" NaryFunctionFamilyTypedFit.
