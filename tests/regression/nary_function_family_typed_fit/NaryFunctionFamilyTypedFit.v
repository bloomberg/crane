(** A closure returned into a type family's box: [nary n] is
    [nat -> ... -> nat] with [n] arguments, computed by a fixpoint, so its
    C++ type is erased, and [sumn] returns a lambda at it.  The lambda is
    stored erased, [crane_erase_fn(...)], as the curried reads of [t] open
    it, and the return passes the [CRANE_CHECK_IR] typed fit check.
    Found by a hand probe of cranefuzz round 53.  [t = 7]. *)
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
