(** Crane bug: use after free; the program ends in an uncaught
    [std::bad_variant_access].  With lists mapped to [std::deque], [f] is a
    member function of [d] and its tail call is a loop over [const d *cur].
    The pattern [_ :: y :: _] copies the tail into a local deque, and the loop
    keeps the address of an element of that copy past the end of its scope:
      std::deque<d> l0 = std::deque<d>(.. begin() + 1, .. end());
      const d &y = l0.front();
      cur = &y;
    On the first element ([y :: _]) there is no copy, and it runs.  The type
    [e] must come first: without it [f] is a function outside [d] that calls
    itself, and it runs.
    Found by cranefuzz round 56 (FZ_ADT, DequeList).
    Expected: runs; [t = 42]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module DequeMethodRecursionDanglingTail.
Inductive e : Type := E : e | F : nat -> e.
Inductive d : Type := K : list d -> nat -> d.

Fixpoint f (t : d) (a : nat) : nat :=
  match t with
  | K l n => match l with _ :: y :: _ => f y (a + n) | _ => a * 5 + n end
  end.

Definition t : nat := f (K [K [] 1; K [K [] 5; K [] 7] 4] 3) 0.
End DequeMethodRecursionDanglingTail.

Crane Extraction "deque_method_recursion_dangling_tail" DequeMethodRecursionDanglingTail.
