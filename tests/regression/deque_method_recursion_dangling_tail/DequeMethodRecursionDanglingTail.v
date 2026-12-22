(** With lists mapped to [std::deque], the pattern [_ :: y :: _] copies the
    tail into a deque of the turn's own, and [y] lies in that copy.  A
    member function recursing on [y] is no loop over [const d *cur], which
    would point into the copy past the end of its scope: it calls itself.
    The type [e] comes first so that [f] is a member function of [d].
    Expected: [t = 42]. *)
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
