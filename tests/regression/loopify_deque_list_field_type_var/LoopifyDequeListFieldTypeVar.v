(** Under [Loopify] with [Mapping.DequeList], [f] rebuilds a cell of the
    parametric type [d] front to back; the cell's empty [list (d A)] field
    is built at [f]'s own type variable.  [t = 1].  cranefuzz round 55
    (FZ_ADT). *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Import Mapping.DequeList.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Set Crane Loopify.
Module LoopifyDequeListFieldTypeVar.
Inductive d (A : Type) : Type := E : d A | K : list (d A) -> d A -> d A.
Arguments E {A}.
Arguments K {A}.

Fixpoint f {A : Type} (t : d A) : d A :=
  match t with K _ a => K [] (f a) | E => E end.

Definition t : nat :=
  match f (K [E (A := nat)] E) with K _ _ => 1 | E => 2 end.
End LoopifyDequeListFieldTypeVar.

Crane Extraction "loopify_deque_list_field_type_var" LoopifyDequeListFieldTypeVar.
