(** Crane bug: compile error, "use of undeclared identifier 'T1'".  Under
    [Loopify] with [Mapping.DequeList], [f] rebuilds a cell of the parametric
    type [d] front to back, and the cell's empty [list (d A)] field is built
    at [d]'s own type variable, which has another name in [f]:
      std::make_shared<std::decay_t<decltype(std::deque<d<T1>>{})>>(
          std::deque<d<A>>{})
    With [list A] in place of [list (d A)], with a [d] that is not
    parametric, with the old list put back, or without [DequeList], it
    compiles.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: compiles; [t = 1]. *)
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
