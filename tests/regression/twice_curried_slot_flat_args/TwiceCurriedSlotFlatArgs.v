(** Ephyra round 31: a partial application [pick true h] passed where
    [twice]'s callable parameter is deduced, at a function type whose
    argument is itself a function.  The inner [twice] writes its type
    argument curried, as the outer slot states it; [pick] is written at the
    same grouping, its eta parameter takes it, and [h] is adapted to it.
    Expected: [d = 4]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module TwiceCurriedSlotFlatArgs.

Definition pick {A : Type} (b : bool) (x y : A) : A := if b then x else y.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition h (_ : nat -> nat) : nat -> nat := fun _ => 4.
Definition d : nat := (twice (twice (pick true h) h) (fun _ : nat => 5)) 3.

End TwiceCurriedSlotFlatArgs.

Crane Extraction "twice_curried_slot_flat_args" TwiceCurriedSlotFlatArgs.
