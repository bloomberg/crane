(** Regression: [twice] given a [match] whose branches are a lambda and a
    partial application ([nth_or [] m]), under an [if] that is the
    scrutinee of an outer [match].  The scrutinee was lowered under the
    enclosing function's return type ([nat]), which reached [twice]'s
    function argument as [fn(nat)->nat] and failed the IR check (typed fit,
    destination, unrelated, fn <- closure).  A scrutinee is now lowered
    under the type matched ([sum nat nat]), and [t = 12].
    Found by cranefuzz (round 46, FZ_SEP mode, seed 46007). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module IfScrutineePartialClosureTypedFit.
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).
Definition nth_or {A : Type} (l : list A) (n : nat) (d : A) : A := nth n l d.

Definition f (b : bool) : nat :=
  match (if b
         then twice (match 10 with
                     | O => fun _ : sum nat nat => inr 0
                     | S m => nth_or [] m
                     end) (inl 0)
         else inr 0) with
  | inl _ => 1
  | inr _ => 2
  end.

Definition t : nat := f true * 10 + f false.
End IfScrutineePartialClosureTypedFit.

Crane Extraction "if_scrutinee_partial_closure_typed_fit" IfScrutineePartialClosureTypedFit.
