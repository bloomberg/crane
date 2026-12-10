(** Crane bug: [twice] given a [match] whose branches are a lambda and a
    partial application ([nth_or [] m]), all under an [if] that is the
    scrutinee of an outer [match], fails the IR check: "typed fit,
    destination, unrelated, fn <- closure".  The C++ Crane prints without
    the check is right ([t = 12]).  The [if] in the scrutinee is needed:
    the same [twice] call matched on directly, returned, or with [option]
    elements passes; [sum nat nat] or [sum _ Z] elements fail.
    Found by cranefuzz (round 46, FZ_SEP mode, seed 46007).
    Expected: extraction passes [CRANE_CHECK_IR] and [t = 12]. *)
From Crane Require Import Mapping.NatInt.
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
