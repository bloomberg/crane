(** A [fold_left] over [[1; n * n]] at a function-typed accumulator,
    passed to [twice], is reduced by one step: the rest of the list, not a
    value, is bound by a [let] around the remaining call.  The plan gave
    the accumulator's binder the flattened grouping,
    [fn(fn(bool)->nat, bool)->nat], since it walked a [let] argument
    without the grouping [twice]'s parameter gives the call, which
    lowering follows ([fn(fn(bool)->nat)->fn(bool)->nat]): a CRANE_CHECK_IR
    violation, and without the check a call of the accumulator with two
    arguments.  Ephyra round 42.  Expected: [t] is 2. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ReducedCallLetArgumentGrouping.

Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

Definition g (n : nat) : nat :=
  fold_left Nat.add
    (map (twice (fold_left (fun (acc : (bool -> nat) -> (bool -> nat)) (_ : nat) => acc) [1; Nat.mul n n]
                   (fun _ : bool -> nat => fun _ : bool => 1))
                (fun _ : bool => 0))
         [true; true]) 0.

Definition t : nat := g 3.

End ReducedCallLetArgumentGrouping.

Crane Extraction "reduced_call_let_argument_grouping" ReducedCallLetArgumentGrouping.
