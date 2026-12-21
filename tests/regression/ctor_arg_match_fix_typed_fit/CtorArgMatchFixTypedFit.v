(** Regression: a record constructor's argument is a [match] whose branch
    passes a local fix's [list nat] (with an accumulator) to [hd_or].  A
    record field was lowered under the enclosing function's return type
    ([r3]), so the branch's [hd_or] call took [A := r3] from it and the
    inlined fix's result was put in a [list r3] slot, failing the IR check
    (typed fit, destination, unrelated).  A record field now returns its
    own value, as a constructor argument does: [hd_or] is instantiated at
    [nat] and [t = 7].
    Found by cranefuzz (round 47, FZ_GMP modes, seeds 47001/47002). *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module CtorArgMatchFixTypedFit.
Record r3 : Type := mkr3 { ra : nat; rb : list nat; rc : bool }.
Definition hd_or {A : Type} (d : A) (l : list A) : A :=
  match l with [] => d | x :: _ => x end.

Definition f (o : option nat) : r3 :=
  mkr3 (match o with
        | Some h =>
            hd_or h (let fix go (l : list bool) (acc : list nat) {struct l} : list nat :=
                       match l with [] => acc | _ :: _ => [] end in go [] [])
        | None => 0
        end) [] true.

Definition t : nat := ra (f (Some 7)).
End CtorArgMatchFixTypedFit.

Crane Extraction "ctor_arg_match_fix_typed_fit" CtorArgMatchFixTypedFit.
