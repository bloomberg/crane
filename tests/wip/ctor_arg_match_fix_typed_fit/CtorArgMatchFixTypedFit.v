(** Crane bug: a record constructor's argument is a [match] whose branch
    passes a local fix's [list nat] (with an accumulator) to [hd_or]; the
    IR check fails: "a value of type list nat put in a slot of type list
    r3 (destination, unrelated)": the inlined fix's result carries the
    constructor's type.  The C++ Crane prints without the check is right
    ([t = 7]).  [length] instead of [hd_or], a pair instead of the
    record, or a fix without the accumulator, pass.  Probably the same
    root as [let_lambda_projection_fix_typed_fit] (an enclosing type
    leaking onto an inlined local fix).
    Found by cranefuzz (round 47, FZ_GMP modes, seeds 47001/47002; not
    specific to GMP).
    Expected: extraction passes [CRANE_CHECK_IR] and [t = 7]. *)
From Crane Require Import Mapping.NatInt.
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
