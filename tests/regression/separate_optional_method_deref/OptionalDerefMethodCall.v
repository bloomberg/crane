(** Regression: [low] is a method of [d], defined in another file
    (OptionalDerefTy.v) under Separate Extraction. A match on an option
    whose Some branch wraps the method call in a constructor and whose
    None branch is a call becomes a ternary; the call's receiver, the
    dereferenced optional, must be parenthesised since member access
    binds tighter than unary star. Expected: [f = Some 3]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From CraneTestsRegression.separate_optional_method_deref Require Import OptionalDerefTy.
Definition pick (n : nat) : option d := match n with 0 => None | S k => Some (D n) end.
Definition pick2 (n : nat) : option nat := Some n.
Definition g (n : nat) : option nat := match pick n with Some x => Some (low x) | None => pick2 n end.
Definition f : option nat := g 3.
Crane Separate Extraction f.
