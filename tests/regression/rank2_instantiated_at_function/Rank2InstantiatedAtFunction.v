(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Polymorphic functions taken as arguments and instantiated at function
    types: the generic lambda groups its arguments as its own type does,
    whatever it is instantiated at, so [b (nat -> nat) f S 0] is
    [b(tag, f, S)(0)]; the tag alone gives the variable; and a generic
    lambda's variable does not hide the one of the template around it.
    Expected: compiles; [t1 = 4], [t2 = 14], [t3 = 5], [t4 = 6], [t5 = 9], [t6 = 8], [t7 = 9], [t8 = 16], [t9 = 9], [t10 = 8], [t11 = 9], [t12 = 9]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2InstantiatedAtFunction.

Definition church : Type := forall X : Type, (X -> X) -> X -> X.
Definition two : church := fun X f x => f (f x).
Definition three : church := fun X f x => f (f (f x)).
Definition app (h : nat -> nat) : nat := h 2.

(** More arguments than the variable's quantifier takes. *)
Definition at_fn (b : church) : nat := b (nat -> nat) (fun f x => f (f x)) S 0.
Definition at_binary (b : church) : nat :=
  b (nat -> nat -> nat) (fun f x y => f y x + 1) (fun x y => x * 2 + y) 1 5.
Definition t1 : nat := at_fn two.
Definition t2 : nat := at_binary three.

(** As many, answering a function: bound, passed, mapped, or given some of
    its own arguments. *)
Definition bound (b : church) : nat := let h := b (nat -> nat) (fun f x => f (f x)) S in h 1.
Definition passed (b : church) : nat := app (b (nat -> nat) (fun f x => f (f x)) S).
Definition mapped (b : church) : nat :=
  fold_left Nat.add (map (b (nat -> nat) (fun f x => f (f x)) S) [0; 1]) 0.
Definition given_some (b : church) : nat :=
  app (b (nat -> nat -> nat) (fun f x y => f y x) (fun x y => x * 3 + y) 2).
Definition t3 : nat := bound two.
Definition t4 : nat := passed two.
Definition t5 : nat := mapped two.
Definition t6 : nat := given_some three.

(** Exponentiation: an instance given to another, under a quantifier of its
    own, twice over, and chosen by a condition. *)
Definition exp (a b : church) : church := fun X => b (X -> X) (a X).
Definition exp2 (a b c : church) : church := fun X => c ((X -> X) -> X -> X) (b (X -> X)) (a X).
Definition exp_if (a b : church) (c : bool) : church :=
  fun X => b (X -> X) (if c then a X else fun f => f).
Definition nested : church := exp (fun X f x => f (f x)) three.
Definition t7 : nat := exp three two nat S 0.
Definition t8 : nat := exp2 two two two nat S 0.
Definition t9 : nat := exp_if three two true nat S 0.
Definition t10 : nat := nested nat S 0.

(** The variable itself a parameter, and two variables. *)
Definition id_at (h : forall X : Type, X -> X) : nat := h (nat -> nat) (h nat) 4 + h (nat -> nat -> nat) Nat.add 2 3.
Definition const_at (h : forall X Y : Type, X -> Y -> X) : nat := h (nat -> nat) nat S 9 3 + app (h nat nat 5).
Definition t11 : nat := id_at (fun X x => x).
Definition t12 : nat := const_at (fun X Y x _ => x).

End Rank2InstantiatedAtFunction.

Crane Extraction "rank2_instantiated_at_function" Rank2InstantiatedAtFunction.
