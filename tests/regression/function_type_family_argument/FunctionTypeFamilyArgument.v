(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A type constructor that answers a function type, [rd X := nat -> X],
    given where a function takes any constructor: the call records it as
    itself, so what the call returns, [H X] at [H := rd], is the function
    type it is, and can be applied.
    Expected: extracts under [CRANE_CHECK_IR]; [t1 = 14], [t2 = 1], [t3 = 68], [t4 = 6], [t5 = 113], [t6 = 21]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List PeanoNat.

Module FunctionTypeFamilyArgument.

Definition compose {F G H : Type -> Type}
  (a : forall X, F X -> G X) (b : forall X, G X -> H X) : forall X, F X -> H X :=
  fun X x => b X (a X x).
Definition one {F G : Type -> Type} (a : forall X, F X -> G X) : forall X, F X -> G X :=
  fun X x => a X x.

(** The element is what the function answers. *)
Definition rd (A : Type) : Type := nat -> A.
Definition later : forall X, rd X -> rd X := fun X r s => r (s + 2).
Definition t1 : nat := compose later later nat (fun s => s + 8) 2.
Definition t2 : nat := if compose later later bool (fun s => Nat.eqb s 6) 2 then 1 else 0.

(** The element is part of it. *)
Definition st (A : Type) : Type := nat -> A * nat.
Definition tick : forall X, st X -> st X := fun X m s => let (a, s') := m s in (a, S s').
Definition get : st nat := fun s => (s, s).
Definition t3 : nat := let (a, s) := compose tick tick nat get 6 in a * 10 + s.
Definition t4 : nat := fst (one tick nat get 6).

(** The call's result kept, and given to a function that takes the family. *)
Definition run {A : Type} (f : A -> nat) (m : st A) (s : nat) : nat :=
  let (a, s') := m s in f a * 7 + s'.
Definition t5 : nat := run (fun x => x) (compose tick tick nat (fun s => (s + 9, s))) 6.
Definition t6 : nat := let m := one later nat (fun s => s * 3) in m 1 + m 2.

End FunctionTypeFamilyArgument.

Crane Extraction "function_type_family_argument" FunctionTypeFamilyArgument.
