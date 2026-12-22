(** Crane bug: compile error, "no viable conversion from 'd<d<uint64_t>>' to
    'const d<std::shared_ptr<d<uint64_t>>>'".  [f] becomes a member function
    of [d], and its parameter of type [d (d A)] is declared, inside [d], as
    [const d<std::shared_ptr<d<A>>> &]: the box of a field of an incomplete
    type, where the caller passes a [d<d<A>>].  So does [onto], which joins.
    The type [e] must come first: without it [f] is a function outside [d],
    and compiles.
    Found by cranefuzz round 55 (FZ_ADT).
    Expected: compiles; [t_f = 9], [t_onto = 2]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MethodParamAtOwnType.
Inductive e : Type := E : e | F : nat -> e.

Inductive d (A : Type) : Type := K0 : d A | K2 : A -> d A -> d A.
Arguments K0 {A}.
Arguments K2 {A}.

Definition f {A : Type} (t : d A) (a : d (d A)) : nat :=
  match a with K0 => 3 | _ => 9 end.

Fixpoint app {A : Type} (t a : d A) : d A :=
  match t with K0 => a | K2 x r => K2 x (app r a) end.

Fixpoint join {A : Type} (a : d (d A)) (t : d A) {struct a} : d A :=
  match a with K0 => t | K2 x r => app x (join r t) end.

Definition onto {A : Type} (t : d A) (a : d (d A)) : d A := app t (join a K0).

Fixpoint len {A : Type} (t : d A) : nat :=
  match t with K0 => 0 | K2 _ r => S (len r) end.

Definition t_f : nat := f (K2 1 K0) (K2 (K2 2 K0) K0).
Definition t_onto : nat := len (onto (K2 1 K0) (K2 (K2 2 K0) K0)).
End MethodParamAtOwnType.

Crane Extraction "method_param_at_own_type" MethodParamAtOwnType.
