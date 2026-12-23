(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Crane bug: compile error, "return type '(lambda)' must match previous
    return type 'crane::fn<uint64_t(uint64_t)>'".

    The constructor's argument is a [match] that answers a function: one
    branch a call answering a [crane::fn], the other a partial application of
    a local fixpoint, written as a lambda.  The [match] becomes a lambda run in
    place that declares no return type.  A plain lambda in the second branch,
    or an [if] in place of the [match], compiles.
    Found by cranefuzz (FZ_ADT).
    Expected: compiles; [t = 4]. *)
From Crane Require Import Mapping.Std.NatInt Mapping.Std.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module ConstructorArgumentMatchLocalFix.

Inductive e : Type := E : e | F : nat -> e.

Inductive d (A : Type) : Type := N : d A | C : A -> d A -> d A.
Arguments N {A}.
Arguments C {A}.

Definition hd {A : Type} (x : A) (t : d A) : A :=
  match t with C a _ => a | _ => x end.

Definition g (x : e) : d (nat -> nat) :=
  C (match x with
     | E => hd S N
     | F _ =>
       (fix go (l : list bool) (a : nat -> nat) {struct l} : nat -> nat :=
          match l with [] => a | _ :: r => go r a end) [true] S
     end) N.

Definition t : nat := hd S (g E) 3.

End ConstructorArgumentMatchLocalFix.

Crane Extraction "constructor_argument_match_local_fix" ConstructorArgumentMatchLocalFix.
