(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A variable whose type reconstruction has not settled yet, applied and
    then passed where a quantifier is expected: [h 0] is eta-expanded into
    the type abstraction [fun X => h 0 X], and unifying [h]'s type there
    must not solve it, made outside the abstraction, to a type reading the
    abstraction's [X]. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2MetaScope.
  Definition nt3 : forall X, list X -> list X := fun X a => tl a.
  Definition use (h : forall X, list X -> list X) : nat :=
    length (h nat [2; 3; 2]) + length (h bool [true; false]).
  Definition app1 {A : Type} (f : A -> nat) (x : A) : nat := f x.
  Definition t_1 : nat :=
    app1 (fun (h : nat -> forall X, list X -> list X) => use (h 0)) (fun _ => nt3).
End Rank2MetaScope.

Crane Extraction "rank2_meta_scope" Rank2MetaScope.
