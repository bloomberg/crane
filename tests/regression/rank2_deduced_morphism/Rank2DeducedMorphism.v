(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Rank-2 parameters whose quantified variable C++ deduces.  [h] takes a
    [box X], so a use [h nat b] is the call [h(b)], with no type tag, and
    [unbox] passed for it is a generic lambda over [X] deduced from its
    argument.  The same holds for a monad morphism between two generated
    types, [option ~> list]: its first parameter, [option X], names [X] as
    a template argument. *)

From Crane Require Import Extraction.

Module Rank2DeducedMorphism.
  Inductive box (A : Type) : Type := Box : A -> box A.
  Arguments Box {A}.

  Definition unbox : forall X, box X -> X := fun X b => match b with Box x => x end.

  Definition both (h : forall X, box X -> X) : nat * bool :=
    (h nat (Box 3), h bool (Box true)).

  Definition test : nat * bool := both unbox.

  Definition to_list : forall X, option X -> list X :=
    fun X o => match o with Some x => cons x nil | None => nil end.

  (** A monad morphism applied at two types. *)
  Definition morph_both (m : forall X, option X -> list X) : list nat * list bool :=
    (m nat (Some 4), m bool None).

  Definition morphed : list nat * list bool := morph_both to_list.
End Rank2DeducedMorphism.

Crane Extraction "rank2_deduced_morphism" Rank2DeducedMorphism.
