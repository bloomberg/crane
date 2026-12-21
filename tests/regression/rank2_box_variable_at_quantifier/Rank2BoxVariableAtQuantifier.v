(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A variable passed where a quantifier is expected, whose type is not
    known to be one: the binder of a lambda given to a polymorphic function
    ([fun (h : forall X, ...) => use h] passed to [app1], [fold_left],
    [map]), its type solved by the function's other argument or left open.
    The variable is eta-expanded into a type abstraction, [fun X => h X].
    Fixed: the expansion applied [h] to [X] as to an erased argument, and
    unifying the result with the quantifier's body solved a variable bound
    outside the abstraction to the abstraction's own: the instantiation of
    [app1] read [__type -> list ^1 -> list ^1], a quantified variable bound
    by nothing (CRANE_CHECK_IR: quantifier scope).  The variable is now at
    the box: its type is unified with the quantifier's boxed view first. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank2BoxVariableAtQuantifier.
  Definition nt3 : forall X, list X -> list X := fun X a => tl a.
  Definition use (h : forall X, list X -> list X) : nat := length (h nat [2; 3; 2]) + length (h bool [true; false]).
  Definition app1 {A : Type} (f : A -> nat) (x : A) : nat := f x.
  (* [use] invokes [nt3] at both [nat] and [bool]. Exercise it directly,
     through a polymorphic parameter, and as an element of a stored list. *)
  Definition t_direct : nat := use nt3.
  Definition t_1 : nat := app1 (fun (h : forall X, list X -> list X) => use h) nt3.
  Definition t_2 : nat := fold_left (fun acc (h : forall X, list X -> list X) => acc * 5 + use h) (@cons (forall X, list X -> list X) (fun X x => nt3 X x) (@cons (forall X, list X -> list X) (fun X x => rev x) nil)) 1.
End Rank2BoxVariableAtQuantifier.

Crane Extraction "rank2_box_variable_at_quantifier" Rank2BoxVariableAtQuantifier.
