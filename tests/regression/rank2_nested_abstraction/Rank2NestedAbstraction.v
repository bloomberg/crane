(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A type abstraction inside a type abstraction: the inner one reads a
    term variable the outer one bound, whose type is the outer
    abstraction's variable, not the inner one's. *)

From Crane Require Import Extraction.

Module Rank2NestedAbstraction.
  Definition app1 (h : forall X, X -> X) : nat := h nat 7.

  Definition outer (k : forall T, T -> nat) : nat := k bool true.

  Definition test : nat :=
    outer (fun T (x : T) => app1 (fun U (u : U) => fst (u, x))).

  Definition outer2 (k : forall T, T -> T) : bool := k bool true.

  Definition test2 : bool :=
    outer2 (fun T (x : T) => snd (app1 (fun U (u : U) => fst (u, x)), x)).
End Rank2NestedAbstraction.

Crane Extraction "rank2_nested_abstraction" Rank2NestedAbstraction.
