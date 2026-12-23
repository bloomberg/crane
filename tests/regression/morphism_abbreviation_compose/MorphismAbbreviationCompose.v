(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Monad morphisms over abbreviations of function types composed over type
    constructors (see function_type_family_argument).  Found by Ephyra
    (FZ_RANK2).  Expected: extracts under [CRANE_CHECK_IR];
    [t_1 = 14], [t_2 = 111]. *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module MorphismAbbreviationCompose.
  Definition ntr (F G : Type -> Type) : Type := forall X, F X -> G X.
  Definition compose_nt {F G H : Type -> Type} (a : forall X, F X -> G X) (b : forall X, G X -> H X) : forall X, F X -> H X :=
    fun X x => b X (a X x).
  Definition rd (A : Type) : Type := nat -> A.
  Definition ob_rd {A : Type} (f : A -> nat) (r : rd A) (s : nat) : nat := f (r s).
  Definition mr : ntr rd rd := fun X r s => r (s + 2).
  Definition t_1 : nat := ob_rd (fun x => x) (compose_nt mr mr nat (fun s => s + 8)) 2.
  Definition sm (A : Type) : Type := nat -> A * nat.
  Definition ob_sm {A : Type} (f : A -> nat) (m : sm A) (s : nat) : nat := let (a, s') := m s in f a * 7 + s'.
  Definition ms : ntr sm sm := fun X m => m.
  Definition t_2 : nat := ob_sm (fun x => x) (compose_nt ms ms nat (fun s => (s + 9, s))) 6.
End MorphismAbbreviationCompose.

Crane Extraction "morphism_abbreviation_compose" MorphismAbbreviationCompose.
