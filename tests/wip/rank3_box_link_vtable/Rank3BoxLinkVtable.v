(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A rank-3 parameter, [k : (forall X, list X -> option X) -> nat], given
    a function that applies its argument partially ([map (h (list nat))]), passed a polymorphic constant [@nt4] and one declared at an alias.
    Expected: the value vm_compute gives.  Actual: the C++ compiles but does not link: "Undefined
    symbols: __shared_ptr_emplace<List<crane::obj>>::__on_zero_shared()",
    referenced from its vtable.  Main 365a475ea passes: a regression of
    rank2-quantifiers-final, where the box [k] is applied to is opened into
    a generic lambda.  Found by Ephyra round 32 (FZ_RANK2). *)

From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module Rank3BoxLinkVtable.
  Definition ntr (F G : Type -> Type) : Type := forall X, F X -> G X.
  Definition ob_list {A : Type} (f : A -> nat) (l : list A) : nat := fold_left (fun a x => a * 3 + f x + 1) l 1.
  Definition nt4 {X : Type} (a : list X) : list X := a ++ a.
  Definition nt5 : ntr list list := fun X a => tl a.
  Definition use (h : forall X, list X -> list X) : nat :=
    ob_list (ob_list (fun l => fold_left Nat.add l 0)) (map (h (list nat)) [[[8; 2]]; []]) + ob_list (fun n => n) (h nat [1; 2]).
  Definition rank3 (k : (forall X, list X -> list X) -> nat) : nat := k (@nt4) * 7 + k nt5.
  Definition t_1 : nat := rank3 use.
End Rank3BoxLinkVtable.

Crane Extraction "rank3_box_link_vtable" Rank3BoxLinkVtable.
