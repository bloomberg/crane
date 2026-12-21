(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A polymorphic constant with an implicit type argument stored in a
    record field of quantified type, [mkNt (@nt6)], read back and applied
    at [nat] and [list nat].  Expected: 6.  The projection [run_nt] inside
    the generic lambda took its carrier [G] from the expected result,
    [std::optional<X>], instead of at the erased element,
    [std::optional<crane::obj>]: converting the stored
    [crane::fn<crane::obj(crane::obj)>] to that record then cast the boxed
    [std::optional<crane::obj>] to [std::optional<X>] and threw
    std::bad_any_cast.  Found by Ephyra round 32 (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module RecordRank2FieldAnyCast.
  Record ntbox (F G : Type -> Type) : Type := mkNt { run_nt : forall X, F X -> G X }.
  Arguments mkNt {F G} _.
  Arguments run_nt {F G} _ _ _.
  Definition nt6 {X : Type} (a : list X) : option X := match a with x :: _ => Some x | [] => None end.
  Definition use (h : forall X, list X -> option X) : nat :=
    match h nat [6; 1] with Some n => n | None => 0 end + match h (list nat) [] with Some _ => 100 | None => 0 end.
  Definition t_1 : nat := let r := mkNt (@nt6) in use (run_nt r).
End RecordRank2FieldAnyCast.

Crane Extraction "record_rank2_field_any_cast" RecordRank2FieldAnyCast.
