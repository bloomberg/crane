(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A natural transformation stored in a record field of quantified type,
    [mkNt (fun X => nt6 X)] and [mkNt (@nt5)], read back with [run_nt r]
    and passed where the quantifier is expected, then applied at several
    types.  [t_1 = 2], [t_2 = 9].  Ephyra round 32 (FZ_RANK2). *)

From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From Stdlib Require Import List.
Import ListNotations.

Module RecordRank2FieldPolyCtor.
  Inductive box (A : Type) : Type := Box : A -> box A.
  Arguments Box {A}.
  Inductive two (A : Type) : Type := Two : A -> A -> two A.
  Arguments Two {A}.
  Record ntbox (F G : Type -> Type) : Type := mkNt { run_nt : forall X, F X -> G X }.
  Arguments mkNt {F G} _.
  Arguments run_nt {F G} _ _ _.
  Definition nt6 : forall X : Type, box X -> list X := fun _ a => match a with Box x => [x] end.
  Definition use6 (h : forall X, box X -> list X) : nat := length (h nat (Box 4)) + length (h bool (Box true)).
  Definition t_1 : nat := let r := mkNt (fun X => nt6 X) in use6 (run_nt r).
  Definition nt5 {X : Type} (a : two X) : box X := match a with Two _ y => Box y end.
  Definition use5 (h : forall X, two X -> box X) : nat := match h nat (Two 3 9) with Box n => n end.
  Definition t_2 : nat := let r := mkNt (@nt5) in use5 (run_nt r).
End RecordRank2FieldPolyCtor.

Crane Extraction "record_rank2_field_poly_ctor" RecordRank2FieldPolyCtor.
