(** Crane bug (Ephyra round 37, pre-existing): a function whose array
    parameter it never uses takes the array's read view, [std::span<const
    uint64_t>], but nothing else in the unit touches an array, so the
    header never includes [<span>].  Expected: the header includes what
    the signatures it writes spell.  Actual: clang, no template named
    [span] in namespace [std]. *)
From Crane Require Import Mapping.NatInt.
From Crane Require Extraction.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monads.ITree Monads.Error.
From Crane Require Monads.ST.
Import Monads.
Local Open Scope monad_scope.

Module StUnusedArrayViewHeader.

(** Reads [p]; [q] is not used. *)
Definition g1 {R : ST.Refs} (p : ST.ref nat) (q : ST.array nat) (i : nat)
  : itree (ST.Event R (fun _ : nat => nat) +' exceptE Err) nat :=
  x <- ST.read_ref p;; Ret (x + i).

End StUnusedArrayViewHeader.

Crane Extraction "st_unused_array_view_header" StUnusedArrayViewHeader.
