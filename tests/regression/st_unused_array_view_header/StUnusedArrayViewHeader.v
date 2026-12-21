(** Regression (Ephyra round 37): a function whose array parameter it
    never uses takes the array's read view, [std::span<const uint64_t>],
    while nothing else in the unit touches an array.  The header used to
    leave out [<span>] (clang: no template named [span] in namespace
    [std]); a parameter declared at a mapping's view now brings in the
    mapping's headers. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.
From ITree Require Import ITree Events.Exception.
From Crane Require Import Monad.ITree Monad.Error.
From Crane Require Monad.ST.
Import Monads.
Local Open Scope monad_scope.

Module StUnusedArrayViewHeader.

(** Reads [p]; [q] is not used. *)
Definition g1 {R : ST.Refs} (p : ST.ref nat) (q : ST.array nat) (i : nat)
  : itree (ST.stE R (fun _ : nat => nat) +' exceptE Err) nat :=
  x <- ST.read_ref p;; Ret (x + i).

End StUnusedArrayViewHeader.

Crane Extraction "st_unused_array_view_header" StUnusedArrayViewHeader.
