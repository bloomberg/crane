(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A list local that an inner [let fix] reads and that is used again after
    a non-tail self-call of the outer [let fix] (Ephyra round 35, FZ_ST +
    FZ_ARRAYS, seeds 3501 and 3503; pre-existing, also at a27060583).
    Loopify lowers [outer] to a frame machine, whose frame saves [l] for the
    [Ret (w + length l)] after the call; the reading of the turn moves [l]
    into the inner helper's closure first.  CRANE_CHECK_IR: "a frame save
    the plan decides keeps a local the C++ reading would move".  A [nat]
    local in place of the list extracts. *)

From Stdlib Require Import List.
From ITree Require Import ITree Events.Exception.
From Crane Require Monads.ST.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.ITree.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module LoopifyFrameSaveCapturedList.

  (** Effects of a program whose store holds only [nat]s. *)
  Notation E0 := (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).

  (** [k] turns, each making a one-element list that an inner loop reads,
      then recursing before the list is read again. *)
  Definition outer_sum (k : nat) : nat :=
    ST.run_cpp
      (let fix outer (n acc : nat) : itree E0 nat :=
         match n with
         | O => Ret acc
         | S m =>
           l <- Ret [m];;
           let fix inner (i a : nat) : itree E0 nat :=
             match i with
             | O => Ret (a + m)
             | S j => inner j (a + length l)
             end in
           y <- inner 2 acc;;
           w <- outer m y;;
           Ret (w + length l)
         end in
       outer k 0).

End LoopifyFrameSaveCapturedList.

Set Crane Loopify.
Crane Extraction "loopify_frame_save_captured_list" LoopifyFrameSaveCapturedList.
