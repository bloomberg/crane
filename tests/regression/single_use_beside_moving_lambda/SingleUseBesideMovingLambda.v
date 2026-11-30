(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A value read from an array, used once as an argument beside a closure
    that takes the array by move (Ephyra round 35, FZ_ST + FZ_ARRAYS, seed
    3505).  [l] is [ST.array_to_list a], a call; the single-use pass wrote
    it into the [for_each_with] call it feeds, whose closure, the last use
    of [a], captures it by move ([a = std::move(a)]): the two arguments are
    unsequenced, so the read may meet a moved-from pointer.  CRANE_CHECK_IR:
    "a is read after it is moved".  The pass looked for moves among the
    statement's [std::move] operands only; what a lambda takes by move now
    counts too.  New on branch no-crane-st, where [array_to_list] became a
    generated function's call. *)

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

Module SingleUseBesideMovingLambda.

  (** Effects of a program whose store holds only [bool]s. *)
  Notation E0 := (ST.Event ST.cpp_refs (fun _ : nat => bool) +' exceptE Err).

  (** A bool as a number. *)
  Definition obs (v : bool) : nat := if v then 1 else 0.

  (** A digest of a list of bools. *)
  Definition obs_list (l : list bool) : nat := fold_left (fun s v => s * 7 + obs v) l 0.

  (** The cells of [a] counted by a closure, from a digest of a snapshot of
      it less [k]. *)
  Definition count (k : nat) : nat :=
    ST.run_cpp
      (a <- ST.new_array (E := E0) 3 true;;
       l <- ST.array_to_list a;;
       ST.for_each_with (seq 0 3) (obs_list l - k) (fun s j => v <- ST.read_array a j;; Ret (s + obs v))).

End SingleUseBesideMovingLambda.

Set Crane Loopify.
Crane Extraction "single_use_beside_moving_lambda" SingleUseBesideMovingLambda.
