(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Arrays of [bool]: no [std::span<bool>] views the [std::vector<bool>] an
    array is, so the array's views are the vector itself,
    [const std::vector<bool>&] and [std::vector<bool>&] ([ViewsAt] in
    [Mapping.Cpp]'s [shared_vector_views]).  A reference cannot be rebound
    and copying it copies the elements, so each shape here would read or
    write the wrong array if a view were copied or rebound: a loop over
    two arrays it swaps, a closure writing through one, an alias, and an
    array that escapes.  [first], generic in the element type, is used at
    [nat] only: its parameter is the span every other element type takes. *)

From Stdlib Require Import Arith.PeanoNat List.
From Corelib Require PrimString.
From ITree Require Import Events.Exception ITree.
From Crane Require Monads.ST.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.ITree.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module STBoolArrays.

  (** Effects of a program whose store holds only [bool]s. *)
  Notation BoolE := (ST.Event ST.cpp_refs (fun _ : nat => bool) +' exceptE Err).
  (** An array of [bool]s at the C++ references. *)
  Notation BoolArray := (@ST.array ST.cpp_refs bool).

  (** Counts the [true] cells among [n] from [i]: reads through
      [const std::vector<bool>&]. *)
  Fixpoint count_true (arr : BoolArray) (i n : nat) : itree BoolE nat :=
    match n with
    | O => Ret 0
    | S m =>
        b <- ST.read_array arr i;;
        r <- count_true arr (S i) m;;
        Ret (if b then S r else r)
    end.

  (** Sets [n] cells from [i]: a tail-recursive write loop through
      [std::vector<bool>&]. *)
  Fixpoint set_from (arr : BoolArray) (i n : nat) : itree BoolE unit :=
    match n with
    | O => Ret tt
    | S m => ST.write_array arr i true;; set_from arr (S i) m
    end.

  (** Marks cell [n] of [a], then cell [n - 1] of [b], then of [a] ...
      down to [0]: a loop swapping its two arrays at every turn, so a loop
      variable holding a view would be rebound. *)
  Fixpoint ping_pong (a b : BoolArray) (n : nat) : itree BoolE unit :=
    match n with
    | O => ST.write_array a 0 true
    | S m => ST.write_array a n true;; ping_pong b a m
    end.

  (** [ping_pong] over arrays of [nat]s, viewed by [std::span]. *)
  Fixpoint ping_pong_nat (a b : @ST.array ST.cpp_refs nat) (n : nat)
    : itree (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err) unit :=
    match n with
    | O => ST.write_array a 0 1
    | S m => ST.write_array a n 1;; ping_pong_nat b a m
    end.

  (** Marks each cell [xs] names, through a closure. *)
  Definition mark_all (arr : BoolArray) (xs : list nat) : itree BoolE unit :=
    ST.for_each_with xs tt (fun _ x => ST.write_array arr x true).

  (** Writes through an alias of its array. *)
  Definition through_alias (arr : BoolArray) : itree BoolE unit :=
    let alias := arr in
    ST.write_array alias 1 true.

  (** The first cell, generic in the element type. *)
  Definition first {A : Type} {E : Type -> Type} `{ST.Event ST.cpp_refs (fun _ : nat => A) -< E}
    (arr : @ST.array ST.cpp_refs A) : itree E A :=
    ST.read_array arr 0.

  (** Flips cell [i] and returns the array, which escapes: it stays
      shared. *)
  Definition flip_keep (arr : BoolArray) (i : nat) : itree BoolE BoolArray :=
    b <- ST.read_array arr i;;
    ST.write_array arr i (negb b);;
    Ret arr.

  (** Drives every shape over two arrays of [n] cells. *)
  Definition bools (n : nat) : list bool * list bool * nat :=
    ST.run_cpp
      (a <- ST.new_array n false;;
       b <- ST.new_array n false;;
       ping_pong a b 3;;
       mark_all b [4];;
       through_alias a;;
       set_from a 5 1;;
       c <- flip_keep b 0;;
       ST.write_array c 6 true;;
       ST.swap_array c 0 6;;
       k <- count_true a 0 n;;
       la <- ST.array_to_list a;;
       lb <- ST.array_to_list b;;
       Ret (la, lb, k)).

  (** [first] at [nat], and [ping_pong_nat]. *)
  Definition nats (n : nat) : nat * list nat * list nat :=
    ST.run_cpp
      (a <- ST.new_array 4 0;;
       b <- ST.new_array 4 0;;
       ping_pong_nat a b 3;;
       c <- ST.new_array 3 n;;
       x <- first c;;
       la <- ST.array_to_list a;;
       lb <- ST.array_to_list b;;
       Ret (x, la, lb)).

End STBoolArrays.

Set Crane Loopify.
Crane Extraction "st_bool_arrays" STBoolArrays.
