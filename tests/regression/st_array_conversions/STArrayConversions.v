(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [ST.array_length], [ST.empty_array], and [ST.array_of_list] and
    [ST.array_to_list], which are Rocq loops over the primitives, at [nat]
    (a [std::vector]) and at [bool] (a [std::valarray<bool>], which
    [ST.bool_array_constructions] builds from the value first): on the
    empty list and on longer ones, an array made from a list and returned,
    and an empty array that escapes. *)

From Stdlib Require Import Arith.PeanoNat List.
From ITree Require Import Events.Exception ITree.
From Crane Require Monads.ST.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.ITree.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module STArrayConversions.

  (** Effects of a program whose store holds only [nat]s. *)
  Notation NatE := (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).
  (** Effects of a program whose store holds only [bool]s. *)
  Notation BoolE := (ST.Event ST.cpp_refs (fun _ : nat => bool) +' exceptE Err).

  (** The length of the array made from [xs], and its elements. *)
  Definition nat_round_trip (xs : list nat) : nat * list nat :=
    ST.run_cpp
      (arr <- ST.array_of_list (E := NatE) xs;;
       n <- ST.array_length arr;;
       ys <- ST.array_to_list arr;;
       Ret (n, ys)).

  (** [nat_round_trip] for [bool]s. *)
  Definition bool_round_trip (bs : list bool) : nat * list bool :=
    ST.run_cpp
      (arr <- ST.array_of_list (E := BoolE) bs;;
       n <- ST.array_length arr;;
       ys <- ST.array_to_list arr;;
       Ret (n, ys)).

  (** A fresh array holding [bs], returned: the canonical
      [std::shared_ptr<std::valarray<bool>>]. *)
  Definition bools_of (bs : list bool) : itree BoolE (@ST.array ST.cpp_refs bool) :=
    ST.array_of_list bs.

  (** An empty array of [nat]s, returned. *)
  Definition no_nats : itree NatE (@ST.array ST.cpp_refs nat) := ST.empty_array.

  (** The array [bools_of] returns, its last cell negated, read back. *)
  Definition negate_last (bs : list bool) : list bool :=
    ST.run_cpp
      (arr <- bools_of bs;;
       n <- ST.array_length arr;;
       match n with
       | O => Ret tt
       | S i => b <- ST.read_array arr i;; ST.write_array arr i (negb b)
       end;;
       ST.array_to_list arr).

  (** The length and elements of the empty array [no_nats] returns. *)
  Definition empty_nats (_ : unit) : nat * list nat :=
    ST.run_cpp
      (a <- no_nats;;
       n <- ST.array_length a;;
       xs <- ST.array_to_list a;;
       Ret (n, xs)).

  (** The length and elements of a local empty array of [bool]s. *)
  Definition empty_bools (_ : unit) : nat * list bool :=
    ST.run_cpp
      (a <- ST.empty_array (E := BoolE);;
       n <- ST.array_length a;;
       bs <- ST.array_to_list a;;
       Ret (n, bs)).

End STArrayConversions.

Crane Extraction "st_array_conversions" STArrayConversions.
