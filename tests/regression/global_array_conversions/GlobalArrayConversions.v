(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [ST.array_length], [ST.empty_array], and [ST.array_of_list] and
    [ST.array_to_list], which are Rocq loops over the primitives, at [nat]
    (a [std::vector]) and at [bool] (a [std::valarray<bool>], which
    [ST.bool_array_constructions] builds from the value first): on the
    empty list and on longer ones, an array made from a list and returned,
    and an empty array that escapes.  The programs are written for
    [ST.run_global]. *)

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

Module Programs.
Section Programs.

  (** The programs are polymorphic in [R], as [ST.run_global] requires. *)
  Context {R : ST.Refs}.

  (** Every code holds [nat]s. *)
  Notation NatV := (fun _ : nat => nat).
  (** Every code holds [bool]s. *)
  Notation BoolV := (fun _ : nat => bool).
  (** Effects over a store of [nat]s. *)
  Notation NatE := (ST.Event R NatV +' exceptE Err).
  (** Effects over a store of [bool]s. *)
  Notation BoolE := (ST.Event R BoolV +' exceptE Err).

  (** The length of the array made from [xs], and its elements. *)
  Definition nat_round_trip (xs : list nat) : itree NatE (nat * list nat) :=
    arr <- ST.array_of_list xs;;
    n <- ST.array_length arr;;
    ys <- ST.array_to_list arr;;
    Ret (n, ys).

  (** [nat_round_trip] for [bool]s. *)
  Definition bool_round_trip (bs : list bool) : itree BoolE (nat * list bool) :=
    arr <- ST.array_of_list bs;;
    n <- ST.array_length arr;;
    ys <- ST.array_to_list arr;;
    Ret (n, ys).

  (** A fresh array holding [bs], returned: the canonical
      [std::shared_ptr<std::valarray<bool>>]. *)
  Definition bools_of (bs : list bool) : itree BoolE (ST.array bool) :=
    ST.array_of_list bs.

  (** An empty array of [nat]s, returned. *)
  Definition no_nats : itree NatE (ST.array nat) := ST.empty_array.

  (** The array [bools_of] returns, its last cell negated, read back. *)
  Definition negate_last (bs : list bool) : itree BoolE (list bool) :=
    arr <- bools_of bs;;
    n <- ST.array_length arr;;
    match n with
    | O => Ret tt
    | S i => b <- ST.read_array arr i;; ST.write_array arr i (negb b)
    end;;
    ST.array_to_list arr.

  (** The length and elements of the empty array [no_nats] returns. *)
  Definition empty_nats (_ : unit) : itree NatE (nat * list nat) :=
    a <- no_nats;;
    n <- ST.array_length a;;
    xs <- ST.array_to_list a;;
    Ret (n, xs).

  (** The length and elements of a local empty array of [bool]s. *)
  Definition empty_bools (_ : unit) : itree BoolE (nat * list bool) :=
    a <- ST.empty_array;;
    n <- ST.array_length a;;
    bs <- ST.array_to_list a;;
    Ret (n, bs).

End Programs.
End Programs.

Module GlobalArrayConversions.
  (** [Programs.nat_round_trip] at the C++ references. *)
  Definition nat_round_trip := @Programs.nat_round_trip ST.cpp_refs.
  (** [Programs.bool_round_trip] at the C++ references. *)
  Definition bool_round_trip := @Programs.bool_round_trip ST.cpp_refs.
  (** [Programs.bools_of] at the C++ references. *)
  Definition bools_of := @Programs.bools_of ST.cpp_refs.
  (** [Programs.no_nats] at the C++ references. *)
  Definition no_nats := @Programs.no_nats ST.cpp_refs.
  (** [Programs.negate_last] at the C++ references. *)
  Definition negate_last := @Programs.negate_last ST.cpp_refs.
  (** [Programs.empty_nats] at the C++ references. *)
  Definition empty_nats := @Programs.empty_nats ST.cpp_refs.
  (** [Programs.empty_bools] at the C++ references. *)
  Definition empty_bools := @Programs.empty_bools ST.cpp_refs.
End GlobalArrayConversions.

Crane Extraction "global_array_conversions" GlobalArrayConversions.
