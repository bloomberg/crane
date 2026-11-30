(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [Global.array_length], [Global.empty_array], and
    [Global.array_of_list] and [Global.array_to_list], which are Rocq loops
    over the primitives, at [nat] (a [std::vector]) and at [bool] (a
    [std::valarray<bool>], which [Global.bool_array_constructions] builds
    from the value first): on the empty list and on longer ones, an array
    made from a list and returned, and an empty array that escapes. *)

From Stdlib Require Import Arith.PeanoNat List.
From ITree Require Import Events.Exception ITree.
From Crane Require Monads.Global.
From Crane Require Import
  Mapping.NatInt
  Monads.Error
  Monads.Indices
  Monads.ITree.

Import Monads.
Import ListNotations.
Local Open Scope monad_scope.

Module GlobalArrayConversions.

  (** Every index holds [nat]s. *)
  Notation NatV := (fun _ : nat => nat).
  (** Every index holds [bool]s. *)
  Notation BoolV := (fun _ : nat => bool).
  (** Effects over a store of [nat]s. *)
  Notation NatE := (Global.Event nat NatV +' exceptE Err).
  (** Effects over a store of [bool]s. *)
  Notation BoolE := (Global.Event nat BoolV +' exceptE Err).

  (** The length of the array made from [xs], and its elements. *)
  Definition nat_round_trip (xs : list nat) : itree NatE (nat * list nat) :=
    arr <- Global.array_of_list 0 xs;;
    n <- Global.array_length (idx := 0) arr;;
    ys <- Global.array_to_list (idx := 0) arr;;
    Ret (n, ys).

  (** [nat_round_trip] for [bool]s. *)
  Definition bool_round_trip (bs : list bool) : itree BoolE (nat * list bool) :=
    arr <- Global.array_of_list 0 bs;;
    n <- Global.array_length (idx := 0) arr;;
    ys <- Global.array_to_list (idx := 0) arr;;
    Ret (n, ys).

  (** A fresh array holding [bs], returned: the canonical
      [std::shared_ptr<std::valarray<bool>>]. *)
  Definition bools_of (bs : list bool) : itree BoolE (Global.array nat bool) :=
    Global.array_of_list 0 bs.

  (** An empty array of [nat]s, returned. *)
  Definition no_nats : itree NatE (Global.array nat nat) := Global.empty_array 0.

  (** The array [bools_of] returns, its last cell negated, read back. *)
  Definition negate_last (bs : list bool) : itree BoolE (list bool) :=
    arr <- bools_of bs;;
    n <- Global.array_length (idx := 0) arr;;
    match n with
    | O => Ret tt
    | S i => b <- Global.read_array (idx := 0) arr i;; Global.write_array (idx := 0) arr i (negb b)
    end;;
    Global.array_to_list (idx := 0) arr.

  (** The length and elements of the empty array [no_nats] returns. *)
  Definition empty_nats (_ : unit) : itree NatE (nat * list nat) :=
    a <- no_nats;;
    n <- Global.array_length (idx := 0) a;;
    xs <- Global.array_to_list (idx := 0) a;;
    Ret (n, xs).

  (** The length and elements of a local empty array of [bool]s. *)
  Definition empty_bools (_ : unit) : itree BoolE (nat * list bool) :=
    a <- Global.empty_array 0;;
    n <- Global.array_length (idx := 0) a;;
    bs <- Global.array_to_list (idx := 0) a;;
    Ret (n, bs).

End GlobalArrayConversions.

Crane Extraction "global_array_conversions" GlobalArrayConversions.
