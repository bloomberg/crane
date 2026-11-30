(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** [ST.array_of_list] under [Set Crane SharedVariant] (Ephyra round 34,
    FZ_ST + FZ_ARRAYS).  The list is a generated [List], whose alternatives
    live in a [crane::shared_variant] under SharedVariant; crane_st.h's
    [vector_of_list] walked it with [std::get_if], which only takes a
    [std::variant]: clang's "no matching function for call to 'get_if'"
    ([new_list_array] did the same on main).  It now finds [get_if] by the
    variant's namespace. *)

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

Module STArrayOfListSharedVariant.

  (** Effects of a program whose store holds only [nat]s. *)
  Notation NatE := (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).

  (** The sum of an array made from [xs], and its elements read back. *)
  Definition sum_of (xs : list nat) : nat * list nat :=
    ST.run_cpp
      (arr <- ST.array_of_list xs;;
       a <- ST.read_array arr 0;;
       b <- ST.read_array arr 2;;
       ys <- ST.array_to_list arr;;
       Ret (a + b, ys)).

End STArrayOfListSharedVariant.

Set Crane SharedVariant.
Crane Extraction "st_array_of_list_shared_variant" STArrayOfListSharedVariant.
