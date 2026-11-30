(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A constant whose initialiser holds an ST array a function returned
    (pre-existing, found on branch no-crane-st).  The constant is a
    [static inline] member initialised by a lambda invoked in place; the
    array in it is the canonical [std::shared_ptr<std::vector<A>>], and
    every operation taking a view of it ([read_array], [array_length],
    [array_to_list]) is given the shared pointer itself: the pass that
    converts a function body's arguments to the views their callees take
    only rewrote an initialiser's string literals (clang: "type
    'std::shared_ptr<std::vector<uint64_t>>' does not provide a subscript
    operator").  The bodies of the lambdas an initialiser holds now take
    views as a function's body does. *)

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

Module STConstantArrayView.

  (** Effects of a program whose store holds only [nat]s. *)
  Notation NatE := (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).

  (** A fresh array of [n] threes, returned. *)
  Definition make (n : nat) : itree NatE (@ST.array ST.cpp_refs nat) := ST.new_array n 3.

  (** Reads the array [make] returns, at the top level. *)
  Definition c : nat * nat * list nat :=
    ST.run_cpp
      (a <- make 2;;
       ST.write_array a 0 5;;
       x <- ST.read_array a 1;;
       n <- ST.array_length a;;
       xs <- ST.array_to_list a;;
       Ret (x, n, xs)).

End STConstantArrayView.

Crane Extraction "st_constant_array_view" STConstantArrayView.
