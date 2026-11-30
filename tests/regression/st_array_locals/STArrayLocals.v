(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Where an ST array lives.  One used only through its views where it is
    created is a local [std::vector] ([LocalStorage]), passed to a callee
    taking a span as it is; one that escapes -- returned, aliased, captured
    by a closure that may outlive the statement, stored in another array --
    stays a [std::shared_ptr<std::vector>], every owner seeing the same
    elements. *)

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

Module STArrayLocals.

  (** Effects of a program whose store holds only [nat]s. *)
  Notation NatE := (ST.Event ST.cpp_refs (fun _ : nat => nat) +' exceptE Err).
  (** An array of [nat]s at the C++ references. *)
  Notation NatArray := (@ST.array ST.cpp_refs nat).

  (** Writes [i * i] into [n] cells from [i]. *)
  Fixpoint squares_from (arr : NatArray) (i n : nat) : itree NatE unit :=
    match n with
    | O => Ret tt
    | S m => ST.write_array arr i (i * i);; squares_from arr (S i) m
    end.

  (** Sums [n] cells from [i]. *)
  Fixpoint sum_from (arr : NatArray) (i n : nat) : itree NatE nat :=
    match n with
    | O => Ret 0
    | S m => x <- ST.read_array arr i;; r <- sum_from arr (S i) m;; Ret (x + r)
    end.

  (** A local: created, written and read through views only. *)
  Definition sum_squares (n : nat) : nat :=
    ST.run_cpp (arr <- ST.new_array n 0;; squares_from arr 0 n;; sum_from arr 0 n).

  (** A local built from a list. *)
  Definition reversed_sum (xs : list nat) : nat * list nat :=
    ST.run_cpp
      (arr <- ST.array_of_list xs;;
       ST.swap_array arr 0 (length xs - 1);;
       s <- sum_from arr 0 (length xs);;
       ys <- ST.array_to_list arr;;
       Ret (s, ys)).

  (** Returns the array it creates: it escapes, so it is shared. *)
  Definition make_filled (n v : nat) : itree NatE NatArray := ST.new_array n v.

  (** Writes through the array [make_filled] returned, and swaps two of
      its cells: an operation indexing the vector the handle owns. *)
  Definition escaped (n : nat) : list nat :=
    ST.run_cpp
      (arr <- make_filled n 7;;
       ST.write_array arr 0 1;;
       ST.swap_array arr 0 (n - 1);;
       ST.array_to_list arr).

  (** Writes through an alias, then reads the original: one array. *)
  Definition aliased (n : nat) : nat :=
    ST.run_cpp
      (a <- ST.new_array n 0;;
       let b := a in
       ST.write_array b 0 9;;
       ST.read_array a 0).

  (** Marks the cells [xs] names through a closure, then sums. *)
  Definition captured (n : nat) (xs : list nat) : nat :=
    ST.run_cpp
      (arr <- ST.new_array n 0;;
       ST.for_each_with xs tt (fun _ x => ST.write_array arr x 1);;
       sum_from arr 0 n).

  (** A store holding [nat]s at code [0] and arrays of [nat]s elsewhere. *)
  Definition NestV (c : nat) : Type := match c with O => nat | S _ => NatArray end.

  #[local] Instance nat_code : ST.Code NestV nat := {| ST.code := 0; ST.code_ok := eq_refl |}.
  #[local] Instance array_code : ST.Code NestV NatArray := {| ST.code := 1; ST.code_ok := eq_refl |}.

  (** Effects of a program storing [nat]s and arrays of them. *)
  Notation NestE := (ST.Event ST.cpp_refs NestV +' exceptE Err).

  (** An array of two arrays: the inner ones are stored, so shared; the
      outer one is a local.  A write through the inner array read back
      from the outer one is seen through the other read. *)
  Definition nested (n : nat) : nat * nat :=
    ST.run_cpp (V := NestV)
      (inner0 <- ST.new_array (V := NestV) n 1;;
       inner1 <- ST.new_array (V := NestV) n 2;;
       outer <- ST.array_of_list (V := NestV) [inner0; inner1];;
       x <- ST.read_array (V := NestV) outer 1;;
       ST.write_array (V := NestV) x 0 5;;
       y <- ST.read_array (V := NestV) outer 1;;
       a <- ST.read_array (V := NestV) y 0;;
       b <- ST.read_array (V := NestV) inner1 0;;
       Ret (a, b)).

End STArrayLocals.

(** The codes have no C++, as ST's own [code_const] has none. *)
Crane Extract Skip STArrayLocals.nat_code.
Crane Extract Skip STArrayLocals.array_code.

Set Crane Loopify.
Crane Extraction "st_array_locals" STArrayLocals.
