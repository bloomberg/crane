(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** A list returned in a box -- [make]'s result type is a value-indexed
    family, [sel b], an alias of the box -- matched on at the type its index
    reduces to.  The box holds the list with its elements boxed one at a
    time, [List<crane::obj>]; the match read it as [List<uint64_t>] and threw
    [bad_any_cast], where a call passing it on read the right shape. *)

From Crane Require Extraction.
From Crane Require Import Mapping.Std.NatInt.
From Stdlib Require Import List.
Import ListNotations.

Module BoxedListScrutinee.

Record pt : Type := mkpt { px : nat; py : nat }.

Definition sel (b : bool) : Type := if b then list nat else pt.

Definition make (b : bool) (n : nat) : sel b :=
  match b with true => [n; n + 1] | false => mkpt n (n * 2) end.

Definition head_of (n : nat) : nat := match make true n with [] => 0 | x :: _ => x end.
Definition sum_of (n : nat) : nat := fold_left Nat.add (make true n) 0.

Definition h : nat := head_of 7.
Definition s : nat := sum_of 7.

End BoxedListScrutinee.

Crane Extraction "boxed_list_scrutinee" BoxedListScrutinee.
