(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)
From Crane Require Import Mapping.Std.NatInt.
From Crane Require Extraction.

(** Two-argument callables stored where their type is erased: as the
    second component of a dependent pair and in a record field.  Both are
    boxed whole, as one curried callable from box to box. *)
Definition T (b : bool) : Type := if b then nat -> nat -> nat else nat.

Definition adder : {b : bool & T b} := existT T true (fun x y => x + y * 2).

Record holder := mk { tag : bool; payload : T tag }.

Definition held : holder := mk true (fun x y => x * 10 + y).
