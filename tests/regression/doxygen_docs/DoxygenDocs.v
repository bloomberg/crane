(* Copyright 2026 Bloomberg Finance L.P. *)
(* Distributed under the terms of the GNU LGPL v2.1 license. *)

(** Rocqdoc comments become Doxygen comments, attached by identity.

    * Markup

    Every declaration kind below carries a comment: the header must write
    each once, on its declaration, translated to Doxygen Markdown. *)

From Stdlib Require Import List.
Import ListNotations.
Require Crane.Extraction.
From Crane Require Import Mapping.Std.NatInt.

Module DoxygenDocs.

(** A shape: _either_ of two alternatives. *)
Inductive shape : Type :=
  (** A circle of the given radius. *)
  | Circle (r : nat)
  (** A rectangle of the given width and height. *)
  | Rect (w h : nat).

(** A point in the plane. *)
Record point := mkpoint {
  (** Its horizontal coordinate. *)
  px : nat;
  (** Its vertical coordinate. *)
  py : nat
}.

(** The area of [s], a [shape]:
    - a [Circle] counts its radius three times over itself;
    - a [Rect] multiplies its sides.

    For example:
[[
    area (Rect 2 3) = 6
]]
*)
Definition area (s : shape) : nat :=
  match s with
  | Circle r => 3 * r * r
  | Rect w h => w * h
  end.

(** [twice f x] applies [f] to [x] twice: see [area] for a use. *)
Definition twice {A : Type} (f : A -> A) (x : A) : A := f (f x).

(** Things that have a size. *)
Class Sized (A : Type) := {
  (** The size of a value. *)
  size : A -> nat
}.

(** Points are sized by their coordinates. *)
#[export] Instance sized_point : Sized point := {
  size p := px p + py p
}.

(** The total size of [xs], by the instance of [Sized] in scope. *)
Definition total {A : Type} `{Sized A} (xs : list A) : nat :=
  fold_left (fun acc x => acc + size x) xs 0.

(** Two modules declare [scale] with different comments: each keeps its own. *)
Module Small.
  (** Halves [n]. *)
  Definition scale (n : nat) : nat := Nat.div n 2.
End Small.

(** The larger of the two scales. *)
Module Large.
  (** Doubles [n]. *)
  Definition scale (n : nat) : nat := 2 * n.
End Large.

(** Something that can be scaled. *)
Module Type Scalable.
  (** The carrier. *)
  Parameter t : Type.
  (** Scales a value. *)
  Parameter scale : t -> t.
End Scalable.

(** Ordinary [nat] scaled by [Large.scale]: a backslash \ and an at @ sign
    are text, not commands. *)
Module NatScalable <: Scalable.
  Definition t := nat.
  Definition scale := Large.scale.
End NatScalable.

End DoxygenDocs.

Crane Extraction "doxygen_docs" DoxygenDocs.
