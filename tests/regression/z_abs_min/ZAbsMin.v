From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.Std.NatInt.
From Stdlib Require Import BinInt.
Require Import Crane.Mapping.Std.ZInt.

(** [Z.abs] at [-2^63] under [Mapping.Std.ZInt], which maps [Z] to
    [int64_t].  Rocq's [Z.abs (-2^63)] is [2^63], one past [INT64_MAX], so
    the exact result does not fit.  ZInt computes the negation in
    [uint64_t] and casts back, so it wraps modulo [2^64] (two's complement),
    deterministically and without undefined behaviour (the comment above
    [z_add_mapping] in theories/Mapping/ZIntDefs.v): [Z.abs (-2^63)] is
    [-2^63].  This test pins the wrapped values.  A program that needs the
    exact results maps [Z] with [Mapping.ZGMP]. *)

Module ZAbsMin.

  Definition my_abs (x : Z) : Z := Z.abs x.

  (** [-2^63], built without a literal out of [int64_t]'s range. *)
  Definition neg_max : Z := Z.opp 9223372036854775807%Z.
  Definition int64_min : Z := Z.pred neg_max.

  (** [2^63] in Rocq; wraps to [-2^63]. *)
  Definition abs_of_min : Z := Z.abs int64_min.

  (** Always [true] in Rocq; [false] at [-2^63] after the wrap. *)
  Definition is_nonneg (x : Z) : bool := Z.leb 0%Z (Z.abs x).
End ZAbsMin.

Crane Extraction "z_abs_min" ZAbsMin.
