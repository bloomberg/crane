From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.Std.NatInt.
From Stdlib Require Import BinInt.
Require Import Crane.Mapping.Std.ZInt.

(** [Z.mul] past [INT64_MAX] under [Mapping.Std.ZInt], which maps [Z] to
    [int64_t].  [3100000000 * 3100000000] (about [9.6 * 10^18]) and
    [4000000000 * 4000000000] ([1.6 * 10^19]) exceed [INT64_MAX] (about
    [9.22 * 10^18]), so the exact results do not fit.  ZInt multiplies in
    [uint64_t] and casts back, so they wrap modulo [2^64] (two's
    complement), deterministically and without undefined behaviour (the
    comment above [z_add_mapping] in theories/Mapping/ZIntDefs.v), here to
    negative values.  This test pins the wrapped values.  A program that
    needs the exact results maps [Z] with [Mapping.ZGMP]. *)

Module ZArithOverflow.

  Definition big_z : Z := Z.of_nat 3100000000.

  (** [9610000000000000000] in Rocq; wraps to [-8836744073709551616]. *)
  Definition overflow_mul : Z := Z.mul big_z big_z.

  (** [true] in Rocq; [false] after the wrap. *)
  Definition is_positive : bool := Z.ltb 0%Z overflow_mul.

  (** [16000000000000000000] in Rocq; wraps to [-2446744073709551616]. *)
  Definition near_max : Z := Z.of_nat 4000000000.
  Definition near_max_sq : Z := Z.mul near_max near_max.

  (** The same product of two negatives wraps to the same value. *)
  Definition neg_big : Z := Z.opp (Z.of_nat 4000000000).
  Definition neg_sq : Z := Z.mul neg_big neg_big.
End ZArithOverflow.

Crane Extraction "z_arith_overflow" ZArithOverflow.
