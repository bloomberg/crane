From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.Std.NatInt.
From Stdlib Require Import BinInt.
Require Import Crane.Mapping.Std.ZInt.

(** [Z.div], [Z.modulo] and [Z.opp] at [-2^63] under [Mapping.Std.ZInt],
    which maps [Z] to [int64_t].  [Z.div (-2^63) (-1)] and [Z.opp (-2^63)]
    are [2^63], one past [INT64_MAX], so the exact results do not fit.  ZInt
    negates in [uint64_t] and casts back ([Z.div] and [Z.modulo]
    special-case a [-1] divisor), so both wrap modulo [2^64] to [-2^63],
    deterministically and without undefined behaviour (the comment above
    [z_add_mapping] in theories/Mapping/ZIntDefs.v); [Z.modulo (-2^63) (-1)]
    is [0] exactly.  This test pins the wrapped values.  A program that
    needs the exact results maps [Z] with [Mapping.ZGMP]. *)

Module ZDivMin.

  (** [-2^63], built without a literal out of [int64_t]'s range. *)
  Definition neg_max : Z := Z.opp 9223372036854775807%Z.
  Definition int64_min : Z := Z.pred neg_max.

  (** [2^63] in Rocq; wraps to [-2^63]. *)
  Definition div_min_neg1 : Z := Z.div int64_min (-1)%Z.

  (** [true] in Rocq; [false] after the wrap. *)
  Definition div_is_positive : bool := Z.ltb 0%Z div_min_neg1.

  (** [0], exact. *)
  Definition mod_min_neg1 : Z := Z.modulo int64_min (-1)%Z.

  (** [2^63] in Rocq; wraps to [-2^63]. *)
  Definition opp_min : Z := Z.opp int64_min.
  Definition opp_is_positive : bool := Z.ltb 0%Z opp_min.

End ZDivMin.

Crane Extraction "z_div_min" ZDivMin.
