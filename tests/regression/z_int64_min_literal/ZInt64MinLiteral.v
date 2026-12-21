(** Regression (Ephyra round 33): the [Z] literal [-2^63] under the ZInt
    mapping compiles and is [INT64_MIN].  It was written
    [INT64_C(-9223372036854775808)], the negation of a literal one past
    [INT64_MAX], which clang rejects under [-Werror]; the least value of a
    signed type is now one less than the value after it,
    [(INT64_C(-9223372036854775807) - 1)]. *)
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.Std.NatInt.
From Stdlib Require Import BinInt.
Require Import Crane.Mapping.Std.ZInt.

Module ZInt64MinLiteral.
  Definition int64_min : Z := (-9223372036854775808)%Z.
  Definition is_min (x : Z) : bool := Z.eqb x (-9223372036854775808)%Z.
  Definition above_min (x : Z) : Z := (x - -9223372036854775808)%Z.
End ZInt64MinLiteral.

Crane Extraction "z_int64_min_literal" ZInt64MinLiteral.
