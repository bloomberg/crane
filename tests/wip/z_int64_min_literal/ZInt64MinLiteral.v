(** Crane bug (Ephyra round 33): the [Z] literal [-2^63] under the ZInt
    mapping.  Expected: it compiles and is [INT64_MIN].  Actual: the numeral
    is written [INT64_C(-9223372036854775808)], the negation of a literal one
    past [INT64_MAX], which clang rejects under [-Werror]
    ([-Wimplicitly-unsigned-literal]). *)
From Crane Require Import Extraction.
From Crane Require Import Mapping.Std.
Require Import Crane.Mapping.NatInt.
From Stdlib Require Import BinInt.
Require Import Crane.Mapping.ZInt.

Module ZInt64MinLiteral.
  Definition int64_min : Z := (-9223372036854775808)%Z.
  Definition is_min (x : Z) : bool := Z.eqb x (-9223372036854775808)%Z.
  Definition above_min (x : Z) : Z := (x - -9223372036854775808)%Z.
End ZInt64MinLiteral.

Crane Extraction "z_int64_min_literal" ZInt64MinLiteral.
