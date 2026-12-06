(** Crane bug, found adding LIMIT to qedb: under [Mapping.ZGMP], whose
    [nat] is [mpz_class], [Z.to_nat] was mapped to a conversion clamped at
    [UINT_MAX] through [get_ui], so [Z.to_nat 5000000000] was 4294967295,
    not 5000000000.  [N.to_nat] and [Pos.to_nat] in [Mapping.NGMP] clamped
    the same way, and [nat_of_int] in [Mapping.NatGMP] built an
    [mpz_class] from an [int64_t], a constructor call gmpxx finds ambiguous
    where [int64_t] is [long long] (macOS).  Both sides are arbitrary
    precision, so the conversions are now exact: [Z.to_nat] is the value
    itself for a non-negative [z] and 0 otherwise, [N.to_nat] and
    [Pos.to_nat] are the value itself, and [nat_of_int] goes through
    [long], which holds every [int]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith NArith.
From Corelib Require Import PrimInt63.

Module ZToNatSaturatesGmp.
Definition m : nat := Z.to_nat 5000000000%Z.
Definition z64 : nat := Z.to_nat 18446744073709551617%Z.
Definition zneg : nat := Z.to_nat (-18446744073709551617)%Z.
Definition n32 : nat := N.to_nat 5000000000%N.
Definition n64 : nat := N.to_nat 18446744073709551621%N.
Definition p32 : nat := Pos.to_nat 5000000003%positive.
Definition p64 : nat := Pos.to_nat 18446744073709551623%positive.
Definition round_trip : Z := Z.of_nat (Z.to_nat 18446744073709551617%Z).
Definition of_int : nat := nat_of_int 5000000000%uint63.
End ZToNatSaturatesGmp.

Crane Extraction "z_to_nat_saturates_gmp" ZToNatSaturatesGmp.
