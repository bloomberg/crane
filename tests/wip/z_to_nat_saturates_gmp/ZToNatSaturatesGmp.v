(** Crane bug, found adding LIMIT to qedb: under [Mapping.ZGMP], whose
    [nat] is [mpz_class], [Z.to_nat] is mapped to a conversion clamped at
    [UINT_MAX] through [get_ui], so [Z.to_nat 5000000000] is 4294967295,
    not 5000000000.  Both sides are arbitrary precision, so no clamp is
    needed: the expected mapping is the value itself for a non-negative
    [z] and 0 otherwise.  Expected: [m = 5000000000].
    Present at 90f453d2a. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith.

Module ZToNatSaturatesGmp.
Definition m : nat := Z.to_nat 5000000000%Z.
End ZToNatSaturatesGmp.

Crane Extraction "z_to_nat_saturates_gmp" ZToNatSaturatesGmp.
