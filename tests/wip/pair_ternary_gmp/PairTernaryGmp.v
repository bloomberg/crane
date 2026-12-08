(** Crane bug, found adding statistical aggregates to qedb: under
    [Mapping.ZGMP], [if c then (Z.sub a e, Z.add b e) else (Z.sub a e,
    Z.sub b e)] extracts to a C++ conditional between two
    [std::make_pair] calls whose members are different GMP expression
    template types, so clang rejects it: [incompatible operand types].
    The pair members should be materialised as [mpz_class].  Expected:
    [m = 5].  Present at 8c32e821f. *)
From Crane Require Extraction.
From Crane Require Import Mapping.Std Mapping.ZGMP.
From Stdlib Require Import ZArith.

Module PairTernaryGmp.

Definition f (c : bool) (a b e : Z) : Z * Z :=
  if c then (Z.sub a e, Z.add b e) else (Z.sub a e, Z.sub b e).
Definition m : Z := snd (f true 1%Z 2%Z 3%Z).

End PairTernaryGmp.

Crane Extraction "pair_ternary_gmp" PairTernaryGmp.
