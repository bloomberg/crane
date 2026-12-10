(** Crane bug: under [Mapping.NatGMP], [Crane Bake] of a [bool] constant
    computed from [nat] numerals fails: the bake unit is
      struct BakeGmpLiteralHeader {
        static inline const bool k =
          crane::bake::template root<bool>((10_mpz) == (8_mpz));
      };
    with no [#include <gmpxx.h>], so "no matching literal operator for
    call to 'operator""_mpz'".  The headers of the [nat] mapping are
    demanded only by the constant's type ([bool]), not by the numerals in
    its body.  A baked [nat] constant compiles.
    Bake needs GMP's flags to link (CRANE_BAKE_FLAGS or Set Crane Bake
    Flags, e.g. "-I<gmp>/include -L<gmp>/lib -lgmpxx -lgmp"); the failure
    is before that, at the missing header.
    Found by cranefuzz (round 47, FZ_GMP mode, seed 47002).
    The missing header is fixed: a numeral demands its type's mapping's
    headers.  What is left is the flags: the test sets none, and the bake
    driver fails at "'gmpxx.h' file not found" on a GMP outside the
    default search path (Homebrew's).  The test infrastructure has no
    portable way to pass GMP's flags to the bake (compile-gmp.sh finds
    GMP itself, after extraction).
    Expected: extraction succeeds; [k = false], [t = 2]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP.

Module BakeGmpLiteralHeader.
Definition k : bool := Nat.eqb 10 8.
Definition t : nat := if k then 1 else 2.
End BakeGmpLiteralHeader.

Crane Bake BakeGmpLiteralHeader.k.
Crane Extraction "bake_gmp_literal_header" BakeGmpLiteralHeader.
