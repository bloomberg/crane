(** Under [Mapping.NatGMP], [Crane Bake] of a [bool] computed from [nat]
    numerals: the bake unit includes [<gmpxx.h>], which the numerals in the
    constant's body demand and its type does not.  The bake's compiler is
    told where GMP is by [Set Crane Bake Flags]: Homebrew's two prefixes,
    besides the compiler's own search path.
    Found by cranefuzz (round 47, FZ_GMP mode, seed 47002).
    Expected: extraction succeeds; [k = false], [t = 2]. *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP.

Set Crane Bake Flags "-I/opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib -I/usr/local/opt/gmp/include -L/usr/local/opt/gmp/lib -lgmpxx -lgmp".

Module BakeGmpLiteralHeader.
Definition k : bool := Nat.eqb 10 8.
Definition t : nat := if k then 1 else 2.
End BakeGmpLiteralHeader.

Crane Bake BakeGmpLiteralHeader.k.
Crane Extraction "bake_gmp_literal_header" BakeGmpLiteralHeader.
