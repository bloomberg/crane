(** Crane bug: wrong result.  Under [Mapping.NatGMP], a polymorphic function's
    result type is an abbreviation of a function type, and it is a lambda
    without a result type, answering a pair with a computed number:
      return [=, m = std::move(m)](const mpz_class &s) {
        return std::make_pair(m, mpz_class(s) + 1);
      };
    The pair holds a GMP expression template, which refers to the temporary
    [mpz_class(s)] after it has died.  With the function type written out in
    place of [st A], it is right.
    Found by cranefuzz round 58 (FZ_EFFX, FZ_GMP).
    Expected: [t = 4]; the C++ gives another number. *)
From Crane Require Import Mapping.NatGMP Mapping.Std.
From Crane Require Extraction.

Module AbbreviatedStateResultPairGmp.
Definition st (A : Type) : Type := nat -> A * nat.

Definition lift {A : Type} (m : A) : st A := fun s => (m, S s).

Definition t : nat := snd (lift 7 3).
End AbbreviatedStateResultPairGmp.

Crane Extraction "abbreviated_state_result_pair_gmp" AbbreviatedStateResultPairGmp.
