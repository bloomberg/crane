(** Under [Mapping.NatGMP], a lambda of no stated result (the body of a
    polymorphic function whose result type abbreviates a function type)
    answers a pair holding a computed number.  The number, a GMP expression
    template over the temporary [mpz_class(s)], is constructed as an
    [mpz_class] inside [std::make_pair], so the deduced pair holds a value
    rather than a reference to a dead temporary.  Expected: [t = 4]. *)
From Crane Require Import Mapping.NatGMP Mapping.Std.
From Crane Require Extraction.

Module AbbreviatedStateResultPairGmp.
Definition st (A : Type) : Type := nat -> A * nat.

Definition lift {A : Type} (m : A) : st A := fun s => (m, S s).

Definition t : nat := snd (lift 7 3).
End AbbreviatedStateResultPairGmp.

Crane Extraction "abbreviated_state_result_pair_gmp" AbbreviatedStateResultPairGmp.
