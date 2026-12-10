(** [Mapping.DequeList] wrote [length l] as
    [static_cast<uint64_t>(l.size())] whatever [nat] is mapped to.  Under
    [Mapping.NatGMP] the result was a [uint64_t] where an [mpz_class] is
    expected: [n + length l] was "use of overloaded operator '+' is
    ambiguous", and a constant [length [1; 2; 3]] an ambiguous conversion
    (on macOS, where [uint64_t] is [unsigned long long], which gmpxx has no
    overload for).  The size is now converted to the result's type, the
    one [nat] is mapped to: [static_cast<mpz_class>(l.size())] here.
    Found by cranefuzz (round 46, FZ_GMP modes, about 200 failures). *)
From Crane Require Extraction.
From Crane Require Import Mapping.NatGMP Mapping.DequeList.
From Stdlib Require Import List.
Import ListNotations.

Module DequeLengthGmp.
Definition f (n : nat) (l : list nat) : nat := n + length l.
Definition t : nat := f 4 [1; 2].
Definition u : nat := length [1; 2; 3].
End DequeLengthGmp.

Crane Extraction "deque_length_gmp" DequeLengthGmp.
