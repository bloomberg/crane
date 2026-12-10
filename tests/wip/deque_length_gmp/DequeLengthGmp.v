(** Crane bug: [Mapping.DequeList] writes [length l] as
    [static_cast<uint64_t>(l.size())] whatever [nat] is mapped to.  Under
    [Mapping.NatGMP] the result is a [uint64_t] where an [mpz_class] is
    expected: [n + length l] is "use of overloaded operator '+' is
    ambiguous ('const mpz_class' and 'uint64_t')", and a constant
    [length [1; 2; 3]] "conversion from 'uint64_t' to 'const mpz_class' is
    ambiguous" (on macOS, where [uint64_t] is [unsigned long long], which
    gmpxx has no overload for; where it is [unsigned long] it converts).
    The length should be built at [nat]'s mapping.
    Found by cranefuzz (round 46, FZ_GMP modes, about 200 failures).
    Expected: compiles; [t = 6], [u = 3]. *)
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
