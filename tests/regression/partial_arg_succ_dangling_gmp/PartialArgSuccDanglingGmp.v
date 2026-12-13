(** Regression: under [Mapping.NatGMP], a partial application whose
    argument is [S x] binds the argument before building the closure.
    [mpz_class(q) + 1] is a gmpxx expression template holding a reference
    to the temporary [mpz_class(q)]; bound with [auto] it outlived that
    temporary and the closure read a dead object.  A deduced binding whose
    initialiser may be such a proxy is declared at the value type,
    [mpz_class _pa0 = mpz_class(q) + 1;].  Found in qedb
    (Typed.Resolve.derived).  Expected: [t = 5] and [use 1000 = 1001]. *)

From Crane Require Import Extraction Mapping.NatGMP.

Module PartialArgSuccDanglingGmp.

Fixpoint add (n m : nat) : nat := match n with O => m | S p => S (add p m) end.
Definition app (f : nat -> nat) (x : nat) : nat := f x.
Definition use (q : nat) : nat := app (add (S q)) 0.
Definition t : nat := use 4.

End PartialArgSuccDanglingGmp.

Crane Extraction "partial_arg_succ_dangling_gmp" PartialArgSuccDanglingGmp.
