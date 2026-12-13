(** Crane bug: under [Mapping.NatGMP], a partial application whose
    argument is [S x] binds the argument with [auto] before building the
    closure:

      auto _pa0 = mpz_class(q) + 1;
      return [=](mpz_class _x0) -> mpz_class { return add(_pa0, _x0); };

    [mpz_class(q) + 1] is a gmpxx expression template, not an
    [mpz_class]: it holds a reference to the temporary [mpz_class(q)],
    which dies at the end of the [auto] declaration, so the closure reads
    a dead object when called.  The constructor mapping
    [(mpz_class(%a0) + 1)] is fine where it is consumed at once; [auto]
    is what keeps the template past its operands.
    Found in qedb (Typed.Resolve.derived, a closure over
    [resolve_n (S (qdepth q)) cat]): the extracted resolver refused
    queries Rocq's vm_compute accepts, depending on unrelated string
    lengths in the input.
    Crane bf2d432a0 (installed), clang 22, macOS arm64.
    Expected: [t = 5] and [use 10^20 = 10^20 + 1].
    Actual: -O0 segfaults; -O2 gives [t = 1]; -O1 with ASan [t = 71]. *)

From Crane Require Import Extraction Mapping.NatGMP.

Module PartialArgSuccDanglingGmp.

Fixpoint add (n m : nat) : nat := match n with O => m | S p => S (add p m) end.
Definition app (f : nat -> nat) (x : nat) : nat := f x.
Definition use (q : nat) : nat := app (add (S q)) 0.
Definition t : nat := use 4.

End PartialArgSuccDanglingGmp.

Crane Extraction "partial_arg_succ_dangling_gmp" PartialArgSuccDanglingGmp.
