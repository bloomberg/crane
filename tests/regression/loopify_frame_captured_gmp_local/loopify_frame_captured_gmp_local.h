#pragma once
/// @file
/// Under `Mapping.NatGMP` and `Set Crane Loopify`, a non-tail-recursive local
/// fix `h` whose body runs two local loops that capture its accumulator `acc`
/// (`h31`, tail-recursive, and `h37`, non-tail) before its own recursive call
/// failed extraction: "Crane IR check (frame save): a frame save the plan
/// decides keeps a local the C++ reading would move". The ownership plan
/// withholds what a let-bound local fixpoint closes over until the bind it is
/// outlived at; past that bind the fixpoint stayed among those withholding, so
/// at `h37`'s bind `h31` still withheld `acc`, and the frame saved for `h`'s
/// call copied the `mpz_class` the C++ reading moves. A fixpoint outlived at a
/// bind now withholds nothing in its continuation, and `acc` is moved into the
/// frame. Under `Mapping.Std.NatInt` (a bit-copied `uint64_t`) nothing is
/// moved, which is why only the GMP mapping showed it. Found by cranefuzz
/// (round 46, FZ_GMP FZ_ST mode, seed 46006).

#include "small_vector.h"
#include <gmpxx.h>
#include <utility>
#include <variant>

struct LoopifyFrameCapturedGmpLocal {
  static mpz_class g(const mpz_class &c, const mpz_class &a);
  static inline const mpz_class t = []() { return g((2_mpz), (10_mpz)); }();
};
