#pragma once
/// @file
/// Regression: under `Mapping.NatGMP`, a partial application whose argument is
/// `S x` binds the argument before building the closure. `mpz_class(q) + 1` is
/// a gmpxx expression template holding a reference to the temporary
/// `mpz_class(q)`; bound with `auto` it outlived that temporary and the closure
/// read a dead object. A deduced binding whose initialiser may be such a proxy
/// is declared at the value type, `mpz_class _pa0 = mpz_class(q) + 1;`. Found
/// in qedb (Typed.Resolve.derived). Expected: `t = 5` and `use 1000 = 1001`.

#include <gmpxx.h>
#include <type_traits>
#include <utility>

struct PartialArgSuccDanglingGmp {
  static mpz_class add(const mpz_class &n, mpz_class m);

  template <typename F>
    requires std::is_invocable_r_v<mpz_class, F &, const mpz_class &>
  static mpz_class app(F &&f, const mpz_class &x) {
    return f(x);
  }

  static mpz_class use(const mpz_class &q);
  static inline const mpz_class t = use((4_mpz));
};
