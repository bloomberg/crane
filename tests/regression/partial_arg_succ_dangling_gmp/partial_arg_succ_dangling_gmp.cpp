#include "partial_arg_succ_dangling_gmp.h"

mpz_class PartialArgSuccDanglingGmp::add(const mpz_class &n, mpz_class m) {
  if (n <= 0) {
    return m;
  }
  mpz_class p = n - 1;
  return mpz_class(add(p, std::move(m))) + 1;
}

mpz_class PartialArgSuccDanglingGmp::use(const mpz_class &q) {
  return app(
      [&]() {
        mpz_class _pa0 = mpz_class(q) + 1;
        return [=](mpz_class _x0) -> mpz_class {
          return add(_pa0, std::move(_x0));
        };
      }(),
      (0_mpz));
}
