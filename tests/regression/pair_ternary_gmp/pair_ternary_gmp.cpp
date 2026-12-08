#include "pair_ternary_gmp.h"

std::pair<mpz_class, mpz_class>
PairTernaryGmp::f(bool c, const mpz_class &a, const mpz_class &b,
                  const mpz_class &e) {
  if (c) {
    return std::make_pair(a - e, b + e);
  }
  return std::make_pair(a - e, b - e);
}
