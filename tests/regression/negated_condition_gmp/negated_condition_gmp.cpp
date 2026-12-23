#include "negated_condition_gmp.h"

mpz_class NegatedConditionGmp::t(const mpz_class &a, const mpz_class &b) {
  if (!(a < b)) {
    std::cout << "ge";
  }
  if (!(a == b)) {
    std::cout << "ne";
  }
  if (!(a <= b && b <= (5_mpz))) {
    std::cout << "x";
  }
  return (1_mpz);
}
