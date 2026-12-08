#include "ternary_operand_gmp.h"

std::pair<mpz_class, mpz_class> TernaryOperandGmp::f(bool c, const mpz_class &a,
                                                     const mpz_class &b) {
  return std::make_pair(a, c ? mpz_class(a + b) : mpz_class(a - b));
}

mpz_class TernaryOperandGmp::g(bool c, const mpz_class &a, const mpz_class &b) {
  return a * (c ? mpz_class(a + b) : mpz_class(a - b));
}
