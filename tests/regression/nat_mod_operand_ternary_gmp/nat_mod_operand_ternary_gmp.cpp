#include "nat_mod_operand_ternary_gmp.h"

mpz_class NatModOperandTernaryGmp::f(const mpz_class &i) {
  mpz_class mul1 = i * (5_mpz);
  if (((97_mpz) ? mul1 % (97_mpz) : mul1) == (6_mpz)) {
    return (1_mpz);
  }
  return (2_mpz);
}

mpz_class NatModOperandTernaryGmp::g(const mpz_class &i) {
  mpz_class add1 = i + (5_mpz);
  if (((97_mpz) ? add1 % (97_mpz) : add1) < (7_mpz)) {
    return (1_mpz);
  }
  return (2_mpz);
}

mpz_class NatModOperandTernaryGmp::h(const mpz_class &a, const mpz_class &x) {
  mpz_class add1 = x + (1_mpz);
  if ((add1 ? a / add1 : mpz_class(0)) == (2_mpz)) {
    return (5_mpz);
  }
  return (6_mpz);
}
