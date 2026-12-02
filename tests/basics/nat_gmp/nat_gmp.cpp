#include "nat_gmp.h"

mpz_class NatGMPTest::add_test(const mpz_class &n, const mpz_class &m) {
  return n + m;
}

mpz_class NatGMPTest::mul_test(const mpz_class &n, const mpz_class &m) {
  return n * m;
}

mpz_class NatGMPTest::sub_test(const mpz_class &n, const mpz_class &m) {
  return n >= m ? n - m : mpz_class(0);
}

bool NatGMPTest::eqb_test(const mpz_class &n, const mpz_class &m) {
  return n == m;
}

bool NatGMPTest::ltb_test(const mpz_class &n, const mpz_class &m) {
  return n < m;
}

bool NatGMPTest::leb_test(const mpz_class &n, const mpz_class &m) {
  return n <= m;
}

mpz_class NatGMPTest::pred_test(const mpz_class &n) {
  return n > 0 ? n - 1 : n;
}

mpz_class NatGMPTest::match_test(const mpz_class &n) {
  if (n <= 0) {
    return (42_mpz);
  }
  mpz_class m = n - 1;
  return m;
}

mpz_class NatGMPTest::add_big(const mpz_class &n) { return n + (200_mpz); }
