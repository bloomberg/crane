#include "z_gmp.h"

mpz_class ZGMPTest::add_test(const mpz_class &x, const mpz_class &y) {
  return x + y;
}

mpz_class ZGMPTest::mul_test(const mpz_class &x, const mpz_class &y) {
  return x * y;
}

mpz_class ZGMPTest::sub_test(const mpz_class &m, const mpz_class &n) {
  return m - n;
}

mpz_class ZGMPTest::abs_test(const mpz_class &z) { return abs(z); }

mpz_class ZGMPTest::opp_test(const mpz_class &x) { return -x; }

bool ZGMPTest::eqb_test(const mpz_class &x, const mpz_class &y) {
  return x == y;
}

bool ZGMPTest::ltb_test(const mpz_class &x, const mpz_class &y) {
  return x < y;
}

bool ZGMPTest::leb_test(const mpz_class &x, const mpz_class &y) {
  return x <= y;
}

mpz_class ZGMPTest::z_sign(const mpz_class &z) {
  if (z == 0) {
    return (0_mpz);
  }
  if (z > 0) {
    return (1_mpz);
  }
  return (-1_mpz);
}
