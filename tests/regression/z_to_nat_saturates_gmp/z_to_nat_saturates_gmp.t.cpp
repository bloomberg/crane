#include <z_to_nat_saturates_gmp.h>

#include <cassert>

int main() {
  using M = ZToNatSaturatesGmp;
  assert(M::m == mpz_class("5000000000"));
  assert(M::z64 == mpz_class("18446744073709551617"));
  assert(M::zneg == 0);
  assert(M::n32 == mpz_class("5000000000"));
  assert(M::n64 == mpz_class("18446744073709551621"));
  assert(M::p32 == mpz_class("5000000003"));
  assert(M::p64 == mpz_class("18446744073709551623"));
  assert(M::round_trip == mpz_class("18446744073709551617"));
  assert(M::of_int == mpz_class("5000000000"));
  return 0;
}
