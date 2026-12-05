#include <z_to_nat_saturates_gmp.h>

#include <cassert>

int main() {
  using M = ZToNatSaturatesGmp;
  assert(M::m == mpz_class("5000000000"));
  return 0;
}
