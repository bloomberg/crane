#include <pair_ternary_gmp.h>

#include <cassert>

int main() {
  using M = PairTernaryGmp;
  assert(M::m == 5);
  return 0;
}
