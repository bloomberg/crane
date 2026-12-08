#include <ternary_operand_gmp.h>

#include <cassert>

int main() {
  using M = TernaryOperandGmp;
  assert(M::m == -1);
  assert(M::n == 10);
  return 0;
}
