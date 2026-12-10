#include <nat_mod_operand_ternary_gmp.h>

#include <cassert>

int main() {
  assert(NatModOperandTernaryGmp::r1 == 1);
  assert(NatModOperandTernaryGmp::r2 == 1);
  assert(NatModOperandTernaryGmp::r3 == 5);
  return 0;
}
