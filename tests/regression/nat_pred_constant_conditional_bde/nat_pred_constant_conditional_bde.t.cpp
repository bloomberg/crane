#include <nat_pred_constant_conditional_bde.h>

#include <iostream>

int main() {
  unsigned int t = NatPredConstantConditionalBde::t;
  unsigned int q = NatPredConstantConditionalBde::q;
  std::cout << t << " " << q << std::endl;
  return (t == 8 && q == 50) ? 0 : 1;
}
