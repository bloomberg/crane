#include <negated_condition_gmp.h>

#include <cassert>
#include <iostream>
#include <sstream>
#include <string>

// What [t] prints; its answer is checked.
std::string printed(unsigned a, unsigned b) {
  std::ostringstream out;
  auto *old = std::cout.rdbuf(out.rdbuf());
  mpz_class r = NegatedConditionGmp::t(mpz_class(a), mpz_class(b));
  std::cout.rdbuf(old);
  assert(r == 1);
  return out.str();
}

int main() {
  assert(printed(0, 3) == "ne");
  assert(printed(3, 3) == "ge");
  assert(printed(7, 9) == "nex");
  return 0;
}
