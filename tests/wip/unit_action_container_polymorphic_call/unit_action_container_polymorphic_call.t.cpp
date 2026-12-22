#include <unit_action_container_polymorphic_call.h>

#include <cassert>
#include <iostream>
#include <sstream>
#include <string>

// What [f] prints; its answer goes to [r].
template <typename F> std::string printed(F f, uint64_t &r) {
  std::ostringstream out;
  auto *old = std::cout.rdbuf(out.rdbuf());
  r = f();
  std::cout.rdbuf(old);
  return out.str();
}

int main() {
  uint64_t r = 0;
  assert(printed([] { return UnitActionContainerPolymorphicCall::t(); }, r) == "ab");
  assert(r == 2u);
  assert(printed([] { return UnitActionContainerPolymorphicCall::t_option(); }, r) == "a");
  assert(r == 1u);
  return 0;
}
