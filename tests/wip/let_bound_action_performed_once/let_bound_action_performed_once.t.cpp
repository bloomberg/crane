#include <let_bound_action_performed_once.h>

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
  assert(printed([] { return LetBoundActionPerformedOnce::twice(); }, r) == "xx");
  assert(r == 1u);
  assert(printed([] { return LetBoundActionPerformedOnce::never(); }, r) == "");
  assert(r == 0u);
  assert(printed([] { return LetBoundActionPerformedOnce::after(); }, r) == "yx");
  assert(r == 2u);
  return 0;
}
