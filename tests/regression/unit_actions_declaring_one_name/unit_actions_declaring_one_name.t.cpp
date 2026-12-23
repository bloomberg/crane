#include <unit_actions_declaring_one_name.h>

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
  assert(printed([] { return UnitActionsDeclaringOneName::two(1, 2); }, r) == "bd");
  assert(r == 1u);
  assert(printed([] { return UnitActionsDeclaringOneName::three({1, 0}, {1, 1}); }, r) == "ad");
  assert(r == 1u);
  assert(UnitActionsDeclaringOneName::four(1, 2) == 3u);
  return 0;
}
