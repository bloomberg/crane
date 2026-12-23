#include <actions_nested_three_deep.h>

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
  assert(printed([] { return ActionsNestedThreeDeep::t(); }, r) == "");
  assert(r == 2u);
  assert(printed([] { return ActionsNestedThreeDeep::t_choice(true); }, r) == "");
  assert(r == 5u);
  assert(printed([] { return ActionsNestedThreeDeep::t_choice(false); }, r) == "");
  assert(r == 6u);
  return 0;
}
