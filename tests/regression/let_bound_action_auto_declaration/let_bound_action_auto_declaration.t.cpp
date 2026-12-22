#include <let_bound_action_auto_declaration.h>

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
  std::istringstream in("ab\nabc\n");
  std::cin.rdbuf(in.rdbuf());
  uint64_t r = 0;
  assert(printed([] { return LetBoundActionAutoDeclaration::t(); }, r) == "");
  assert(r == 23u);
  return 0;
}
