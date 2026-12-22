#include <nested_action_let_occurrence_ir.h>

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
  assert(printed([] { return NestedActionLetOccurrenceIr::t(); }, r) == "bbbb");
  assert(r == 1u);
  assert(printed([] { return NestedActionLetOccurrenceIr::t_fun(); }, r) == "4353");
  assert(r == 3u);
  return 0;
}
