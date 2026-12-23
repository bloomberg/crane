#include <unit_erased_where_crane_decides.h>

#include <cassert>
#include <iostream>
#include <sstream>
#include <string>
#include <type_traits>

// What [f] prints; its answer goes to [r].
template <typename F> std::string printed(F f, uint64_t &r) {
  std::ostringstream out;
  auto *old = std::cout.rdbuf(out.rdbuf());
  r = f();
  std::cout.rdbuf(old);
  return out.str();
}

int main() {
  // What the rule says of the types, not only of what runs.
  static_assert(std::is_void_v<decltype(UnitErasedWhereCraneDecides::say(""))>);
  static_assert(std::is_enum_v<UnitErasedWhereCraneDecides::Sig>);
  uint64_t r = 0;
  assert(printed([] { return UnitErasedWhereCraneDecides::t(); }, r) == "aabx");
  assert(r == 12u);
  return 0;
}
