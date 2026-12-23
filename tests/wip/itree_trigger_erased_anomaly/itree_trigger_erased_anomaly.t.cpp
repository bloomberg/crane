#include <itree_trigger_erased_anomaly.h>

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
  assert(printed([] { return ItreeTriggerErasedAnomaly::t(); }, r) == "a\n");
  assert(r == 1u);
  assert(printed([] { return ItreeTriggerErasedAnomaly::t_rec(); }, r) == "");
  assert(r == 4u);
  return 0;
}
