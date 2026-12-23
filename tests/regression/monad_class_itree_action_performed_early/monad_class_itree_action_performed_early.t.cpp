#include <monad_class_itree_action_performed_early.h>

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
  assert(printed([] { return MonadClassItreeActionPerformedEarly::t(); }, r) == "tt");
  assert(r == 4u);
  assert(printed([] { return MonadClassItreeActionPerformedEarly::t_when(); }, r) == "");
  assert(r == 3u);
  return 0;
}
