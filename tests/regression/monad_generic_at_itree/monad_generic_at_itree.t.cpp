#include <monad_generic_at_itree.h>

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
  assert(printed([] { return MonadGenericAtItree::t(); }, r) == "aab");
  assert(r == 5u);
  assert(printed([] { return MonadGenericAtItree::u(); }, r) == "ccc");
  assert(r == 9u);
  return 0;
}
