#include <itree_ret_answers_action.h>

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
  assert(printed([] { return ItreeRetAnswersAction::t(); }, r) == "maa");
  assert(r == 6u);
  assert(printed([] { return ItreeRetAnswersAction::t_both(); }, r) == "z");
  assert(r == 6u);
  return 0;
}
