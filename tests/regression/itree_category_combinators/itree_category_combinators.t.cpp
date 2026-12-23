#include <itree_category_combinators.h>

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
  assert(printed([] { return ItreeCategoryCombinators::t_cat(); }, r) == "fg");
  assert(r == 8u);
  assert(printed([] { return ItreeCategoryCombinators::t_case(); }, r) == "g");
  assert(r == 1u);
  assert(printed([] { return ItreeCategoryCombinators::t_id(); }, r) == "");
  assert(r == 5u);
  assert(printed([] { return ItreeCategoryCombinators::t_loop(); }, r) == "lll");
  assert(r == 7u);
  assert(printed([] { return ItreeCategoryCombinators::t_fun; }, r) == "");
  assert(r == 8u);
  return 0;
}
