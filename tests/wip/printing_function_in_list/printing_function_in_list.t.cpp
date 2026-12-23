#include <printing_function_in_list.h>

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
  assert(printed([] { return PrintingFunctionInList::t(); }, r) == "zz");
  assert(r == 1u);
  assert(printed([] { return PrintingFunctionInList::t_let(); }, r) == "zz");
  assert(r == 1u);
  return 0;
}
