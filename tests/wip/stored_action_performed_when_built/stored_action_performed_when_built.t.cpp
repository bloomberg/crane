#include <stored_action_performed_when_built.h>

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
  assert(printed([] { return StoredActionPerformedWhenBuilt::of_option(); }, r) == "xx");
  assert(r == 1u);
  assert(printed([] { return StoredActionPerformedWhenBuilt::of_pair(); }, r) == "yxx");
  assert(r == 2u);
  assert(printed([] { return StoredActionPerformedWhenBuilt::of_list(); }, r) == "xyxy");
  assert(r == 3u);
  assert(printed([] { return StoredActionPerformedWhenBuilt::of_record(); }, r) == "zxx");
  assert(r == 4u);
  return 0;
}
