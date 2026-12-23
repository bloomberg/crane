#include "nested_suspended_action_ir.h"

void NestedSuspendedActionIr::four(const crane::fn<std::monostate()> &m) {
  twice([=, m = m]() {
    twice(m);
    return std::monostate{};
  });
}

uint64_t NestedSuspendedActionIr::t() {
  four([]() {
    std::cout << "x";
    return std::monostate{};
  });
  return 1;
}
