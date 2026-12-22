#include "nested_suspended_action_ir.h"

void NestedSuspendedActionIr::four(const crane::fn<void(std::monostate)> &m) {
  twice([=, m = m](std::monostate) {
    twice(m);
    return std::monostate{};
  });
}

uint64_t NestedSuspendedActionIr::t() {
  four([](std::monostate) {
    std::cout << "x";
    return std::monostate{};
  });
  return 1;
}
