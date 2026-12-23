#include "continuation_unit_action_bound_ir.h"

uint64_t ContinuationUnitActionBoundIr::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto clift_1 = crane::immortal(clift<std::monostate>([]() {
    std::cout << "a";
    return std::monostate{};
  }));
  return clift_1([](std::monostate) { return UINT64_C(1); });
}
