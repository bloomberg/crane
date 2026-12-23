#include "record_action_choice_in_closure_ir.h"

uint64_t RecordActionChoiceInClosureIr::t() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto pick_1 =
      crane::immortal(pick<crane::fn<std::monostate(std::monostate)>>(
          true,
          [](std::monostate) {
            std::cout << "a";
            return std::monostate{};
          },
          [](std::monostate) { return std::monostate{}; }));
  crane::fn<void(uint64_t)> f =
      [=](uint64_t) { return pick_1(std::monostate{}); };
  f(UINT64_C(2));
  f(UINT64_C(3));
  return 1;
}
