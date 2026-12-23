#include "record_action_choice_in_closure_ir.h"

uint64_t RecordActionChoiceInClosureIr::t() {
  crane::fn<void(uint64_t)> f = [](uint64_t) {
    pick<crane::fn<std::monostate()>>(
        true,
        []() {
          std::cout << "a";
          return std::monostate{};
        },
        []() { return std::monostate{}; })();
  };
  f(UINT64_C(2));
  f(UINT64_C(3));
  return 1;
}
