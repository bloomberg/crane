#include "itree_map_printing_action.h"

uint64_t ItreeMapPrintingAction::t() {
  auto f = [](std::monostate) { return UINT64_C(3); };
  return std::move(f)([]() {
    std::cout << "b";
    return std::monostate{};
  }());
}
