#include "rec_unit_computed_answer.h"

void RecUnitComputedAnswer::f(bool x, uint64_t n) {
  crane::rec<uint64_t, std::monostate>(
      [=](uint64_t k) -> std::monostate {
        if (k == 0) {
          return std::monostate{};
        }
        if (x) {
          return std::monostate{};
        }
        return std::monostate{};
      },
      n);
}

uint64_t RecUnitComputedAnswer::t() {
  f(true, 0);
  f(false, 1);
  return 3;
}
