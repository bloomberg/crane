#include "SeparateExtraction.h"
#include <utility>

namespace SeparateExtraction {
uint64_t sep_add(uint64_t n, uint64_t m) { return n + m; }

uint64_t color_to_nat(Color c) {
  switch (c) {
  case Color::RED: {
    return 1;
  }
  case Color::GREEN: {
    return 2;
  }
  case Color::BLUE: {
    return 3;
  }
  default:
    std::unreachable();
  }
}
} // namespace SeparateExtraction
