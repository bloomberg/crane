#include "st_constant_array_view.h"

std::shared_ptr<std::vector<uint64_t>> STConstantArrayView::make(uint64_t n) {
  return std::make_shared<std::vector<uint64_t>>(n, 3);
}
