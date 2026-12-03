#include "st_loop_returns_array.h"

uint64_t STLoopReturnsArray::v(const bool *, uint64_t i) {
  std::shared_ptr<std::valarray<bool>> a =
      std::make_shared<std::valarray<bool>>(false, 3);
  auto h = [](uint64_t k,
              const std::shared_ptr<std::valarray<bool>> &q)
      -> std::shared_ptr<std::valarray<bool>> {
    while (k != 0) {
      uint64_t k_ = k - 1;
      uint64_t modulo1 = k_ % 3;
      auto value = true;
      (*q)[modulo1] = std::move(value);
      k = k_;
    }
    return crane::any_cast<std::shared_ptr<std::valarray<bool>>>(q);
  };
  std::shared_ptr<std::valarray<bool>> b = h(i, std::move(a));
  uint64_t n = static_cast<uint64_t>(b->size());
  bool x = (*b)[1];
  return x ? n : 0;
}
