#include "fibst_cofix_repro.h"

uint64_t fibst_repro(uint64_t n) {
  auto go = [&](uint64_t *x_view, uint64_t *y_view) -> uint64_t {
    // Tail recursion as a loop.
    while (n != 0) {
      uint64_t x_ = *x_view;
      uint64_t y_ = *y_view;
      *x_view = y_;
      *y_view = x_ + y_;
    }
    return *x_view;
  };
  if (n <= 2) {
    return n;
  }
  uint64_t x = 0;
  uint64_t y = 1;
  return go(&x, &y);
}

uint64_t FibstCofixReproTests::fibst_repro(uint64_t n) {
  return ::fibst_repro(n);
}
