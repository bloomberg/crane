#include "fibst_cofix_repro.h"

uint64_t fibst_repro(uint64_t n) {
  auto go = [&](uint64_t *x_view, uint64_t *y_view) -> uint64_t {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    while (true) {
      if (n <= 0) {
        return *x_view;
      }
      uint64_t x_ = *x_view;
      uint64_t y_ = *y_view;
      *x_view = y_;
      *y_view = (x_ + y_);
    }
  };
  if (n <= 2) {
    return n;
  }
  uint64_t x = 0;
  uint64_t y = 1;
  return go(&x, &y);
}

uint64_t FibstCofixReproTests::fibst_repro(uint64_t x0_) {
  return ::fibst_repro(x0_);
}
