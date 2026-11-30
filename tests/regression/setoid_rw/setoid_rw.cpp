#include "setoid_rw.h"

uint64_t SetoidRw::mod3(uint64_t n) { return n % 3; }

uint64_t SetoidRw::classify_mod3(uint64_t n) {
  auto _cs = mod3(n);
  if (_cs <= 0) {
    return 0;
  }
  uint64_t n0 = _cs - 1;
  if (n0 <= 0) {
    return 1;
  }
  return 2;
}

uint64_t SetoidRw::add_mod3(uint64_t x, uint64_t y) { return mod3(x + y); }
