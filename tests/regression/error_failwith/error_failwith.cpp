#include "error_failwith.h"

uint64_t ErrorFailwith::safe_div(uint64_t a, uint64_t b) {
  if (b == 0) {
    return [&]() -> uint64_t {
      throw std::runtime_error(std::string("div by zero"));
    }();
  }
  return b != 0 ? a / b : 0;
}

uint64_t ErrorFailwith::result() { return safe_div(10, 2); }
