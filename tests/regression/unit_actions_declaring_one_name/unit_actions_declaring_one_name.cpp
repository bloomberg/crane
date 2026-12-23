#include "unit_actions_declaring_one_name.h"

uint64_t UnitActionsDeclaringOneName::two(uint64_t a, uint64_t b) {
  {
    uint64_t x = a + 1;
    uint64_t y = x * x + x;
    if (y == x + b) {
      std::cout << "a";
    } else {
      std::cout << "b";
    }
  }
  {
    uint64_t x = b + 1;
    uint64_t y = x * x + x;
    if (y == x + a) {
      std::cout << "c";
    } else {
      std::cout << "d";
    }
  }
  return 1;
}

uint64_t UnitActionsDeclaringOneName::three(std::pair<uint64_t, uint64_t> p,
                                            std::pair<uint64_t, uint64_t> q) {
  {
    const auto &[x, y] = p;
    if (x == y + x) {
      std::cout << "a";
    } else {
      std::cout << "b";
    }
  }
  {
    const auto &[x, y] = q;
    if (x == y + x) {
      std::cout << "c";
    } else {
      std::cout << "d";
    }
  }
  return 1;
}

uint64_t UnitActionsDeclaringOneName::four(uint64_t a, uint64_t b) {
  {
    uint64_t z = a * a;
    if (z == z + b) {
    }
  }
  {
    uint64_t z = b * b;
    if (z == z + a) {
    }
  }
  return 3;
}
