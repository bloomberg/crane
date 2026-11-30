// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "st_constant_array_view.h"

#include <iostream>

int main() {
  const auto &[xn, xs] = STConstantArrayView::c;
  const auto &[x, n] = xn;
  const auto *head = std::get_if<List<uint64_t>::Cons>(&xs.v());
  bool ok = x == 3 && n == 2 && head && head->a == 5;
  if (!ok) {
    std::cout << "st_constant_array_view: wrong constant" << std::endl;
    return 1;
  }
  std::cout << "All st_constant_array_view tests passed!" << std::endl;
  return 0;
}
