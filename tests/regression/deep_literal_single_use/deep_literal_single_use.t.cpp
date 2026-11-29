// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <deep_literal_single_use.h>

#include <cassert>
#include <iostream>

static unsigned to_uint(const Nat::nat &n) {
  unsigned k = 0;
  const Nat::nat *p = &n;
  while (std::holds_alternative<Nat::nat::S>(p->v())) {
    ++k;
    p = std::get<Nat::nat::S>(p->v()).a0.get();
  }
  return k;
}

int main() {
  assert(to_uint(DeepLiteralSingleUse::t_1) == 2);
  assert(to_uint(DeepLiteralSingleUse::t_2) == 3);
  std::cout << "deep_literal_single_use: PASSED" << std::endl;
  return 0;
}
