// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "invoked_lambda_statements.h"

#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <utility>

using T = InvokedLambdaStatements;
using L = List<uint64_t>;

int main() {
  const L none = L::nil();
  const L some = L::cons(3, L::cons(5, L::nil()));

  assert(T::two_heads(some, some) == 304);
  assert(T::two_heads(none, some) == 704);
  assert(T::two_heads(some, none) == 303);

  // x = 2 * 3, y = 4 + 5 + x.
  assert(T::shadowed_pairs(1, 2, std::make_pair(2, 3), std::make_pair(4, 5)) ==
         1000 + 200 + 60 + 15);

  assert(T::nested_lets(true, some) == 32 + 2);
  assert(T::nested_lets(true, none) == 2);
  assert(T::nested_lets(false, some) == 2);

  assert(T::counted(some) == 9);
  assert(T::counted(none) == 1);

  assert(T::constant == 10);

  // Each element but 0 adds its predecessor.
  assert(T::kept(10, L::cons(0, some), [](uint64_t n) { return n; }) == 16);

  std::ostringstream out;
  auto *cout = std::cout.rdbuf(out.rdbuf());
  const uint64_t a = T::said(true, some);
  const uint64_t b = T::said(false, none);
  std::cout.rdbuf(cout);
  assert(a == 3 && b == 0);
  assert(out.str() == "yes\nnone\n");

  std::cout << "All invoked_lambda_statements tests passed!\n";
  return 0;
}
