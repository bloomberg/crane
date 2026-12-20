// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <persistent_array_literal.h>
#include <cassert>

int main() {
  using P = PersistentArrayLiteral;
  assert(P::third == 4);
  assert(P::past_end == 9);
  assert(P::size == 5);
  assert(P::digits.default_value() == 9);
  assert(P::inline_get(3) == 8);
  assert(P::inline_get(4) == 0);
  assert(P::picked_default == 4);
  assert(P::updated == 42);
  assert(P::corner == 4);
  assert(P::grid.get(5).length() == 0);
  assert(P::squares.get(2) == 4);
  assert(P::squares.length() == 3);
  return 0;
}
