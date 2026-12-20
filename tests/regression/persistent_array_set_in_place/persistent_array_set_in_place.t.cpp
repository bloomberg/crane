// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <persistent_array_set_in_place.h>
#include <cassert>

int main() {
  using P = PersistentArraySetInPlace;
  // A million sets: in place this is instant; copying, it never finishes.
  assert(P::big.length() == 1000000);
  assert(P::big.get(0) == 0);
  assert(P::big.get(999) == 1);
  assert(P::big.get(999999) == 1);
  assert(P::big.get(1000000) == 7);  // the default

  List<int64_t> l = List<int64_t>::nil();
  for (int64_t i = 0; i < 100000; ++i) l = List<int64_t>::cons(i, l);
  auto start = persistent_array<uint64_t>(100000, 0);
  auto filled = P::by_fold(l, start);
  assert(filled.get(99999) == 1);
  assert(start.get(99999) == 0);  // still held here, so copied once

  assert(P::kept.first == 0 && P::kept.second == 5);
  auto [ab, c] = P::branches;
  assert(ab.first == 0 && ab.second == 1 && c == 2);
  return 0;
}
