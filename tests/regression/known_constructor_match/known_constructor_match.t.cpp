// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <cassert>
#include <known_constructor_match.h>

int main() {
  assert(KnownConstructorMatch::first_plus_length(List<uint64_t>::nil()) == 0);
  assert(KnownConstructorMatch::first_plus_length(List<uint64_t>::cons(
             5, List<uint64_t>::cons(1, List<uint64_t>::nil()))) == 11);
  return 0;
}
