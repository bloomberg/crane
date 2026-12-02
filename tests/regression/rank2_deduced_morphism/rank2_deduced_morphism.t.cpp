// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_deduced_morphism.h>

#include <cassert>
#include <iostream>

namespace {

/// The [nat] [n] as an [int].
int to_int(const Nat &n) {
  int acc = 0;
  const Nat *cur = &n;
  while (std::holds_alternative<Nat::S>(cur->v())) {
    ++acc;
    cur = std::get<Nat::S>(cur->v()).a0.get();
  }
  return acc;
}

} // namespace

using M = Rank2DeducedMorphism;

int main() {
  const auto &[n, b] = M::test;
  assert(to_int(n) == 3);
  assert(b == Bool_::TRUE_);

  const auto &[ns, bs] = M::morphed;
  assert(std::holds_alternative<List<Nat>::Cons>(ns.v()));
  assert(std::holds_alternative<List<Bool_>::Nil>(bs.v()));

  // A generic lambda deduced from its argument stands in for the handler:
  // no type tag is passed.
  const auto &[n2, b2] =
      M::both([]<typename X>(const M::box<X> &bx) { return bx.a0; });
  assert(to_int(n2) == 3 && b2 == Bool_::TRUE_);

  std::cout << "rank2_deduced_morphism: PASSED" << std::endl;
  return 0;
}
