// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_nested_abstraction.h>

#include <cassert>
#include <iostream>

using M = Rank2NestedAbstraction;

int main() {
  // The inner abstraction pairs its own [U] with the outer [T]: [fst]
  // hands back [7], the [U] value.
  const Nat &n = M::test;
  assert(std::holds_alternative<Nat::S>(n.v()));
  assert(M::test2 == Bool_::TRUE_);
  std::cout << "rank2_nested_abstraction: PASSED" << std::endl;
  return 0;
}
