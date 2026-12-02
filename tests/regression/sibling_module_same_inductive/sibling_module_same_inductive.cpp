#include "sibling_module_same_inductive.h"

Nat
SiblingModuleSameInductive::A::get(const SiblingModuleSameInductive::A::t &x) {
  const auto &[n] = x;
  return n;
}

bool
SiblingModuleSameInductive::B::get(const SiblingModuleSameInductive::B::t &x) {
  const auto &[b] = x;
  return b;
}

Nat SiblingModuleSameInductive::run(const Nat &n) {
  return A::get(A::t::mk(n));
}

bool SiblingModuleSameInductive::run2(bool b) { return B::get(B::t::mk(b)); }
