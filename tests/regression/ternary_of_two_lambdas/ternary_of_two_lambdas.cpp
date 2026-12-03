#include "ternary_of_two_lambdas.h"

bool PeanoNat::even(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return true;
  }
  const auto &[n0] = std::get<Nat::S>(n.v());
  if (std::holds_alternative<Nat::O>(n0->v())) {
    return false;
  }
  const auto &[n_] = std::get<Nat::S>(n0->v());
  return even(*n_);
}

Nat f_even(const Nat &n, Nat m) { return n.add(std::move(m)); }

Nat f_odd(const Nat &n, const Nat &m) { return n.mul(m); }

Nat pick(const Nat &n, Nat x) {
  return PeanoNat::even(n) ? f_even(n, std::move(x)) : f_odd(n, x);
}

Nat go(const Nat &n, Nat x) { return pick(n, std::move(x)); }
