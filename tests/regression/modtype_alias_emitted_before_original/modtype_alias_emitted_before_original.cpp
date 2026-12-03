#include "modtype_alias_emitted_before_original.h"

bool PeanoNat::eq_dec(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return true;
    }
    return false;
  } else {
    const auto &[n0] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    }
    const auto &[n1] = std::get<Nat::S>(m.v());
    bool s = eq_dec(*n0, *n1);
    return s;
  }
}

bool NatDec::eq_dec(const NatDec::t &n, const NatDec::t &m) {
  return PeanoNat::eq_dec(n, m);
}

bool go(const Nat &a, const Nat &b) { return MN::same(a, b); }
