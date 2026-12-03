#include "nested_owner_two_template_heads.h"

bool PeanoNat::eqb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return true;
    }
    return false;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    }
    const auto &[m_] = std::get<Nat::S>(m.v());
    return eqb(*n_, *m_);
  }
}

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

bool PeanoNat::odd(const Nat &n) { return !even(n); }

Nat Tally::bump(const Nat &n) { return Nat::s(n); }

Bag::bag<Nat> roundtrip(Bag::bag<Nat> b) { return b; }

bool count_odd_is(const Bag::bag<Nat> &b, const Nat &n) {
  return PeanoNat::eqb(b.countIf(PeanoNat::odd), n);
}

Bag::bag<Nat> round(Bag::bag<Nat> b) { return roundtrip(std::move(b)); }
