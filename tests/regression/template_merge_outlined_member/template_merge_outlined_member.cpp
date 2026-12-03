#include "template_merge_outlined_member.h"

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

Nat Tally::bump(const Nat &n) { return Nat::s(n); }

Box<Nat> roundtrip(Box<Nat> x) { return x; }

bool sz_is(const Box<Nat> &b, const Nat &n) {
  return PeanoNat::eqb(b.size(), n);
}

Box<Nat> round(Box<Nat> x) { return roundtrip(std::move(x)); }
