#include "arena_composite.h"

Bool_ PeanoNat::leb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return Bool_::TRUE_;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return Bool_::FALSE_;
    } else {
      const auto &[m_] = std::get<Nat::S>(m.v());
      return leb(*n_, *m_);
    }
  }
}

Bool_ PeanoNat::ltb(const Nat &n, const Nat &m) { return leb(Nat::s(n), m); }

Nat PeanoNat::max(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return m;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return n;
    } else {
      const auto &[m_] = std::get<Nat::S>(m.v());
      return Nat::s(max(*n_, *m_));
    }
  }
}
