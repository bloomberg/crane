#include "member_calls_later.h"

bool PeanoNat::leb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return true;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    } else {
      const auto &[m_] = std::get<Nat::S>(m.v());
      return leb(*n_, *m_);
    }
  }
}

Nat Helper::pick(Nat a, Nat b) {
  if (PeanoNat::leb(a, b)) {
    return b;
  }
  return a;
}
