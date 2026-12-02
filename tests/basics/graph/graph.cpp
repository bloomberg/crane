#include "graph.h"

bool nat_eqb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return true;
    } else {
      return false;
    }
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    } else {
      const auto &[m_] = std::get<Nat::S>(m.v());
      return nat_eqb(*n_, *m_);
    }
  }
}
