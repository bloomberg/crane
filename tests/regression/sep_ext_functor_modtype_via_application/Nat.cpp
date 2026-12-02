#include "Nat.h"

#include "Datatypes.h"

namespace Nat {
Datatypes::Nat add(const Datatypes::Nat &n, Datatypes::Nat m) {
  if (std::holds_alternative<Datatypes::Nat::O>(n.v())) {
    return m;
  } else {
    const auto &[p] = std::get<Datatypes::Nat::S>(n.v());
    return Datatypes::Nat::s(add(*p, std::move(m)));
  }
}

bool eqb(const Datatypes::Nat &n, const Datatypes::Nat &m) {
  if (std::holds_alternative<Datatypes::Nat::O>(n.v())) {
    if (std::holds_alternative<Datatypes::Nat::O>(m.v())) {
      return true;
    } else {
      return false;
    }
  } else {
    const auto &[n_] = std::get<Datatypes::Nat::S>(n.v());
    if (std::holds_alternative<Datatypes::Nat::O>(m.v())) {
      return false;
    } else {
      const auto &[m_] = std::get<Datatypes::Nat::S>(m.v());
      return eqb(*n_, *m_);
    }
  }
}
} // namespace Nat
