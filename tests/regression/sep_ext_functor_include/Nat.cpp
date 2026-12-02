#include "Nat.h"

#include "Datatypes.h"

namespace Nat {
bool leb(const Datatypes::Nat &n, const Datatypes::Nat &m) {
  if (std::holds_alternative<Datatypes::Nat::O>(n.v())) {
    return true;
  } else {
    const auto &[n_] = std::get<Datatypes::Nat::S>(n.v());
    if (std::holds_alternative<Datatypes::Nat::O>(m.v())) {
      return false;
    } else {
      const auto &[m_] = std::get<Datatypes::Nat::S>(m.v());
      return leb(*n_, *m_);
    }
  }
}
} // namespace Nat
