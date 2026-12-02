#include "error_ctor_through_reified_instance.h"

bool PeanoNat::eqb(const Nat &n, const Nat &m) {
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
      return eqb(*n_, *m_);
    }
  }
}

EOU<Dv> ErrorCtorThroughReifiedInstance::eval_icmp(const Nat &x, const Nat &y) {
  return EOU_monad::template bind<bool, Dv>(
      PeanoNat::eqb(x, y)
          ? EOU_monad::template ret<bool>(true)
          : EOU<bool>::err(Nat::s(
                Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))))),
      [](bool b) { return EOU_monad::template ret<Dv>(Dv::dvbool(b)); });
}
