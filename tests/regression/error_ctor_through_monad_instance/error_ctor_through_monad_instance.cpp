#include "error_ctor_through_monad_instance.h"

Bool_ PeanoNat::eqb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return Bool_::TRUE_;
    } else {
      return Bool_::FALSE_;
    }
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return Bool_::FALSE_;
    } else {
      const auto &[m_] = std::get<Nat::S>(m.v());
      return eqb(*n_, *m_);
    }
  }
}

EOU<Dv> ErrorCtorThroughMonadInstance::eval_icmp(const Nat &x, const Nat &y) {
  return EOU_monad::template bind<Bool_, Dv>(
      [&]() {
        switch (PeanoNat::eqb(x, y)) {
        case Bool_::TRUE_: {
          return EOU_monad::template ret<Bool_>(Bool_::TRUE_);
        }
        case Bool_::FALSE_: {
          return EOU<Bool_>::err(
              Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
        }
        default:
          std::unreachable();
        }
      }(),
      [](Bool_ b) { return EOU_monad::template ret<Dv>(Dv::dvbool(b)); });
}
