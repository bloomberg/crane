#include "error_ctor_type_from_enclosing_return.h"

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

EOU<Dv> ErrorCtorTypeFromEnclosingReturn::eval_icmp(const Nat &x,
                                                    const Nat &y) {
  return [&]() {
    switch (PeanoNat::eqb(x, y)) {
    case Bool_::TRUE_: {
      return ret<Bool_>(Bool_::TRUE_);
    }
    case Bool_::FALSE_: {
      return EOU<Bool_>::err(
          Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));
    }
    default:
      std::unreachable();
    }
  }().template bind0<Dv>([](Bool_ b) { return ret<Dv>(Dv::dvbool(b)); });
}
