#include "method_body_names_later_struct.h"

Comparison PeanoNat::compare(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return Comparison::EQ;
    }
    return Comparison::LT;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return Comparison::GT;
    }
    const auto &[m_] = std::get<Nat::S>(m.v());
    return compare(*n_, *m_);
  }
}

Comparison Arith::norm(Comparison c) { return c; }

Zed Arith::roundtrip(Zed x) { return x; }

bool le(const Zed &x, const Zed &y) { return x.le_dec(y); }

Zed round(Zed x) { return Arith::roundtrip(std::move(x)); }
