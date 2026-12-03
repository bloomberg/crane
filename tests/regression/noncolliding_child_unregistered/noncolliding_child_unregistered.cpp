#include "noncolliding_child_unregistered.h"

bool PeanoNat::leb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return true;
  }
  const auto &[n_] = std::get<Nat::S>(n.v());
  if (std::holds_alternative<Nat::O>(m.v())) {
    return false;
  }
  const auto &[m_] = std::get<Nat::S>(m.v());
  return leb(*n_, *m_);
}

bool PeanoNat::eq_dec(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return true;
    }
    return false;
  } else {
    const auto &[n0] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    }
    const auto &[n1] = std::get<Nat::S>(m.v());
    bool s = eq_dec(*n0, *n1);
    return s;
  }
}

Nat AstLib::pick(Nat a, Nat b) {
  if (PeanoNat::leb(a, b)) {
    return b;
  }
  return a;
}

bool AstLib::RawIDOrd::eq_dec(const AstLib::RawIDOrd::t &x,
                              const AstLib::RawIDOrd::t &y) {
  return x.raw_id_dec(y);
}

bool AstLib::eq_dec_raw_id(const Raw_id &a, const Raw_id &b) {
  return AstLib::RawIDOrd::eq_dec(a, b);
}

bool via_non_colliding(const Raw_id &a, const Raw_id &b) {
  return AstLib::RawIDOrd::eq_dec(a, b);
}

Nat via_colliding(Nat a, Nat b) {
  return AstLib::pick(std::move(a), std::move(b));
}

bool via_file(const Raw_id &a, const Raw_id &b) {
  return AstLib::eq_dec_raw_id(a, b);
}

Nat keep_coll(const Collider &r) {
  if (std::holds_alternative<Collider::Tag0>(r.v())) {
    return Nat::o();
  }
  const auto &[n] = std::get<Collider::Tag1>(r.v());
  return n;
}
