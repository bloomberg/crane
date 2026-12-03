#include "erased_arg_callable_spelled_std_function.h"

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

bool PeanoNat::ltb(const Nat &n, const Nat &m) { return leb(Nat::s(n), m); }

bool small_dec(const Nat &n) {
  return Bool::bool_dec(
      PeanoNat::ltb(
          n, Nat::s(Nat::s(Nat::s(Nat::s(
                 Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))))))),
      true);
}

bool allsmall(const List<Nat> &l) {
  return forall_dec<Nat>(l, [](const Nat &a) { return small_dec(a); });
}

bool Bool::bool_dec(bool b1, bool b2) {
  if (b1) {
    return b2;
  }
  return !b2;
}
