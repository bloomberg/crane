#include "collision_struct_class_concept.h"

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

bool AstLike::eq(const Nat &n, const Nat &m) { return PeanoNat::eqb(n, m); }

Ident to_ident(const Nat &n) { return Ident::global(n); }
