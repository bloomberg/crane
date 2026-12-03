#include "collision_wrapper_drops_child_module.h"

bool PeanoNat::eqb(const Nat &n, const Nat &m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<Nat::O>(m.v())) {
      return true;
    }
    return false;
  } else {
    const auto &[n_] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<Nat::O>(m.v())) {
      return false;
    }
    const auto &[m_] = std::get<Nat::S>(m.v());
    return eqb(*n_, *m_);
  }
}

bool AstLike::IdentDec::eq_dec(const Nat &n, const Nat &m) {
  return PeanoNat::eqb(n, m);
}

bool AstLike::RawIDOrdDec::eq_dec(const Nat &n, const Nat &m) {
  return PeanoNat::eqb(n, m);
}

bool AstLike::Ord::cmp(const AstLike::Raw_id &x, const AstLike::Raw_id &y) {
  return PeanoNat::eqb(x.tag(), y.tag());
}

bool AstLike::Ord::compare(const AstLike::Raw_id &x, const AstLike::Raw_id &y) {
  return !cmp(x, y);
}

::Ident to_ident(const AstLike::Raw_id &k) {
  if (std::holds_alternative<AstLike::Raw_id::Name>(k.v())) {
    const auto &[n] = std::get<AstLike::Raw_id::Name>(k.v());
    return ::Ident::global(n);
  } else {
    const auto &[n] = std::get<AstLike::Raw_id::Anon>(k.v());
    return ::Ident::local(n);
  }
}

std::pair<::Ident, std::pair<std::pair<bool, bool>, bool>>
both(const AstLike::Raw_id &k) {
  return std::make_pair(
      to_ident(k),
      std::make_pair(
          std::make_pair(AstLike::Ident::eq_dec(k.tag(), Nat::s(Nat::o())),
                         AstLike::RawIDOrd::eq_dec(k.tag(), Nat::s(Nat::o()))),
          AstLike::Ord::compare(k, k)));
}
