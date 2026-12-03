#include "instance_in_collision_wrapper_named_bare.h"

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

bool AstLike::eq(const Nat &n, const Nat &m) { return PeanoNat::eqb(n, m); }

Nat AstLike::combine(const Nat &n, Nat m) { return n.add(std::move(m)); }

Ident to_ident(const AstLike::Raw_id &k) {
  if (std::holds_alternative<AstLike::Raw_id::Name>(k.v())) {
    const auto &[n] = std::get<AstLike::Raw_id::Name>(k.v());
    return Ident::global(n);
  } else {
    const auto &[n] = std::get<AstLike::Raw_id::Anon>(k.v());
    return Ident::local(n);
  }
}

std::pair<Nat, std::optional<Nat>>
find(const AstLike::Raw_id &k, const List<std::pair<AstLike::Raw_id, Nat>> &l) {
  return std::make_pair(
      k.describe(),
      Lookup::assoc<AstLike::eq_dec_raw_id, AstLike::Raw_id, Nat>(k, l));
}

std::pair<Ident, std::pair<Nat, std::optional<Nat>>>
both(const AstLike::Raw_id &k, const List<std::pair<AstLike::Raw_id, Nat>> &l) {
  return std::make_pair(to_ident(k), find(k, l));
}

std::pair<Nat, std::optional<Nat>>
both_at_one_site(const AstLike::Raw_id &k,
                 const List<std::pair<AstLike::Raw_id, Nat>> &l) {
  return std::make_pair(
      AstLike::combine(k.describe(), Nat::s(Nat::o())),
      Lookup::assoc<AstLike::eq_dec_raw_id, AstLike::Raw_id, Nat>(k, l));
}
