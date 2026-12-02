#include "file_struct_empty_qualifier.h"

Positive Pos::succ(const Positive &x) {
  if (std::holds_alternative<Positive::XI>(x.v())) {
    const auto &[p] = std::get<Positive::XI>(x.v());
    return Positive::xo(succ(*p));
  } else if (std::holds_alternative<Positive::XO>(x.v())) {
    const auto &[p] = std::get<Positive::XO>(x.v());
    return Positive::xi(crane::shared_child(p));
  } else {
    return Positive::xo(Positive::xh());
  }
}

N BinNat::succ(const N &n) {
  if (std::holds_alternative<N::N0>(n.v())) {
    return N::npos(Positive::xh());
  } else {
    const auto &[p] = std::get<N::Npos>(n.v());
    return N::npos(Pos::succ(p));
  }
}

N FileStructEmptyQualifier::a(const List<Nat> &l) {
  return Helpers::length<Nat>(l);
}

std::optional<List<Nat>> FileStructEmptyQualifier::b(const List<Nat> &l) {
  return Helpers::map_monad<Monad_option, Nat, Nat>(
      [](const Nat &x) { return std::make_optional<Nat>(Nat::s(x)); },
      l);
}
