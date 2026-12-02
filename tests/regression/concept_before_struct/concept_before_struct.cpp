#include "concept_before_struct.h"

Nat PeanoNat::add(const Nat &n, Nat m) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return m;
  } else {
    const auto &[p] = std::get<Nat::S>(n.v());
    return Nat::s(add(*p, std::move(m)));
  }
}
