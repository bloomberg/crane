#include "shared_variant_nested.h"

uint64_t SharedVariantNested::ssize(const SharedVariantNested::stmt &s) {
  if (crane::holds_alternative<SharedVariantNested::stmt::Assign>(s.v())) {
    const auto &[_, e] = crane::get<SharedVariantNested::stmt::Assign>(s.v());
    return 1 + esize(*e);
  } else if (crane::holds_alternative<SharedVariantNested::stmt::Seq>(s.v())) {
    const auto &[a, b] = crane::get<SharedVariantNested::stmt::Seq>(s.v());
    return ssize(*a) + ssize(*b);
  } else {
    return 1;
  }
}

uint64_t SharedVariantNested::esize(const SharedVariantNested::expr &e) {
  if (crane::holds_alternative<SharedVariantNested::expr::Num>(e.v())) {
    return 1;
  } else if (crane::holds_alternative<SharedVariantNested::expr::Add>(e.v())) {
    const auto &[a, b] = crane::get<SharedVariantNested::expr::Add>(e.v());
    return esize(*a) + esize(*b);
  } else {
    const auto &[s, e0] = crane::get<SharedVariantNested::expr::Block>(e.v());
    return ssize(*s) + esize(*e0);
  }
}
