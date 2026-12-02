#include "arena_non_atomic_rc.h"

Nat ArenaNonAtomicRc::size(const ArenaNonAtomicRc::tree &t) {
  if (std::holds_alternative<ArenaNonAtomicRc::tree::Leaf>(t.v())) {
    return Nat::s(Nat::o());
  } else {
    const auto &[l, _, r] = std::get<ArenaNonAtomicRc::tree::Node>(t.v());
    return Nat::s(Nat::o()).add(size(*l)).add(size(*r));
  }
}

ArenaNonAtomicRc::tree
ArenaNonAtomicRc::mirror(const ArenaNonAtomicRc::tree &t) {
  if (std::holds_alternative<ArenaNonAtomicRc::tree::Leaf>(t.v())) {
    return tree::leaf();
  } else {
    const auto &[l, x, r] = std::get<ArenaNonAtomicRc::tree::Node>(t.v());
    return tree::node(mirror(*r), x, mirror(*l));
  }
}
