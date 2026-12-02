#include "moved_struct_method_after_collision.h"

Nat MovedStructMethodAfterCollision::Helpers::inc(const Nat &n) {
  return Nat::s(n);
}

Nat MovedStructMethodAfterCollision::first(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return x;
  }
}

Nat MovedStructMethodAfterCollision::head_or_zero(const List<Nat> &l) {
  return first(l);
}
