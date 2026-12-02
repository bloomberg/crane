#include "collision_struct_concept_names_template.h"

Nat CollisionStructConceptNamesTemplate::helper(const Nat &n) {
  return n.add(Nat::s(Nat::o()));
}

Nat CollisionStructConceptNamesTemplate::size(const Shape &x) {
  if (std::holds_alternative<Shape::Circle>(x.v())) {
    const auto &[r, _] = std::get<Shape::Circle>(x.v());
    return helper(r);
  } else {
    const auto &[s, t] = std::get<Shape::Square>(x.v());
    return s.add(size(*t));
  }
}

Nat CollisionStructConceptNamesTemplate::first(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return x;
  }
}

Nat CollisionStructConceptNamesTemplate::head_or_zero(const List<Nat> &l) {
  return first(l);
}
