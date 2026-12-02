#include "collision_struct_concept_names_struct.h"

Nat CollisionStructConceptNamesStruct::first(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return x;
  }
}

Nat CollisionStructConceptNamesStruct::head_or_zero(const List<Nat> &l) {
  return first(l);
}
