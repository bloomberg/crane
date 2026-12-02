#include "collision_child_function_before_constant.h"

Nat CollisionChildFunctionBeforeConstant::first(const List<Nat> &l) {
  if (std::holds_alternative<List<Nat>::Nil>(l.v())) {
    return Nat::o();
  } else {
    const auto &[x, _] = std::get<List<Nat>::Cons>(l.v());
    return x;
  }
}
