#include "let_polymorphic_lift_rename.h"

Nat LetPolymorphicLiftRename::body(const Nat &n) {
  return body_crane_id2(n).add([]() {
    switch (body_crane_id2(Bool0::TRUE_)) {
    case Bool0::TRUE_: {
      return Nat::s(Nat::o());
    }
    case Bool0::FALSE_: {
      return Nat::o();
    }
    default:
      std::unreachable();
    }
  }());
}
