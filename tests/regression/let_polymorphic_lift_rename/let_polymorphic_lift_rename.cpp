#include "let_polymorphic_lift_rename.h"

Nat LetPolymorphicLiftRename::body(const Nat &n) {
  return body_crane_id2(n).add([]() {
    switch (body_crane_id2(Bool_::TRUE_)) {
    case Bool_::TRUE_: {
      return Nat::s(Nat::o());
    }
    case Bool_::FALSE_: {
      return Nat::o();
    }
    default:
      std::unreachable();
    }
  }());
}
