#include "ctor_case_collision.h"

Nat CtorCaseCollision::get(const CtorCaseCollision::c &x) {
  if (std::holds_alternative<CtorCaseCollision::c::Foo>(x.v())) {
    const auto &[n] = std::get<CtorCaseCollision::c::Foo>(x.v());
    return n;
  } else {
    return Nat::o();
  }
}
