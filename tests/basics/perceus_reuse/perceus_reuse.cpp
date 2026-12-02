#include "perceus_reuse.h"

R::lst R::rev_append1(const R::lst &l, R::lst acc) {
  if (std::holds_alternative<R::lst::Nil>(l.v())) {
    return acc;
  } else {
    const auto &[x, xs] = std::get<R::lst::Cons>(l.v());
    return rev_append1(*xs, lst::cons(x, std::move(acc)));
  }
}

R::lst R::rev1(const R::lst &l) { return rev_append1(l, lst::nil()); }

uint64_t R::sum1(const R::lst &l) {
  if (std::holds_alternative<R::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, xs] = std::get<R::lst::Cons>(l.v());
    return x + sum1(*xs);
  }
}
