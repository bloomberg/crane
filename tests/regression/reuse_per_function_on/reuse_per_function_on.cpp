#include "reuse_per_function_on.h"

ReusePerFunctionOn::lst
ReusePerFunctionOn::incr_reused(ReusePerFunctionOn::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut()).a0);
      ReusePerFunctionOn::lst xs =
          std::move(*std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut()).a1),
          x + 1, incr_reused(std::move(xs)));
    }
    if (std::holds_alternative<ReusePerFunctionOn::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut());
      return lst::cons(std::move(x) + 1, incr_reused(*xs));
    }
  } else {
    if (std::holds_alternative<ReusePerFunctionOn::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReusePerFunctionOn::lst::Cons>(l.v_mut());
      return lst::cons(std::move(x) + 1, incr_reused(*xs));
    }
  }
}

ReusePerFunctionOn::lst
ReusePerFunctionOn::incr_fresh(const ReusePerFunctionOn::lst &l) {
  if (std::holds_alternative<ReusePerFunctionOn::lst::Nil>(l.v())) {
    return lst::nil();
  } else {
    const auto &[x, xs] = std::get<ReusePerFunctionOn::lst::Cons>(l.v());
    return lst::cons(x + 1 + 1, incr_fresh(*xs));
  }
}

ReusePerFunctionOn::lst ReusePerFunctionOn::upto(uint64_t n) {
  if (n == 0) {
    return lst::nil();
  }
  uint64_t m = n - 1;
  return lst::cons(n, upto(m));
}

uint64_t ReusePerFunctionOn::sum(const ReusePerFunctionOn::lst &l) {
  if (std::holds_alternative<ReusePerFunctionOn::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, xs] = std::get<ReusePerFunctionOn::lst::Cons>(l.v());
    return x + sum(*xs);
  }
}
