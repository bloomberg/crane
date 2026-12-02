#include "reuse_token_in_closure.h"

uint64_t ReuseTokenInClosure::suml(const ReuseTokenInClosure::lst &l) {
  if (std::holds_alternative<ReuseTokenInClosure::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, t] = std::get<ReuseTokenInClosure::lst::Cons>(l.v());
    return x + suml(*t);
  }
}

ReuseTokenInClosure::lst ReuseTokenInClosure::g(ReuseTokenInClosure::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a0);
      ReuseTokenInClosure::lst t =
          std::move(*std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1),
          twice([=](uint64_t y) { return suml(lst::cons(y, t)); }, x),
          g(t));
    }
    if (std::holds_alternative<ReuseTokenInClosure::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, t] = std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut());
      const ReuseTokenInClosure::lst &t_value = *t;
      return lst::cons(
          twice(
              [=, t_value = t_value](uint64_t y) {
                return suml(lst::cons(y, t_value));
              },
              std::move(x)),
          g(t_value));
    }
  } else {
    if (std::holds_alternative<ReuseTokenInClosure::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, t] = std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut());
      const ReuseTokenInClosure::lst &t_value = *t;
      return lst::cons(
          twice(
              [=, t_value = t_value](uint64_t y) {
                return suml(lst::cons(y, t_value));
              },
              std::move(x)),
          g(t_value));
    }
  }
}

ReuseTokenInClosure::lst ReuseTokenInClosure::h(ReuseTokenInClosure::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a0);
      ReuseTokenInClosure::lst t =
          std::move(*std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut()).a1),
          suml(lst::cons(x, lst::cons(x, lst::nil()))), h(std::move(t)));
    }
    if (std::holds_alternative<ReuseTokenInClosure::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, t] = std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut());
      return lst::cons(suml(lst::cons(x, lst::cons(x, lst::nil()))), h(*t));
    }
  } else {
    if (std::holds_alternative<ReuseTokenInClosure::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, t] = std::get<ReuseTokenInClosure::lst::Cons>(l.v_mut());
      return lst::cons(suml(lst::cons(x, lst::cons(x, lst::nil()))), h(*t));
    }
  }
}

ReuseTokenInClosure::lst ReuseTokenInClosure::upto(uint64_t n) {
  if (n == 0) {
    return lst::nil();
  }
  uint64_t k = n - 1;
  return lst::cons(n, upto(k));
}
