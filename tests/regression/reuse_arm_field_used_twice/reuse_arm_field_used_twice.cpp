#include "reuse_arm_field_used_twice.h"

uint64_t ReuseArmFieldUsedTwice::len(const ReuseArmFieldUsedTwice::lst &l) {
  if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v());
    return len(*xs) + 1;
  }
}

ReuseArmFieldUsedTwice::lst
ReuseArmFieldUsedTwice::app2(ReuseArmFieldUsedTwice::lst a,
                             ReuseArmFieldUsedTwice::lst b) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (a.v().index() == 1) {
    if (std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut()).a0);
      ReuseArmFieldUsedTwice::lst xs =
          std::move(*std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut()).a1),
          x, app2(std::move(xs), std::move(b)));
    }
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(a.v_mut())) {
      return b;
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut());
      return lst::cons(std::move(x), app2(*xs, std::move(b)));
    }
  } else {
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(a.v_mut())) {
      return b;
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(a.v_mut());
      return lst::cons(std::move(x), app2(*xs, std::move(b)));
    }
  }
}

ReuseArmFieldUsedTwice::lst
ReuseArmFieldUsedTwice::dbl(ReuseArmFieldUsedTwice::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a0);
      ReuseArmFieldUsedTwice::lst xs =
          std::move(*std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1),
          x, app2(xs, xs));
    }
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut());
      return lst::cons(std::move(x), app2(*xs, *xs));
    }
  } else {
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut());
      return lst::cons(std::move(x), app2(*xs, *xs));
    }
  }
}

ReuseArmFieldUsedTwice::lst
ReuseArmFieldUsedTwice::pairs(ReuseArmFieldUsedTwice::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      uint64_t x =
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a0);
      ReuseArmFieldUsedTwice::lst xs =
          std::move(*std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut()).a1),
          x + len(xs), pairs(xs));
    }
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut());
      return lst::cons(x + len(*xs), pairs(*xs));
    }
  } else {
    if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v_mut());
      return lst::cons(x + len(*xs), pairs(*xs));
    }
  }
}

uint64_t ReuseArmFieldUsedTwice::sum(const ReuseArmFieldUsedTwice::lst &l) {
  if (std::holds_alternative<ReuseArmFieldUsedTwice::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, xs] = std::get<ReuseArmFieldUsedTwice::lst::Cons>(l.v());
    return x + sum(*xs);
  }
}
