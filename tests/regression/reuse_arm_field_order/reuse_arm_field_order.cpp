#include "reuse_arm_field_order.h"

ReuseArmFieldOrder::lst
ReuseArmFieldOrder::zero_heads(ReuseArmFieldOrder::lst l) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut()).a1.use_count() ==
        1) {
      ReuseArmFieldOrder::lst xs =
          std::move(*std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut()).a1);
      return lst::cons_crane_reuse(
          std::move(std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut()).a1),
          UINT64_C(0), zero_heads(std::move(xs)));
    }
    if (std::holds_alternative<ReuseArmFieldOrder::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[_, xs] = std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut());
      return lst::cons(UINT64_C(0), zero_heads(*xs));
    }
  } else {
    if (std::holds_alternative<ReuseArmFieldOrder::lst::Nil>(l.v_mut())) {
      return lst::nil();
    } else {
      auto &[_, xs] = std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut());
      return lst::cons(UINT64_C(0), zero_heads(*xs));
    }
  }
}

ReuseArmFieldOrder::lst
ReuseArmFieldOrder::keep_head(ReuseArmFieldOrder::lst l) {
  if (std::holds_alternative<ReuseArmFieldOrder::lst::Nil>(l.v_mut())) {
    return lst::nil();
  } else {
    auto &[x, _] = std::get<ReuseArmFieldOrder::lst::Cons>(l.v_mut());
    return lst::cons(std::move(x), lst::nil());
  }
}

uint64_t ReuseArmFieldOrder::sum(const ReuseArmFieldOrder::lst &l) {
  if (std::holds_alternative<ReuseArmFieldOrder::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[x, xs] = std::get<ReuseArmFieldOrder::lst::Cons>(l.v());
    return x + sum(*xs);
  }
}

uint64_t ReuseArmFieldOrder::len(const ReuseArmFieldOrder::lst &l) {
  if (std::holds_alternative<ReuseArmFieldOrder::lst::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[_, xs] = std::get<ReuseArmFieldOrder::lst::Cons>(l.v());
    return len(*xs) + 1;
  }
}
