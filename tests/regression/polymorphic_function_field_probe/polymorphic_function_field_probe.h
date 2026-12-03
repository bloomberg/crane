#pragma once
/// @file

#include "crane_fn.h"

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

struct PolymorphicFunctionFieldProbe {
  struct poly {
    crane::fn<crane::obj(crane::obj)> apply;
  };

  template <typename A> static A apply(const poly &p0, const A &x) {
    return crane_any_cast<A>(p0.apply(x));
  }

  static inline const poly p =
      poly{crane_erase_fn<crane::obj>([](const auto &x) { return x; })};
  static inline const Bool_ sample_bool = apply<Bool_>(p, Bool_::TRUE_);
};
