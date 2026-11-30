#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"

enum class Bool0;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct PolymorphicFunctionFieldProbe {
  struct poly {
    crane::fn<crane::obj(crane::obj)> apply;
  };

  template <typename T1> static T1 apply(const poly &p0, const T1 &x) {
    return crane_any_cast<T1>(p0.apply(x));
  }

  static inline const poly p =
      poly{crane_erase_fn<crane::obj>([](const auto &x) { return x; })};
  static inline const Bool0 sample_bool = apply<Bool0>(p, Bool0::TRUE_);
};
