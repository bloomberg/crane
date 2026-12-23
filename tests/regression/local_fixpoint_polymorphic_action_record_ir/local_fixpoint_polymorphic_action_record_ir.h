#pragma once
/// @file
/// Regression: a local fixpoint takes a record `job A` whose field answers an
/// action of `A`, is entered at a `job string` built from a string literal, and
/// calls itself from a local function `f` called twice, at a `job string` built
/// from `f`'s `string` binder. A literal's type and the `string` an annotation
/// names are one type: unification used to fail between them, so `f`'s result
/// was left open, generalised into a type variable of its own, and the helper
/// `f` lifted to returned a `T1` that its `bool` destination rejected under
/// `CRANE_CHECK_IR=1`. Expected: extracts; `t` prints nothing and answers 1.

#include "fn.h"
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

struct LocalFixpointPolymorphicActionRecordIr {
  template <typename A> struct job {
    std::string label;
    crane::fn<A(uint64_t)> next;
  };

  static bool p();
  static uint64_t t();
};
