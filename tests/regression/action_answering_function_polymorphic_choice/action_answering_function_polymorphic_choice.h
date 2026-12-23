#pragma once
/// @file
/// A polymorphic function given actions that answer a function: `pick` at
/// `A := itree ioE (nat -> nat)`. The call writes `A`, and the event type
/// `ioE`, opaque but not written by the mapping, is in no type C++ deduces
/// from, so neither argument is boxed: each thunk reaches `pick` as the
/// `crane::fn` `A` is. `t` prints "a" and answers 4.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct ActionAnsweringFunctionPolymorphicChoice {
  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t();
};
