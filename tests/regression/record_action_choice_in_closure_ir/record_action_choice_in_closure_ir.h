#pragma once
/// @file
/// Regression: a local function called twice runs an action chosen by a
/// polymorphic `pick`, stored in a record and projected out again. The action,
/// held suspended, is called past `pick`'s own arguments; that call runs an
/// action answering `unit`, so it yields `void`, as the function type it is
/// returned from spells it. It used to be recorded as yielding `unit`, and the
/// closure, typed `(nat)->unit`, was rejected by its
/// `crane::fn<void(uint64_t)>` destination under `CRANE_CHECK_IR=1`. Expected:
/// extracts; `t` prints "aa" and answers 1.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <variant>

struct RecordActionChoiceInClosureIr {
  struct job {
    crane::fn<void(std::monostate)> act;
    uint64_t other;
  };

  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t();
};
