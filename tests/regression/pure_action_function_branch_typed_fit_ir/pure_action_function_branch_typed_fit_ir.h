#pragma once
/// @file
/// `Ret` answers a function answering an action, from an `if` of a lambda and a
/// polymorphic call: the `if` answers a function, not the `unit` of the action
/// that function answers. Under `CRANE_CHECK_IR` this failed, a closure put in
/// a slot of `unit`. Found by cranefuzz (FZ_EFFX). `t true` answers 4.

#include <cstdint>

struct PureActionFunctionBranchTypedFitIr {
  template <typename A> static A pick(bool c, A x, A y) {
    if (c) {
      return x;
    }
    return y;
  }

  static uint64_t t(bool b);
};
