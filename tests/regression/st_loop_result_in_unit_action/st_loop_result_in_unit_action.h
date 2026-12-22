#pragma once
/// @file
/// A local loop helper returning a value, defined in an ST action that returns
/// `unit`: the helper's body was lowered against the enclosing action's `void`
/// result, so its exit was `return;` in a lambda declared `-> uint64_t`
/// (non-void block should return a value). The helper's own result type,
/// `itree E nat`, names its events through an erased argument, which made it
/// look erased. Ephyra round 42.
///
/// Fixed: a sequential monad's result is checked for erasure as its C++ is, the
/// result type alone. Expected: `t` is 2, as `vm_compute` gives.

#include <cstdint>
#include <memory>

struct Nat {
  static bool even(uint64_t n);
};

struct STLoopResultInUnitAction {
  static void v(const std::shared_ptr<bool> &p, uint64_t i);
  static inline const uint64_t t = []() {
    std::shared_ptr<bool> r0 = std::make_shared<bool>(true);
    v(r0, 4);
    bool b = *r0;
    return b ? UINT64_C(1) : UINT64_C(2);
  }();
};
