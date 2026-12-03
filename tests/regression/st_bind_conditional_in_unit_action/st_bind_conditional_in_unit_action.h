#pragma once
/// @file
/// A bind in an ST action returning `unit` whose action is a conditional of two
/// effectful branches each ending in `Ret` of a `nat`: the branches are a
/// lambda declared `-> uint64_t` invoked in place, but its `Ret`s were lowered
/// against the enclosing action's `void` result, `return;` (non-void block
/// should return a value). Pre-existing on main. Ephyra round 43.
///
/// Fixed: a bind's action is lowered against its own result type. Expected: `t`
/// is 1 (`z` is 4, even).

#include <cstdint>
#include <memory>

struct Nat {
  static bool even(uint64_t n);
};

struct STBindConditionalInUnitAction {
  static void v(bool *p, uint64_t i);
  static inline const uint64_t t = []() {
    std::shared_ptr<bool> r0 = std::make_shared<bool>(true);
    v(&*r0, 4);
    bool b = *r0;
    return b ? UINT64_C(1) : UINT64_C(2);
  }();
};
