#pragma once
/// @file
/// The <tt>Nat\.iter</tt> mapping in `Mapping/NatInt` expands to an inline loop
/// whose accumulator is a local named `_acc`.  A user binder of the same name
/// is captured by the expansion, so the iterated function reads the loop
/// accumulator instead of the user's value and the result is wrong.

#include <cstdint>
#include <type_traits>
#include <utility>

struct IterCapture {
  static inline const uint64_t run = []() {
    return []() {
      uint64_t acc_ = 100;
      return [](uint64_t _crane_n, auto _crane_f, auto _crane_seed) {
        uint64_t _crane_acc = std::move(_crane_seed);
        for (uint64_t _crane_i = 0; _crane_i < _crane_n; _crane_i++) {
          _crane_acc = _crane_f(std::move(_crane_acc));
        }
        return _crane_acc;
      }(UINT64_C(3), [=](uint64_t x) { return x + acc_; }, UINT64_C(0));
    }();
  }();
};
