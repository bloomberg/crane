#pragma once
/// @file

#include <cstdint>

struct AllArgsErasedCall {
  /// A definition whose only argument is a proof takes no C++ parameters, so it
  /// is emitted as a data member rather than a nullary function. Its use sites
  /// must spell it `AllArgsErasedCall::p`, not `p()`.
  [[gnu::used]] static inline const uint64_t p = []() { return UINT64_C(7); }();
  static uint64_t run(uint64_t k);
};
