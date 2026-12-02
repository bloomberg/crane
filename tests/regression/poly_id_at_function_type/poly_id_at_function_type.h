#pragma once
/// @file

#include "fn.h"
#include <cstdint>

struct PolyIdAtFunctionType {
  /// A polymorphic identity instantiated at a function type collapses the two
  /// levels of application into a single call on a one-argument
  /// `std::function`.
  template <typename A> static A id2(A x) { return x; }

  static uint64_t apply_id(uint64_t n);
  static uint64_t apply_id2(uint64_t n);
  static inline const uint64_t total = apply_id(4) + apply_id2(2);
};
