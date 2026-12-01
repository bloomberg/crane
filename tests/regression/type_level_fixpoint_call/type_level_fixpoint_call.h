#pragma once
/// @file

#include "obj.h"
#include <cstdint>

/// A `Fixpoint` returning `Type` erases to `std::any`: a value of type `ty 1`
/// is stored as an erased callable and applied through the canonical
/// adapter.
struct TypeLevelFixpointCall {
  using ty = crane::obj;
  static uint64_t v1(uint64_t n);
  static inline const uint64_t go = v1(UINT64_C(4));
};
