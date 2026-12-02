#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <functional>
#include <utility>

struct TypeLevelFixpointArity {
  /// A type computed by a fixpoint over a `nat` loses its arity, so values
  /// built at one arity are read back at another.
  using nfun = crane::obj;
  static nfun constN(uint64_t n, uint64_t v);
  static uint64_t apply1(nfun f, uint64_t x);
  static uint64_t apply2(nfun f, uint64_t x, uint64_t y);
  static inline const uint64_t total =
      crane::any_cast<uint64_t>(constN(0, 7)) + apply1(constN(1, 8), 0) +
      apply2(constN(2, 9), 0, 0);
};
