#pragma once

#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include <cstdint>

struct BoxedPartialAliasArrow {
  template <typename a> using fn_of = crane::fn<a(uint64_t)>;
  using idx = crane::obj;
  static fn_of<idx> pick(bool b);
  static uint64_t partial(uint64_t x0_);
  static bool partial_flag(uint64_t x0_);
  static inline const uint64_t r = partial(UINT64_C(4));
  static inline const bool f = partial_flag(UINT64_C(0));
};
