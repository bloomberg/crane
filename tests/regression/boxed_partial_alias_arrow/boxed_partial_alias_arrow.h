#pragma once
/// @file
/// A partial application of a declaration returning a box behind a type
/// alias for an arrow, `pick true` at `fn_of (idx b)`, eta-expanded into a
/// function of the rest.  The call applying both arguments gets the box
/// back; the declaration's box was found only where its C++ type's own
/// result printed as one, not at the end of an alias's arrow in its result,
/// so the call returned the box as the `uint64_t` it should hold.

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
