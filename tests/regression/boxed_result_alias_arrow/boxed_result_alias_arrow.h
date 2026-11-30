#pragma once
/// @file
/// A declaration returning a box behind a type alias for an arrow: its C++
/// type flattens the alias's arrow into its domain, so it looks to take
/// two arguments where its Core type, and its C++ declaration, take one.
/// A call applying both gets the box back; one applying only the first
/// gets the callable.

#include "fn.h"
#include "obj.h"
#include <cstdint>

struct BoxedResultAliasArrow {
  template <typename a> using fn_of = crane::fn<a(uint64_t)>;
  using idx = crane::obj;
  static fn_of<idx> pick(bool b);
  static inline const uint64_t applied_both =
      crane::any_cast<uint64_t>(pick(true)(UINT64_C(4)));
  static inline const bool applied_flag =
      crane::any_cast<bool>(pick(false)(UINT64_C(0)));
};
