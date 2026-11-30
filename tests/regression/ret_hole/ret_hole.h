#pragma once
/// @file
/// `%ret` in an inline mapping spells the type the call yields, as
/// translation recorded it.  Only a template applied as a call yields one:
/// a block template (`%result`) naming `%ret` is refused before anything is
/// printed, where it used to leave the placeholder in the C++ text.

#include <cstdint>

struct RetHole {
  static uint64_t quadruple(uint64_t n);
};
