#pragma once
/// @file

#define CRANE_NON_ATOMIC_RC 1
#include "crane_variant.h"
#include "rc.h"
#include "shared_block.h"
#include <cstdint>

#include "BinNums.h"

namespace BinPos {
/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Pos {
  static BinNums::Positive succ(const BinNums::Positive &x);
  /// A version preserving positive numbers, and sending 0 to 1.
  static BinNums::Positive of_nat(uint64_t n);
};
} // namespace BinPos
