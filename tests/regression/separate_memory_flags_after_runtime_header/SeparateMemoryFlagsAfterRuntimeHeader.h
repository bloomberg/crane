#pragma once
/// @file
/// Separate extraction with `Set Crane SharedVariant` and `NonAtomicRc`: the
/// header of a file that uses `rec` includes a runtime header, and defines the
/// flag's macro before it, as the headers of the other files do, so every unit
/// agrees on the layout of `positive`. Next to
/// `memory_flags_after_runtime_header`. Expected: `t = 2`.

#define CRANE_NON_ATOMIC_RC 1
#include "crane_variant.h"
#include "rc.h"
#include <crane_fn.h>
#include <cstdint>

#include "BinNums.h"
#include "BinPos.h"

namespace SeparateMemoryFlagsAfterRuntimeHeader {
struct SeparateMemoryFlagsAfterRuntimeHeader {
  static uint64_t t();
};
} // namespace SeparateMemoryFlagsAfterRuntimeHeader
