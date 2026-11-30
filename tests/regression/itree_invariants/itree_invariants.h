#pragma once
/// @file
/// Regression harness for the reified ITree runtime invariants
/// (<tt>theories/cpp/crane_itree\.h</tt>). The Rocq side only needs to force
/// the
/// generated header to include \<crane_itree.h\>; the actual invariant checks
/// (null continuations rejected, Ret re-runnable, run keeps its node alive)
/// live in <tt>itree_invariants\.t\.cpp</tt>, which drives the C++ runtime type
/// directly.

#include "obj.h"
#include <crane_itree.h>
#include <cstdint>
#include <utility>

struct ItreeInvariants {
  /// Emitted so the generated header includes \<crane_itree.h\>.
  static uint64_t count_taus(uint64_t fuel,
                             const std::shared_ptr<ITree<uint64_t>> &t);
};
