#pragma once
/// @file
/// Regression harness for the reified ITree runtime invariants
/// (`theories/cpp/crane_itree.h`). The Rocq side only needs to force the
/// generated header to include \<crane_itree.h\>; the actual invariant checks
/// (null continuations rejected, Ret re-runnable, run keeps its node alive)
/// live in `itree_invariants.t.cpp`, which drives the C++ runtime type
/// directly.

#include <crane_itree.h>
#include <cstdint>
#include <memory>

struct ItreeInvariants {
  /// Emitted so the generated header includes \<crane_itree.h\>.
  static uint64_t count_taus(uint64_t fuel,
                             const std::shared_ptr<ITree<uint64_t>> &t);
};
