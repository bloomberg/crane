#pragma once
/// @file
/// Inlining a definition generic in its event family, at a family whose
/// `E -< F` instance is a constant applied to type arguments (not an
/// atom), and whose instance parameter it reads twice: the instance is
/// bound by a `let` at a type with no spelling, which was printed
/// `auto h = ;`.  Such a let declares nothing now: `bump` is inlined into
/// `increment`, the instance erased; 5.

#include "shared_block.h"
#include <cstdint>
#include <stm_adapter.h>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct InlineSkippedInstanceLet {
  /// Read @p x and write back its successor: two uses of the instance.
  static void bump(const stm::TVar<uint64_t> &x);
  /// `x + 1`, through a TVar.
  static uint64_t increment(uint64_t x);
};
