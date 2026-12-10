#pragma once
/// @file
/// Under Crane Separate Extraction, a program that uses `STM.check` gets the
/// library's own unit `STM.cpp`, whose `check` is void check(bool b) { if (b) {
/// return; } stm::retry\<std::monostate\>(); } `STM.h`/`STM.cpp` did not
/// include the STM runtime (`stm_adapter.h`): only the TVar type mapping listed
/// it, and `check` names no TVar. Every STM operation mapping now lists
/// `stm_adapter.h` among its headers. Found by cranefuzz (round 47, FZ_SEP
/// FZ_STM mode, seed 47010). Expected: compiles; `t = 15`.

#include "shared_block.h"
#include <cstdint>
#include <stm_adapter.h>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

#include "STM.h"

namespace SepExtStmCheckRuntimeHeader {
struct SepExtStmCheckRuntimeHeader {
  static uint64_t prog(uint64_t n);

  static const uint64_t &t() {
    static const uint64_t v = []() { return prog(5); }();
    return v;
  }
};
} // namespace SepExtStmCheckRuntimeHeader
