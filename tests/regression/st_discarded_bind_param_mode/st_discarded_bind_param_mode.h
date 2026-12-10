#pragma once
/// @file
/// Regression: an ST action whose result is discarded (`_ <- (...) ;;`) and
/// which runs two local loops in turn, the first effect-free with an
/// accumulator it never reads, the second allocating an array, failed the IR
/// check: "in act, a lambda, a mode is recorded of _x0, which is no parameter".
/// The finishing pass that runs a lambda in place (Local_closures) gives the
/// locals it opens fresh names, renaming an inner lambda's parameters (`_x0` to
/// `_x2`) but not the modes the lambda records of them. The renaming now
/// carries the modes along. The C++ was right before too (`t = 1`). Found by
/// cranefuzz (round 44, FZ_ST + FZ_GLOBAL, seed 44006). Expected: extraction
/// passes `CRANE_CHECK_IR` and `t = 1`.

#include <cstdint>

struct StDiscardedBindParamMode {
  static uint64_t act();
  static inline const uint64_t t = act();
};
