#pragma once
/// @file
/// A non-tail recursion Loopify makes a frame machine, whose frame keeps a
/// reference `r` that a local loop helper `h11` captures and runs before the
/// recursive call (Ephyra round 40, pre-existing). The ownership plan withheld
/// `r` for the whole body of `h11`'s let, so the frame copied `r` into
/// `_after_h5{r}` while the C++ reading would move it, and CRANE_CHECK_IR
/// failed extraction: "a frame save the plan decides keeps a local the C++
/// reading would move". Fixed: past the bind whose continuation does not name
/// `h11`, `r` is owned again, and the frame moves it. Expected: `t = 4`.

#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <span>
#include <utility>
#include <variant>
#include <vector>

struct FrameSaveClosureCapturedRef {
  static uint64_t
  g(const std::shared_ptr<std::vector<std::pair<uint64_t, uint64_t>>> &q,
    uint64_t i);
  static inline const uint64_t t = []() {
    std::shared_ptr<std::vector<std::pair<uint64_t, uint64_t>>> a =
        std::make_shared<std::vector<std::pair<uint64_t, uint64_t>>>(
            3uz, std::make_pair(UINT64_C(1), UINT64_C(1)));
    return g(a, 4);
  }();
};
