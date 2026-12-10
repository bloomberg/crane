#pragma once
/// @file
/// One Rocq process running every kind of Crane command that reconstructs
/// types, one after another: a single declaration looked up, an extraction that
/// fails part way, the extraction of a proof in progress, a successful
/// extraction, a separate extraction of the same library, and a lookup again
/// after them. Each starts a reconstruction supply of its own, and freezing
/// hands the one it ends with to the passes after it; a command must neither
/// see what an earlier one left behind -- a failed one included -- nor disturb
/// the supply of the program it is lowering. The commands run while this file
/// is compiled, so an anomaly fails the test; the test executable checks what
/// the successful extraction computes.

#include "fn.h"
#include <cstdint>
#include <type_traits>

namespace RepeatExtractionSupply {
struct RepeatExtractionSupply {
  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static const uint64_t &five() {
    static const uint64_t v =
        twice<uint64_t>([](uint64_t x) { return x + 1; }, 3);
    return v;
  }

  static const uint64_t &chosen() {
    static const uint64_t v =
        pick<uint64_t>(false, five(), twice<uint64_t>(
                                          pick<crane::fn<uint64_t(uint64_t)>>(
                                              true,
                                              [](uint64_t x) { return x + 1; },
                                              [](uint64_t x) { return x + 1; }),
                                          0));
    return v;
  }
};
} // namespace RepeatExtractionSupply
