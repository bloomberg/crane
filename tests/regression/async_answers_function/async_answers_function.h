#pragma once
/// @file
/// The function given to `async` answers a function. The future is one of a
/// `crane::fn`, and the lambda says it answers that, so `std::async` makes the
/// future declared. Found by cranefuzz round 59 (hand probe). Expected:
/// `t = 7`.

#include "fn.h"
#include "shared_block.h"
#include <cstdint>
#include <future>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct AsyncAnswersFunction {
  static inline const uint64_t t = []() {
    std::shared_future<crane::fn<uint64_t(uint64_t)>> f =
        std::async(
            std::launch::async,
            [](uint64_t _x0) -> crane::fn<uint64_t(uint64_t)> {
              return [=](uint64_t _x1) -> uint64_t { return _x0 + _x1; };
            },
            UINT64_C(3))
            .share();
    crane::fn<uint64_t(uint64_t)> g = f.get();
    return g(UINT64_C(4));
  }();
};
