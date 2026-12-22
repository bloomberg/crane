#pragma once
/// @file
/// `twice` of `twice` of `twice`, over function transformers. The innermost
/// `twice` is instantiated at `A := G -> G`, `G := F -> F`, written curried at
/// every level, fn\<fn\<F(F)\>(fn\<F(F)\>)\>, F = fn\<uint64_t(uint64_t)\> and
/// the innermost step's parameter `g : A` is declared at that same grouping all
/// the way down, not re-curried at its outer arrow alone (which left each `G`
/// in it flat, fn\<uint64_t(F, uint64_t)\>). Family of
/// `twice_curried_slot_flat_args`. Found by cranefuzz (round 52, FZ_STRS mode,
/// seed 52005). Expected: `t = 8`.

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct TwiceNestedThreeRegroup {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        twice<crane::fn<
            crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>(
            twice<
                crane::fn<crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)>(crane::fn<crane::fn<
                    uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>)>>(
                [](crane::fn<crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)>(crane::fn<crane::fn<
                    uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>)> g) {
                  return g;
                },
                [](crane::fn<crane::fn<uint64_t(uint64_t)>(
                    crane::fn<uint64_t(uint64_t)>)> h) { return h; }),
            [](crane::fn<uint64_t(uint64_t)> f) {
              return [=, f = std::move(f)](uint64_t x) { return f(x) + 1; };
            }),
        [](uint64_t x) { return x * 2; })(UINT64_C(3));
  }();
};
