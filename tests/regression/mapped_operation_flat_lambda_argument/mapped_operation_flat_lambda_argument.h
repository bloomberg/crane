#pragma once
/// @file
/// Crane bug (Ephyra round 40, pre-existing): `twice` at a function type whose
/// argument is a function, `A := (nat -> nat) -> nat -> nat`, applied to a text
/// operation mapping (mb_get) whose two arguments the text takes as `auto`. The
/// `Just` payload is a curried `fn<fn<nat(nat)>(fn<nat(nat)>)>`; the default
/// `d` is lowered as a flat two-argument lambda `fn<nat(fn<nat(nat)>, nat)>`,
/// so the mapping's <tt>_m\.has_value() \? *_m : _d</tt> has incompatible
/// operand types. Without `twice` it works. Expected: `t = 10`.

#include "fn.h"
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

struct MappedOperationFlatLambdaArgument {
  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  static inline const uint64_t t = []() {
    return twice<crane::fn<uint64_t(uint64_t)>>(
        []() {
          auto _pa0 = std::optional<crane::fn<
              crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>{
              crane::fn<
                  crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>(
                  [](crane::fn<uint64_t(uint64_t)> k) {
                    return [=, k = std::move(k)](uint64_t n) {
                      return k(n + 1);
                    };
                  })};
          return [=](crane::fn<uint64_t(uint64_t)> _x0) {
            return [=](uint64_t _x1) -> uint64_t {
              return [](const auto &_m, auto _d) {
                return _m.has_value() ? *_m : _d;
              }(_pa0,
                crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>([](
                    const crane::fn<uint64_t(uint64_t)> &k,
                    uint64_t x) { return k(x); }))(_x0, _x1);
            };
          };
        }(),
        [](uint64_t n) { return n * 2; })(UINT64_C(3));
  }();
};
