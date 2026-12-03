#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <type_traits>
#include <utility>

struct FixComposeEscape {
  /// A local fixpoint is composed with another function.
  ///
  /// The composition `fun x => g (add x)` creates a lambda with `=` capture,
  /// but the captured `add` is a `std::function` whose internal lambda uses `&`
  /// capture — it holds a reference to @p base, a stack variable that is
  /// destroyed when `FixComposeEscape::compose_add` returns. The `=` capture
  /// copies the `std::function` VALUE, including its dangling `&` references.
  ///
  /// @tparam F callable for parameter @p g
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t>
  static uint64_t compose_add(uint64_t base, F &&g, uint64_t x) {
    auto add_impl = [&](auto &_self_add, uint64_t x0) -> uint64_t {
      if (x0 == 0) {
        return base;
      }
      uint64_t x_ = x0 - 1;
      return _self_add(_self_add, x_) + 1;
    };
    auto add = [&]() -> uint64_t { return add_impl(add_impl, x); };
    return g(add());
  }

  /// test1: compose_add 42 id 3 = id (42 + 3) = 45.
  static inline const uint64_t test1 =
      compose_add(42, [](uint64_t x) { return x; }, 3);
  /// test2: compose_add 10 double 5 = 2 * (10 + 5) = 30.
  static inline const uint64_t test2 =
      compose_add(10, [](uint64_t x) { return x * 2; }, 5);
  /// test3: Compose two different compositions. compose_add 100 (compose_add 50
  /// id) = fun x =\> (compose_add 50 id) (100 + x) = fun x =\> id (50 + (100 +
  /// x)) = fun x =\> 150 + x test3 = 150 + 7 = 157.
  static inline const uint64_t test3 = []() {
    crane::fn<uint64_t(uint64_t)> inner = [](uint64_t _x0) -> uint64_t {
      return compose_add(50, [](uint64_t x) { return x; }, _x0);
    };
    return compose_add(100, std::move(inner), 7);
  }();
};
