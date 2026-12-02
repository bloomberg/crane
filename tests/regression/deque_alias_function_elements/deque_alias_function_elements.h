#pragma once
/// @file
/// Crane bug (Ephyra round 40, pre-existing): under `Mapping.DequeList`, a list
/// literal whose elements are functions returning a type alias that hides an
/// arrow (`st A := nat -> A * nat`). The deque is built at the flattened
/// element type, `std::deque<fn<pair(nat, nat)>>`, while `nth_or` is
/// instantiated at the curried one, `fn<st<nat>(nat)>` (clang: no matching
/// function for call to 'nth_or'; no viable conversion from the lambda to
/// 'const st\<uint64_t\>'). The empty literal is written at the right type, but
/// the CRANE_CHECK_IR typed-fit check sees the same flattened type and fails
/// extraction. Without DequeList it works. Expected: `t = 2`.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <utility>

struct ListDef {
  template <typename A>
  static A nth(uint64_t n, const std::deque<A> &l, A default_);
};

struct DequeAliasFunctionElements {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename A>
  static A nth_or(const std::deque<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  static inline const st<uint64_t> h = [](uint64_t eta0_) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto nth_or_1 = crane::immortal(nth_or<
        crane::fn<st<uint64_t>(uint64_t)>>(
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(
            crane::fn<std::pair<uint64_t, uint64_t>(uint64_t, uint64_t)>([](
                uint64_t,
                uint64_t x) { return sret<uint64_t>(UINT64_C(1))(x); }),
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(
                crane::fn<std::pair<uint64_t, uint64_t>(uint64_t, uint64_t)>([](
                    uint64_t,
                    uint64_t x) { return sret<uint64_t>(UINT64_C(2))(x); }),
                std::deque<crane::fn<
                    std::pair<uint64_t, uint64_t>(uint64_t, uint64_t)>>{})),
        1,
        [](uint64_t) { return sret<uint64_t>(UINT64_C(3)); }));
    return crane::apply2(nth_or_1, UINT64_C(0), eta0_);
  };
  static inline const uint64_t t = h(UINT64_C(5)).first;
};

template <typename A>
A ListDef::nth(uint64_t n, const std::deque<A> &l, A default_) {
  if (n == 0) {
    if (l.empty()) {
      return default_;
    } else {
      const A &x = l.front();
      std::deque<A> _x = std::deque<A>(l.begin() + 1, l.end());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (l.empty()) {
      return default_;
    } else {
      const A &_x = l.front();
      std::deque<A> l_ = std::deque<A>(l.begin() + 1, l.end());
      return nth<A>(m, l_, std::move(default_));
    }
  }
}
