#pragma once
/// @file
/// Found by Ephyra round 40: under `Mapping.DequeList`, a list literal whose
/// elements are functions returning a type alias that hides an arrow
/// (`st A := nat -> A * nat`) was built at the flattened element type,
/// `std::deque<fn<pair(nat, nat)(nat, nat)>>`, while `nth_or` is instantiated
/// at the curried one, `fn<st<nat>(nat)>` (no matching function for call to
/// 'nth_or'). The same for any typed mapping's constructor: a test-local maybe
/// mapped to `std::optional` built `std::optional<...>{f}` from a flat lambda,
/// and `Nothing` at that type failed the typed-fit check.
///
/// Fixed: a custom constructor compared the slot's instantiation with its own
/// annotation's by grouping alone, and the annotation has the alias unfolded,
/// so the two never matched; they are now compared once every alias in either
/// is unfolded (`Types.same_through_aliases`), as a generated inductive's
/// constructor already was. Expected: `t = 4`.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <optional>
#include <utility>

struct ListDef {
  template <typename A>
  static A nth(uint64_t n0, const std::deque<A> &l, A default_);
};

struct DequeAliasFunctionElements {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename A>
  static A nth_or(const std::deque<A> &l, uint64_t n0, A d) {
    return ListDef::nth<A>(n0, l, std::move(d));
  }

  static inline const st<uint64_t> h = [](uint64_t eta0_) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto nth_or_1 =
        crane::immortal(nth_or<crane::fn<st<uint64_t>(uint64_t)>>(
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(
                crane::fn<st<uint64_t>(uint64_t)>(
                    [](uint64_t) { return sret<uint64_t>(UINT64_C(1)); }),
                [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(
                    crane::fn<st<uint64_t>(uint64_t)>(
                        [](uint64_t) { return sret<uint64_t>(UINT64_C(2)); }),
                    std::deque<crane::fn<st<uint64_t>(uint64_t)>>{})),
            1,
            [](uint64_t) { return sret<uint64_t>(UINT64_C(3)); }));
    return crane::apply2(nth_or_1, UINT64_C(0), eta0_);
  };

  template <typename A> static A maybe_or(const std::optional<A> &m, A d) {
    if (!m.has_value()) {
      return d;
    }
    const A &x = *m;
    return x;
  }

  static inline const st<uint64_t> j = [](uint64_t eta0_) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto maybe_or_1 =
        crane::immortal(maybe_or<crane::fn<st<uint64_t>(uint64_t)>>(
            std::optional<crane::fn<st<uint64_t>(uint64_t)>>{
                crane::fn<st<uint64_t>(uint64_t)>(
                    [](uint64_t) { return sret<uint64_t>(UINT64_C(1)); })},
            [](uint64_t) { return sret<uint64_t>(UINT64_C(3)); }));
    return crane::apply2(maybe_or_1, UINT64_C(0), eta0_);
  };
  static inline const st<uint64_t> n = [](uint64_t eta0_) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto maybe_or_1 =
        crane::immortal(maybe_or<crane::fn<st<uint64_t>(uint64_t)>>(
            std::optional<crane::fn<st<uint64_t>(uint64_t)>>{},
            [](uint64_t) { return sret<uint64_t>(UINT64_C(1)); }));
    return crane::apply2(maybe_or_1, UINT64_C(0), eta0_);
  };
  static inline const uint64_t t =
      h(UINT64_C(5)).first + j(UINT64_C(5)).first + n(UINT64_C(5)).first;
};

template <typename A>
A ListDef::nth(uint64_t n0, const std::deque<A> &l, A default_) {
  if (n0 == 0) {
    if (l.empty()) {
      return default_;
    } else {
      const A &x = l.front();
      std::deque<A> _x = std::deque<A>(l.begin() + 1, l.end());
      return x;
    }
  } else {
    uint64_t m = n0 - 1;
    if (l.empty()) {
      return default_;
    } else {
      const A &_x = l.front();
      std::deque<A> l_ = std::deque<A>(l.begin() + 1, l.end());
      return nth<A>(m, l_, std::move(default_));
    }
  }
}
