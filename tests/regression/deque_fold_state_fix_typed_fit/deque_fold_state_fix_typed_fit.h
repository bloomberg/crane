#pragma once
/// @file
/// A `fold_right` whose accumulator is a state computation, `st nat` with
/// `st A := nat -> A * nat`, is applied to a state where it is written; the
/// step calls a local fixpoint over a list of strings, under
/// `Mapping.DequeList`, returning `nat -> st nat` and given that `nat` too, so
/// its body, eta-expanded, applies a match to it. The match, in callee
/// position, is written under the type of the function it yields,
/// `nat -> st nat`, not under the return type in force: a branch's lambda
/// `fun _ => a` returns `a`, an `st nat`, not a `nat * nat`. Extracts under
/// `CRANE_CHECK_IR`; `t = 3`. Found by cranefuzz (round 52, FZ_DEQUE mode, seed
/// 52101).

#include "fn.h"
#include <cstdint>
#include <deque>
#include <string>
#include <string_view>
#include <utility>

struct DequeFoldStateFixTypedFit {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  static inline const uint64_t t = []() {
    st<uint64_t> w = [](auto _f, auto _a, const auto &_l) {
      for (auto _it = _l.rbegin(); _it != _l.rend(); ++_it) _a = _f(*_it, _a);
      return _a;
    }(
        [](uint64_t, st<uint64_t> a) {
          crane::fn<st<uint64_t>(std::deque<std::string>,
                                 crane::fn<st<uint64_t>(uint64_t)>,
                                 uint64_t)> go =
              [=](const std::deque<std::string> &l,
                  const crane::fn<st<uint64_t>(uint64_t)> &acc, uint64_t x) {
                return [&]() -> crane::fn<st<uint64_t>(uint64_t)> {
                  if (l.empty()) {
                    return [=, a = a](uint64_t) { return a; };
                  } else {
                    const std::string &_x0 = l.front();
                    std::deque<std::string> _x1 =
                        std::deque<std::string>(l.begin() + 1, l.end());
                    return acc;
                  }
                }()(x);
              };
          return go(
              [](auto _a0, auto _a1) {
                _a1.push_front(_a0);
                return _a1;
              }(std::string("x"), std::deque<std::string>{}),
              [=, a = std::move(a)](uint64_t) { return a; },
              UINT64_C(0));
        },
        sret<uint64_t>(2),
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(UINT64_C(1), std::deque<uint64_t>{}));
    return w(UINT64_C(3)).second;
  }();
};
