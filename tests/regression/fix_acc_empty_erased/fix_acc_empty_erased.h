#pragma once
/// @file
/// Found by Ephyra (round 20). A local fixpoint over a list of primitive
/// strings whose accumulator holds an `option` or a list, called with a literal
/// `(None, 0)` or `(0, [])`, in a position whose result is discarded
/// (<tt>let (p, q) := \.\.\. in nil</tt>).
///
/// Expected: compiles; `t_opt = 0` and `t_deque = 0`.
///
/// Fixed: compile error "no matching function for call to object of type
/// 'crane::fn\<...\>'": the initial accumulator's `None` was printed
/// `std::optional<crane::obj>` (under `Mapping.DequeList` the empty list
/// likewise as `std::deque<crane::obj>{}`): extraction leaves its type argument
/// erased, and an argument of a local function's call was generated with no
/// slot, so nothing refined it. A constructed argument is now generated against
/// the callee's parameter, its Core type read from the binder's recorded type
/// for a local function.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

struct FixAccEmptyErased {
  static inline const uint64_t t_opt =
      static_cast<uint64_t>([]() -> std::deque<bool> {
        auto [_, _] = []() {
          crane::fn<std::pair<std::optional<uint64_t>, uint64_t>(
              std::deque<std::string>,
              std::pair<std::optional<uint64_t>, uint64_t>)> go =
              [](const std::deque<std::string> &l,
                 std::pair<std::optional<uint64_t>,
                           uint64_t> acc)
                  -> std::pair<std::optional<uint64_t>, uint64_t> {
                if (l.empty()) {
                  return acc;
                } else {
                  const std::string &_x = l.front();
                  std::deque<std::string> _x0 =
                      std::deque<std::string>(l.begin() + 1, l.end());
                  return std::make_pair(std::optional<uint64_t>(), UINT64_C(0));
                }
              };
          return go(
              [](auto _a0, auto _a1) {
                _a1.push_front(_a0);
                return _a1;
              }(std::string(""), std::deque<std::string>{}),
              std::make_pair(std::optional<uint64_t>(), UINT64_C(0)));
        }();
        return std::deque<bool>{};
      }().size());
  static inline const uint64_t t_deque =
      static_cast<uint64_t>([]() -> std::deque<bool> {
        auto [_, _] = []() {
          crane::fn<std::pair<uint64_t, std::deque<uint64_t>>(
              std::deque<std::string>,
              std::pair<uint64_t, std::deque<uint64_t>>)> go =
              [](const std::deque<std::string> &l,
                 std::pair<uint64_t,
                           std::deque<uint64_t>> acc)
                  -> std::pair<uint64_t, std::deque<uint64_t>> {
                if (l.empty()) {
                  return acc;
                } else {
                  const std::string &_x = l.front();
                  std::deque<std::string> _x0 =
                      std::deque<std::string>(l.begin() + 1, l.end());
                  return std::make_pair(UINT64_C(0), std::deque<uint64_t>{});
                }
              };
          return go(
              [](auto _a0, auto _a1) {
                _a1.push_front(_a0);
                return _a1;
              }(std::string(""), std::deque<std::string>{}),
              std::make_pair(UINT64_C(0), std::deque<uint64_t>{}));
        }();
        return std::deque<bool>{};
      }().size());
};
