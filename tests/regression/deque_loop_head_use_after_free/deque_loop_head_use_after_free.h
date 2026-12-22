#pragma once
/// @file
/// Under `Set Crane Loopify` and `Mapping.DequeList`, a tail-recursive function
/// whose accumulator comes before its list becomes a loop that binds the head
/// by reference into the list (`const uint64_t &t = cur_l.front();`). The loop
/// updates its parameters last first, so the list's next value is staged in a
/// temporary and the accumulator, which reads the head, is updated before the
/// list is overwritten. `Str.join` (`Utils.Strings`) is such a function. Found
/// by cranefuzz (round 50, seed 50004). Expected: `t_digits = 1234`,
/// `t_pairs = 123456`, `t_join = 1`.

#include <cstdint>
#include <deque>
#include <string>
#include <string_view>
#include <utility>

struct Str {
  /// @p s, and @p sep and then the string for each of @p l.
  static std::string join_onto(std::string s, const std::string &sep,
                               const std::deque<std::string> &l);
  /// The strings @p l one after another, with @p sep between them.
  static std::string join(const std::string &sep,
                          const std::deque<std::string> &l);
};

struct DequeLoopHeadUseAfterFree {
  static uint64_t digits(uint64_t s, const std::deque<uint64_t> &l);
  static uint64_t pairs(uint64_t s,
                        const std::deque<std::pair<uint64_t, uint64_t>> &l);
  static inline const uint64_t t_digits = digits(0, [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(1), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(2), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(3), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(4), std::deque<uint64_t>{})))));
  static inline const uint64_t t_pairs = pairs(
      0, [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::make_pair(UINT64_C(1), UINT64_C(2)), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::make_pair(UINT64_C(3), UINT64_C(4)), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::make_pair(UINT64_C(5), UINT64_C(6)),
        std::deque<std::pair<uint64_t, uint64_t>>{}))));
  static inline const uint64_t t_join =
      (std::string_view{Str::join("-", [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::string("ab"), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::string("cd"), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::string("ef"), std::deque<std::string>{}))))} ==
       std::string_view{std::string_view("ab-cd-ef")} ? UINT64_C(1)
                                                      : UINT64_C(0));
};
