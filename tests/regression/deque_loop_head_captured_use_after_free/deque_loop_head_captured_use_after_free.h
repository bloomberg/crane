#pragma once
/// @file
/// Under `Set Crane Loopify` and `Mapping.DequeList`, a loop whose accumulator
/// reads the list's head, bound by reference into the list, other than by name
/// in the update: a closure capturing the head (`t_fun`), a closure pushed onto
/// a list (`t_list`), fields of a pair head (`t_pair`), and an accumulator that
/// is an `if` (`t_if`) or a `let` (`t_let`). The list's next value is staged in
/// a temporary and assigned after the accumulator, so the head is read before
/// the list is overwritten. Found by cranefuzz (round 52, FZ_DEQUE mode, seed
/// 52001). Expected: `t_fun = 139`, `t_list = 223`, `t_pair = 13`,
/// `t_if = 1200`, `t_let = 1040403`.

#include "fn.h"
#include <cstdint>
#include <deque>
#include <utility>

struct DequeLoopHeadCapturedUseAfterFree {
  static uint64_t compose(const crane::fn<uint64_t(uint64_t)> &f,
                          const std::deque<uint64_t> &l);
  static std::deque<crane::fn<uint64_t(uint64_t)>>
  adders(std::deque<crane::fn<uint64_t(uint64_t)>> fs,
         const std::deque<uint64_t> &l);
  static uint64_t affine(const crane::fn<uint64_t(uint64_t)> &f,
                         const std::deque<std::pair<uint64_t, uint64_t>> &l);
  static uint64_t small_digits(uint64_t s, const std::deque<uint64_t> &l);
  static uint64_t squares(uint64_t s, const std::deque<uint64_t> &l);
  static inline const uint64_t t_fun =
      compose([](uint64_t x) { return x; }, [](auto _a0, auto _a1) {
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
  static inline const uint64_t t_list = [](auto _f, const auto &_l, auto _a) {
    for (const auto &_x : _l) _a = _f(_a, _x);
    return _a;
  }(
      [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) { return f(a); },
      adders(
          std::deque<crane::fn<uint64_t(uint64_t)>>{}, [](auto _a0, auto _a1) {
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
          }(UINT64_C(4), std::deque<uint64_t>{}))))),
      UINT64_C(1));
  static inline const uint64_t t_pair = affine(
      [](uint64_t x) { return x; },
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::make_pair(UINT64_C(1), UINT64_C(2)), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(std::make_pair(UINT64_C(3), UINT64_C(4)),
        std::deque<std::pair<uint64_t, uint64_t>>{})));
  static inline const uint64_t t_if = small_digits(0, [](auto _a0, auto _a1) {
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
  static inline const uint64_t t_let = squares(0, [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(1), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(2), [](auto _a0, auto _a1) {
    _a1.push_front(_a0);
    return _a1;
  }(UINT64_C(3), std::deque<uint64_t>{}))));
};
