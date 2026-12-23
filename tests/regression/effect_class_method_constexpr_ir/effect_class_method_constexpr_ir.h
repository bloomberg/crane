#pragma once
/// @file
/// An instance of a class whose method answers an action: the method performs
/// it at each call, and is no `constexpr` value. Expected: extracts under
/// `CRANE_CHECK_IR`; `t` prints "x".

#include <concepts>
#include <cstdint>
#include <iostream>
#include <utility>

template <typename I, typename T>
concept Log = requires {
  { I::log(std::declval<T>()) } -> std::convertible_to<void>;
};

struct EffectClassMethodConstexprIr {
  struct log_nat {
    static void log(uint64_t) { std::cout << "x"; }
  };

  static_assert(Log<log_nat, uint64_t>);
  static uint64_t t();
};
