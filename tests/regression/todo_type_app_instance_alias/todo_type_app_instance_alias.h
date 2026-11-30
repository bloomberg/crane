#pragma once
/// @file

#include <concepts>
#include <cstdint>

template <typename I, typename A>
concept Boxed = requires {
  { I::boxed_default() } -> std::convertible_to<A>;
};

struct TodoTypeAppInstanceAlias {
  struct natBoxed {
    constexpr static uint64_t boxed_default() { return 7; }
  };

  static_assert(Boxed<natBoxed, uint64_t>);

  /// @tparam _tcI0 instance of class Boxed
  template <typename _tcI0, typename T1>
    requires Boxed<_tcI0, T1>
  static T1 pick() {
    return _tcI0::boxed_default();
  }

  static inline const uint64_t test_value =
      pick<natBoxed, uint64_t>() + pick<natBoxed, uint64_t>();
};
