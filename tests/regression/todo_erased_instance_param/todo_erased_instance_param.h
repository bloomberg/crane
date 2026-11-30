#pragma once
/// @file

#include <concepts>
#include <cstdint>

template <typename I, typename A>
concept Default = requires {
  { I::def() } -> std::convertible_to<A>;
};

struct TodoErasedInstanceParam {
  struct natDefault {
    constexpr static uint64_t def() { return 4; }
  };

  static_assert(Default<natDefault, uint64_t>);

  /// @tparam _tcI0 instance of class Default
  template <typename _tcI0, typename T1>
    requires Default<_tcI0, T1>
  static T1 pick() {
    return _tcI0::def();
  }

  static inline const uint64_t test_value =
      pick<natDefault, uint64_t>() + pick<natDefault, uint64_t>();
};
