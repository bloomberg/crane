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

  template <typename BoxedI, typename A>
    requires Boxed<BoxedI, A>
  static A pick() {
    return BoxedI::boxed_default();
  }

  static inline const uint64_t test_value =
      pick<natBoxed, uint64_t>() + pick<natBoxed, uint64_t>();
};
