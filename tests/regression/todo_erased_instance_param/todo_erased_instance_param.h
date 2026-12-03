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
    static constexpr uint64_t def() { return 4; }
  };

  static_assert(Default<natDefault, uint64_t>);

  template <typename DefaultI, typename A>
    requires Default<DefaultI, A>
  static A pick() {
    return DefaultI::def();
  }

  static inline const uint64_t test_value =
      pick<natDefault, uint64_t>() + pick<natDefault, uint64_t>();
};
