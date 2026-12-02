#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <utility>

template <typename I, typename A>
concept Numeric = requires {
  { I::to_nat_val(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct TodoTypeclassRequires {
  struct NatNumeric {
    constexpr static uint64_t to_nat_val(uint64_t n) { return n; }
  };

  static_assert(Numeric<NatNumeric, uint64_t>);

  template <typename NumericI, typename A>
    requires Numeric<NumericI, A>
  static uint64_t double_val(const A &x) {
    return NumericI::to_nat_val(x) + NumericI::to_nat_val(x);
  }

  static inline const uint64_t test_result =
      double_val<NatNumeric, uint64_t>(UINT64_C(7));
};
