#pragma once
/// @file

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

template <typename I>
concept Magma = requires {
  typename I::carrier;
  {
    I::op(std::declval<typename I::carrier>(),
          std::declval<typename I::carrier>())
  } -> std::convertible_to<typename I::carrier>;
};

struct TodoDependentFieldAlias {
  using carrier = crane::obj;

  struct nat_magma {
    using carrier = uint64_t;

    static constexpr uint64_t op(uint64_t n, uint64_t m) { return n + m; }
  };

  static_assert(Magma<nat_magma>);

  template <Magma MagmaI>
  static typename MagmaI::carrier pick_op(const typename MagmaI::carrier &x,
                                          const typename MagmaI::carrier &x0) {
    return MagmaI::op(x, x0);
  }

  static inline const uint64_t test_value =
      crane::any_cast<uint64_t>(pick_op<nat_magma>(UINT64_C(2), UINT64_C(3)));
};
