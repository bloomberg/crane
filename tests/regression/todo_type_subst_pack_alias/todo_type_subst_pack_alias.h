#pragma once
/// @file

#include "fn.h"
#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

template <typename I>
concept Pack = requires {
  typename I::carrier;
  {
    I::step(std::declval<typename I::carrier>())
  } -> std::convertible_to<typename I::carrier>;
} && (requires {
  {
    I::seed()
  }
  -> std::convertible_to<typename I::carrier>;
} || requires {
  {
    I::seed
  }
  -> std::convertible_to<typename I::carrier>;
});

struct TodoTypeSubstPackAlias {
  using carrier = crane::obj;

  template <Pack PackI>
  static typename PackI::carrier step_of(const typename PackI::carrier &x) {
    return PackI::step(x);
  }

  template <Pack PackI> static typename PackI::carrier run_twice() {
    crane::fn<typename PackI::carrier(typename PackI::carrier)> alias =
        [](typename PackI::carrier _x0) -> typename PackI::carrier {
          return step_of<PackI>(_x0);
        };
    return alias(alias(PackI::seed()));
  }

  struct nat_pack {
    using carrier = uint64_t;

    constexpr static uint64_t seed() { return 3; }

    constexpr static uint64_t step(uint64_t x) { return x + 1; }
  };

  static_assert(Pack<nat_pack>);
  static inline const uint64_t test_value =
      crane::any_cast<uint64_t>(run_twice<nat_pack>());
};
