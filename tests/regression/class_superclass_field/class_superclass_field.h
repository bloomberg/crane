#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <utility>

template <typename I, typename A>
concept Eqb = requires {
  { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};
template <typename I, typename A>
concept Ord = requires {
  typename I::ord_eq;
  { I::le(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};

struct ClassSuperclassField {
  struct eqnat {
    constexpr static bool eqb(uint64_t a0, uint64_t a1) { return a0 == a1; }
  };

  static_assert(Eqb<eqnat, uint64_t>);

  struct ordnat {
    using ord_eq = eqnat;

    constexpr static bool le(uint64_t a0, uint64_t a1) { return a0 <= a1; }
  };

  static_assert(Ord<ordnat, uint64_t>);

  template <typename OrdI, typename A>
    requires Ord<OrdI, A>
  static uint64_t cmp(const A &x, const A &y) {
    if (OrdI::ord_eq::eqb(x, y)) {
      return 0;
    }
    if (OrdI::le(x, y)) {
      return 1;
    }
    return 2;
  }

  static inline const uint64_t go =
      cmp<ordnat, uint64_t>(UINT64_C(1), UINT64_C(2));
};
