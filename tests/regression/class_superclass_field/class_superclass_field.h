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
    static constexpr bool eqb(uint64_t n, uint64_t m) { return n == m; }
  };

  static_assert(Eqb<eqnat, uint64_t>);

  struct ordnat {
    using ord_eq = eqnat;

    static constexpr bool le(uint64_t n, uint64_t m) { return n <= m; }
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

  static inline const uint64_t go = cmp<ordnat, uint64_t>(1, 2);
};
