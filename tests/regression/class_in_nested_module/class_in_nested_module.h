#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <utility>

template <typename I, typename A>
concept Show = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
  { I::tag() } -> std::convertible_to<uint64_t>;
};

/// A typeclass becomes a C++ concept, and a module becomes a struct. A class
/// declared inside a module therefore emits a concept inside a struct, which
/// C++ allows only at namespace scope; every later reference to the class then
/// fails to resolve as well.
struct ClassInNestedModule {
  struct Cls {
    struct SN {
      constexpr static uint64_t sz(uint64_t x) { return x; }

      constexpr static uint64_t tag() { return 1; }
    };

    static_assert(Show<SN, uint64_t>);
  };

  template <typename ShowI, typename A>
    requires Show<ShowI, A>
  static uint64_t use(const A &x) {
    return ShowI::sz(x) + ShowI::tag();
  }

  static inline const uint64_t run = use<Cls::SN, uint64_t>(UINT64_C(5));
};
