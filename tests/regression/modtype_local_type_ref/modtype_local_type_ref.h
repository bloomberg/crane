#pragma once
/// @file
/// A module type whose parameter mentions a type declared in the enclosing
/// module.  The concept is emitted before the enclosing namespace, so the
/// `requires` clause names an identifier that is not declared yet.

#include <concepts>
#include <cstdint>
#include <utility>

struct ModtypeLocalTypeRef {
  using key = uint64_t;
  using entry = std::pair<key, uint64_t>;

  struct point {
    uint64_t px;
    uint64_t py;
  };

  struct S {
    static uint64_t lookup(std::pair<uint64_t, uint64_t> e, uint64_t k);
  };

  struct T {
    static point shift(const point &p, uint64_t d);
  };

  static inline const uint64_t run =
      S::lookup(std::make_pair(UINT64_C(1), UINT64_C(42)), UINT64_C(1)) +
      T::shift(point{UINT64_C(1), UINT64_C(2)}, UINT64_C(3)).px;
};

template <typename M>
concept STORE = requires {
  {
    M::lookup(std::declval<ModtypeLocalTypeRef::entry>(),
              std::declval<ModtypeLocalTypeRef::key>())
  } -> std::same_as<uint64_t>;
};
template <typename M>
concept SHIFT = requires {
  {
    M::shift(std::declval<ModtypeLocalTypeRef::point>(),
             std::declval<uint64_t>())
  } -> std::same_as<ModtypeLocalTypeRef::point>;
};

static_assert(STORE<ModtypeLocalTypeRef::S>);
static_assert(SHIFT<ModtypeLocalTypeRef::T>);
