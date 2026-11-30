#pragma once
/// @file
/// Crane bug: a projection of a record declared in a module type, whose field
/// is a function, applied to more arguments than the projection takes.  In
/// the functor body <tt>X\.step X\.a (X\.base X\.a)</tt> projects `step` and
/// applies
/// the function it holds; the projection is printed as an accessor lambda
/// and the extra argument is passed to that lambda along with the record:
/// <tt>[](const auto \&_x) { return _x\.step; }(X::a, X::a\.base)</tt>, "no
/// matching function for call".  A record declared outside a module type
/// applies the extra argument to the field's value.

#include "fn.h"
#include <concepts>
#include <cstdint>

template <typename M>
concept T = requires {
  typename M::alg;
  requires (requires {
    {
      M::a
    }
    -> std::convertible_to<typename M::alg>;
  } || requires {
    {
      M::a()
    }
    -> std::convertible_to<typename M::alg>;
  });
};

struct AbstractProjectionOverapplied {
  struct Impl {
    struct alg {
      crane::fn<uint64_t(uint64_t)> step;
      uint64_t base;
    };

    static inline const alg a =
        alg{[](uint64_t x) { return (x + 1); }, UINT64_C(3)};
  };

  template <T X> struct Use {
    static const uint64_t &go() {
      static const uint64_t v = X::a.step(X::a.base);
      return v;
    }
  };

  using U = Use<Impl>;
  static inline const uint64_t result = U::go();
};
