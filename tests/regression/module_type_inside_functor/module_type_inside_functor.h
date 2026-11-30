#pragma once
/// @file
/// Crane bug: a module type declared inside a functor's body is never
/// emitted.  `Make`'s body declares `HasF`, whose parameter mentions the
/// functor parameter's <tt>X\.t</tt>, and a functor `Apply (Y : HasF)`
/// constrained
/// by it; `Make` becomes a class template, inside which a concept cannot be
/// declared, and no concept is emitted anywhere else: "unknown type name
/// 'HasF'".  A module type nested in a plain module works
/// (`regression/nested_module_type_concept`).

#include <concepts>
#include <cstdint>
#include <utility>

template <typename M, typename X>
concept Make_HasF = requires {
  { M::f(std::declval<typename X::t>()) } -> std::same_as<uint64_t>;
};
template <typename M>
concept T = requires {
  typename M::t;
  requires (requires {
    {
      M::z
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::z()
    }
    -> std::convertible_to<typename M::t>;
  });
};

struct ModuleTypeInsideFunctor {
  template <T X> struct Make {
    template <Make_HasF<X> Y> struct Apply {
      static const uint64_t &go() {
        static const uint64_t v = Y::f(X::z);
        return v;
      }
    };
  };

  struct NatT {
    using t = uint64_t;
    static constexpr uint64_t z = 6;
  };

  using M1 = Make<NatT>;

  struct F1 {
    static uint64_t f(uint64_t n);
  };

  using A1 = M1::Apply<F1>;
  static inline const uint64_t result = A1::go();
};
