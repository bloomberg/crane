#pragma once
/// @file

#include <concepts>
#include <utility>

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };
template <typename I, typename A>
concept Factory = requires {
  { I::make(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct TypeclassMethodFunctionReturnProbe {
  struct boolFactory {
    static constexpr Bool_ make(Bool_ x, Bool_ y) {
      switch (x) {
      case Bool_::TRUE_: {
        return y;
      }
      case Bool_::FALSE_: {
        return x;
      }
      default:
        std::unreachable();
      }
    }
  };

  static_assert(Factory<boolFactory, Bool_>);
  static Bool_ partial(Bool_ x);
  static inline const Bool_ sample = partial(Bool_::FALSE_);
};
