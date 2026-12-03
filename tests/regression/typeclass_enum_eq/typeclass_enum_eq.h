#pragma once
/// @file

#include <concepts>
#include <utility>

/// Decidable equality, as a typeclass over an arbitrary carrier.
template <typename I, typename A>
concept Eq = requires {
  { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};

struct TypeclassEnumEq {
  /// A three-valued enumeration. Every constructor is nullary, so this extracts
  /// to a C++ `enum class`.
  enum class Color { RED, GREEN, BLUE };

  template <typename P>
  static P color_rect(P red0, P green0, P blue0, Color c) {
    switch (c) {
    case Color::RED: {
      return red0;
    }
    case Color::GREEN: {
      return green0;
    }
    case Color::BLUE: {
      return blue0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P red0, P green0, P blue0, Color c) {
    return color_rect<P>(std::move(red0), std::move(green0), std::move(blue0),
                         c);
  }

  /// Returns `true` when @p x and @p y are the same colour.
  static bool color_eqb(Color x, Color y);

  struct ColorEq {
    static constexpr bool eqb(Color x, Color y) { return color_eqb(x, y); }
  };

  static_assert(Eq<ColorEq, Color>);

  /// Equality at any type with an `TypeclassEnumEq::Eq` instance.
  template <typename EqI, typename A>
    requires Eq<EqI, A>
  static bool is_equal(const A &x, const A &y) {
    return EqI::eqb(x, y);
  }

  static inline const bool test_same =
      is_equal<ColorEq, Color>(Color::RED, Color::RED);
  static inline const bool test_diff =
      is_equal<ColorEq, Color>(Color::RED, Color::BLUE);
};
