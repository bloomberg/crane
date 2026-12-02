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

  template <typename P> static P color_rect(P f, P f0, P f1, Color c) {
    switch (c) {
    case Color::RED: {
      return f;
    }
    case Color::GREEN: {
      return f0;
    }
    case Color::BLUE: {
      return f1;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P f, P f0, P f1, Color c) {
    return color_rect<P>(std::move(f), std::move(f0), std::move(f1), c);
  }

  /// Returns `true` when @p x and @p y are the same colour.
  static bool color_eqb(Color x, Color y);

  struct ColorEq {
    constexpr static bool eqb(Color a0, Color a1) { return color_eqb(a0, a1); }
  };

  static_assert(Eq<ColorEq, Color>);

  /// Equality at any type with an TypeclassEnumEq::Eq instance.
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
