#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

/// A binding read only in a switch's `default` arm: dead-binding removal must
/// see the arm, or the declaration goes and the arm names nothing.
struct SwitchDefaultReadsBinding {
  enum class Color { RED, GREEN, BLUE, BLACK };

  template <typename P>
  static P color_rect(P red, P green, P blue, P black, Color c) {
    switch (c) {
    case Color::RED: {
      return red;
    }
    case Color::GREEN: {
      return green;
    }
    case Color::BLUE: {
      return blue;
    }
    case Color::BLACK: {
      return black;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P color_rec(P red, P green, P blue, P black, Color c) {
    return color_rect<P>(std::move(red), std::move(green), std::move(blue),
                         std::move(black), c);
  }

  struct shade {
    // DATA
    Color a;
    Color b;

    // ACCESSORS
    shade clone() const { return {a, b}; }

    // CREATORS
    static shade shade0(Color a, Color b) { return {a, b}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const Color &, const Color &>
  static P shade_rect(F &&shade0, const shade &s) {
    const auto &[a, b] = s;
    return shade0(a, b);
  }

  template <typename P, typename F>
  static P shade_rec(F &&shade0, const shade &s) {
    return shade_rect<P>(shade0, s);
  }

  static shade pick(Color c);
};
