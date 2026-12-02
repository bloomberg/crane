#pragma once
/// @file

#include <type_traits>
#include <utility>
#include <variant>

/// A binding read only in a switch's `default` arm: dead-binding removal must
/// see the arm, or the declaration goes and the arm names nothing.
struct SwitchDefaultReadsBinding {
  enum class Color { RED, GREEN, BLUE, BLACK };

  template <typename P> static P color_rect(P f, P f0, P f1, P f2, Color c) {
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
    case Color::BLACK: {
      return f2;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P f, P f0, P f1, P f2, Color c) {
    return color_rect<P>(std::move(f), std::move(f0), std::move(f1),
                         std::move(f2), c);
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

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const Color &, const Color &>
  static P shade_rect(F0 &&f, const shade &s) {
    const auto &[a, b] = s;
    return f(a, b);
  }

  template <typename P, typename F0>
  static P shade_rec(F0 &&f, const shade &s) {
    return shade_rect<P>(f, s);
  }

  static shade pick(Color c);
};
