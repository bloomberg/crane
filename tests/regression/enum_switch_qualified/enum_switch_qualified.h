#pragma once
/// @file

#include <cstdint>
#include <utility>

struct EnumSwitchQualified {
  struct Outer {
    enum class Color { RED, BLUE };

    template <typename P> static P color_rect(P red, P blue, Color c) {
      switch (c) {
      case Color::RED: {
        return red;
      }
      case Color::BLUE: {
        return blue;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P> static P color_rec(P red, P blue, Color c) {
      return color_rect<P>(std::move(red), std::move(blue), c);
    }

    static Color flip(Color c);
    static uint64_t code(Color c);
  };

  static inline const uint64_t t = Outer::code(Outer::flip(Outer::Color::RED));
};
