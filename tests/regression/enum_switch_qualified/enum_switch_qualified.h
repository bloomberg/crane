#pragma once
/// @file

#include <cstdint>
#include <utility>

struct EnumSwitchQualified {
  struct Outer {
    enum class Color { RED, BLUE };

    template <typename P> static P color_rect(P f, P f0, Color c) {
      switch (c) {
      case Color::RED: {
        return f;
      }
      case Color::BLUE: {
        return f0;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P> static P color_rec(P f, P f0, Color c) {
      return color_rect<P>(std::move(f), std::move(f0), c);
    }

    static Color flip(Color c);
    static uint64_t code(Color c);
  };

  static inline const uint64_t t = Outer::code(Outer::flip(Outer::Color::RED));
};
