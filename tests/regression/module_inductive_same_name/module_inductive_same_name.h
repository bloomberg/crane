#pragma once
/// @file

#include <cstdint>
#include <utility>

struct ModuleInductiveSameName {
  /// A submodule containing an inductive of the same name. A C++ member may not
  /// share its enclosing class's name, so the module is emitted as
  /// `struct Color_Mod` holding `enum class Color`.
  struct Color_Mod {
    enum class Color { R, G };

    template <typename P> static P Color_rect(P r, P g, Color c) {
      switch (c) {
      case Color::R: {
        return r;
      }
      case Color::G: {
        return g;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P> static P Color_rec(P r, P g, Color c) {
      return Color_rect<P>(std::move(r), std::move(g), c);
    }

    static uint64_t v(Color c);
  };

  static uint64_t run(uint64_t k);
};
