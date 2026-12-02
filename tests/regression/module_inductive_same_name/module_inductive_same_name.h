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

    template <typename P> static P Color_rect(P f, P f0, Color c) {
      switch (c) {
      case Color::R: {
        return f;
      }
      case Color::G: {
        return f0;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P> static P Color_rec(P f, P f0, Color c) {
      return Color_rect<P>(std::move(f), std::move(f0), c);
    }

    static uint64_t v(Color c);
  };

  static uint64_t run(uint64_t k);
};
