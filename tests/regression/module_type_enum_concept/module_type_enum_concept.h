#pragma once
/// @file
/// Crane bug: a module type declaring an enum-shaped inductive becomes a
/// concept that its implementations cannot satisfy.  The concept requires
/// `typename M::color`, under the Rocq name, but an enum inductive is
/// emitted as `enum class Color`, capitalised, so `Use<Impl>` fails its
/// constraint: "no type named 'color' in 'Impl'".  The functor body itself
/// refers to `X::Color::RED` correctly; only the concept uses the wrong
/// name.  A non-enum inductive in a module type works
/// (`regression/ind_param`).

#include <cstdint>
#include <utility>

template <typename M>
concept T = requires {
  typename M::Color;
};

struct ModuleTypeEnumConcept {
  struct Impl {
    enum class Color { RED, GREEN };

    template <typename T1> static T1 color_rect(T1 f0, T1 f1, Color c) {
      switch (c) {
      case Color::RED: {
        return f0;
      }
      case Color::GREEN: {
        return f1;
      }
      default:
        std::unreachable();
      }
    }

    template <typename T1> static T1 color_rec(T1 f0, T1 f1, Color c) {
      return color_rect<T1>(std::move(f0), std::move(f1), c);
    }
  };

  template <T X> struct Use {
    constexpr static uint64_t f(X::Color c) {
      switch (c) {
      case X::Color::RED: {
        return 1;
      }
      case X::Color::GREEN: {
        return 2;
      }
      default:
        std::unreachable();
      }
    }
  };

  using U = Use<Impl>;
  static inline const uint64_t result = U::f(Impl::Color::GREEN);
};
