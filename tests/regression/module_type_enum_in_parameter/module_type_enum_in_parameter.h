#pragma once
/// @file
/// Crane bug: a module type's `Parameter` whose type mentions an enum the
/// module type declares is required with the enum misspelled. The enum is
/// declared `enum class Color` and the concept requires `typename M::Color` for
/// the type itself (`regression/module_type_enum_concept`), but the requirement
/// for `paint : color -> t -> t` prints its parameter types with the Rocq
/// spelling: `M::paint(std::declval<typename M::color>(), ...)`, "no type named
/// 'color'".

#include <concepts>
#include <cstdint>
#include <utility>

template <typename M>
concept T = requires {
  typename M::Color;
  typename M::t;
  {
    M::paint(std::declval<typename M::Color>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  requires (requires {
    {
      M::base
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::base()
    }
    -> std::convertible_to<typename M::t>;
  });
};

struct ModuleTypeEnumInParameter {
  struct Impl {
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

    using t = uint64_t;
    static t paint(Color c, uint64_t n);
    static inline const t base = UINT64_C(0);
  };

  template <T X> struct Use {
    static const typename X::t &go() {
      static const typename X::t v =
          X::paint(X::Color::BLUE, X::paint(X::Color::RED, X::base));
      return v;
    }
  };

  using U = Use<Impl>;
  static inline const uint64_t result = U::go();
};
