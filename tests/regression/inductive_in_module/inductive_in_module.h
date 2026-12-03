#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct InductiveInModule {
  struct Inner {
    enum class Color { RED, GREEN, BLUE };

    template <typename P> static P color_rect(P red, P green, P blue, Color c) {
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
      default:
        std::unreachable();
      }
    }

    template <typename P> static P color_rec(P red, P green, P blue, Color c) {
      return color_rect<P>(std::move(red), std::move(green), std::move(blue),
                           c);
    }

    static constexpr Color default_color = Color::RED;
    static uint64_t color_to_nat(Color c);
  };

  static inline const uint64_t test_color =
      Inner::color_to_nat(Inner::Color::RED);

  struct Outer {
    struct Middle {
      template <typename A> struct option {
        // TYPES
        struct None {};

        struct Some {
          A a;
        };

        using variant_t = std::variant<None, Some>;

      private:
        // DATA
        variant_t v_;

      public:
        // CREATORS
        option() {}

        explicit option(None _v) : v_(_v) {}

        explicit option(Some _v) : v_(std::move(_v)) {}

        static option<A> none() { return option<A>(None{}); }

        static option<A> some(A a) { return option<A>(Some{std::move(a)}); }

        // MANIPULATORS
        inline variant_t &v_mut() { return v_; }

        // ACCESSORS
        const variant_t &v() const { return v_; }
      };

      template <typename A, typename P, typename F>
        requires std::is_invocable_r_v<P, F &, const A &>
      static P option_rect(P none, F &&some, const option<A> &o) {
        if (std::holds_alternative<typename option<A>::None>(o.v())) {
          return none;
        }
        const auto &[a] = std::get<typename option<A>::Some>(o.v());
        return some(a);
      }

      template <typename A, typename P, typename F>
      static P option_rec(P none, F &&some, const option<A> &o) {
        return option_rect<A, P>(std::move(none), some, o);
      }

      template <typename A>
      static A get_or_default(A default_, const option<A> &o) {
        if (std::holds_alternative<typename option<A>::None>(o.v())) {
          return default_;
        }
        const auto &[x] = std::get<typename option<A>::Some>(o.v());
        return x;
      }
    };

    static inline const uint64_t test_option = Middle::get_or_default<uint64_t>(
        42, Middle::option<uint64_t>::some(99));
  };

  static inline const uint64_t final_test = Outer::test_option;
};
