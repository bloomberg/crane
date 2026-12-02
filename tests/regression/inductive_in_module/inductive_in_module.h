#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct InductiveInModule {
  struct Inner {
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

      template <typename A, typename P, typename F1>
        requires std::is_invocable_r_v<P, F1 &, const A &>
      static P option_rect(P f, F1 &&f0, const option<A> &o) {
        if (std::holds_alternative<typename option<A>::None>(o.v())) {
          return f;
        } else {
          const auto &[a] = std::get<typename option<A>::Some>(o.v());
          return f0(a);
        }
      }

      template <typename A, typename P, typename F1>
      static P option_rec(P f, F1 &&f0, const option<A> &o) {
        return option_rect<A, P>(std::move(f), f0, o);
      }

      template <typename A>
      static A get_or_default(A default_, const option<A> &o) {
        if (std::holds_alternative<typename option<A>::None>(o.v())) {
          return default_;
        } else {
          const auto &[x] = std::get<typename option<A>::Some>(o.v());
          return x;
        }
      }
    };

    static inline const uint64_t test_option = Middle::get_or_default<uint64_t>(
        UINT64_C(42), Middle::option<uint64_t>::some(UINT64_C(99)));
  };

  static inline const uint64_t final_test = Outer::test_option;
};
