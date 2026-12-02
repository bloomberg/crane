#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NestedMod {
  struct Outer {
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

    struct Inner {
      struct shape {
        // TYPES
        struct Circle {
          uint64_t a0;
        };

        struct Square {
          uint64_t a0;
        };

        struct Triangle {
          uint64_t a0;
          uint64_t a1;
          uint64_t a2;
        };

        using variant_t = std::variant<Circle, Square, Triangle>;

      private:
        // DATA
        variant_t v_;

      public:
        // CREATORS
        shape() {}

        explicit shape(Circle _v) : v_(std::move(_v)) {}

        explicit shape(Square _v) : v_(std::move(_v)) {}

        explicit shape(Triangle _v) : v_(std::move(_v)) {}

        static shape circle(uint64_t a0) { return shape(Circle{a0}); }

        static shape square(uint64_t a0) { return shape(Square{a0}); }

        static shape triangle(uint64_t a0, uint64_t a1, uint64_t a2) {
          return shape(Triangle{a0, a1, a2});
        }

        // MANIPULATORS
        inline variant_t &v_mut() { return v_; }

        // ACCESSORS
        const variant_t &v() const { return v_; }
      };

      template <typename P, typename F0, typename F1, typename F2>
        requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
                 std::is_invocable_r_v<P, F1 &, const uint64_t &> &&
                 std::is_invocable_r_v<P, F2 &, const uint64_t &,
                                       const uint64_t &, const uint64_t &>
      static P shape_rect(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
        if (std::holds_alternative<shape::Circle>(s.v())) {
          const auto &[n] = std::get<shape::Circle>(s.v());
          return f(n);
        } else if (std::holds_alternative<shape::Square>(s.v())) {
          const auto &[n] = std::get<shape::Square>(s.v());
          return f0(n);
        } else {
          const auto &[n, n0, n1] = std::get<shape::Triangle>(s.v());
          return f1(n, n0, n1);
        }
      }

      template <typename P, typename F0, typename F1, typename F2>
      static P shape_rec(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
        return shape_rect<P>(f, f0, f1, s);
      }

      static uint64_t area(const shape &s);
    };

    static uint64_t shape_with_color(const Inner::shape &s, Color c);
    static uint64_t color_code(Color c);
  };

  static inline const Outer::Inner::shape my_circle =
      Outer::Inner::shape::circle(UINT64_C(5));
  static constexpr Outer::Color my_color = Outer::Color::RED;
  static inline const uint64_t test_area = Outer::Inner::area(my_circle);
  static inline const uint64_t test_combined =
      Outer::shape_with_color(my_circle, my_color);
  static inline const uint64_t test_color = Outer::color_code(my_color);
};
