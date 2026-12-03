#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NestedMod {
  struct Outer {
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

      template <typename P, typename F, typename G, typename H>
        requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
                 std::is_invocable_r_v<P, G &, const uint64_t &> &&
                 std::is_invocable_r_v<P, H &, const uint64_t &,
                                       const uint64_t &, const uint64_t &>
      static P shape_rect(F &&circle, G &&square, H &&triangle,
                          const shape &s) {
        if (std::holds_alternative<shape::Circle>(s.v())) {
          const auto &[n] = std::get<shape::Circle>(s.v());
          return circle(n);
        } else if (std::holds_alternative<shape::Square>(s.v())) {
          const auto &[n] = std::get<shape::Square>(s.v());
          return square(n);
        } else {
          const auto &[n, n0, n1] = std::get<shape::Triangle>(s.v());
          return triangle(n, n0, n1);
        }
      }

      template <typename P, typename F, typename G, typename H>
      static P shape_rec(F &&circle, G &&square, H &&triangle, const shape &s) {
        return shape_rect<P>(circle, square, triangle, s);
      }

      static uint64_t area(const shape &s);
    };

    static uint64_t shape_with_color(const Inner::shape &s, Color c);
    static uint64_t color_code(Color c);
  };

  static inline const Outer::Inner::shape my_circle =
      Outer::Inner::shape::circle(5);
  static constexpr Outer::Color my_color = Outer::Color::RED;
  static inline const uint64_t test_area = Outer::Inner::area(my_circle);
  static inline const uint64_t test_combined =
      Outer::shape_with_color(my_circle, my_color);
  static inline const uint64_t test_color = Outer::color_code(my_color);
};
