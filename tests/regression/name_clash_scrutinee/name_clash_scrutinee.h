#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NameClashScrutinee {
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
    return color_rect<P>(std::move(red), std::move(green), std::move(blue), c);
  }

  struct shape {
    // TYPES
    struct Circle {
      uint64_t a0;
    };

    struct Square {
      uint64_t a0;
      uint64_t a1;
    };

    using variant_t = std::variant<Circle, Square>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Square _v) : v_(std::move(_v)) {}

    static shape circle(uint64_t a0) { return shape(Circle{a0}); }

    static shape square(uint64_t a0, uint64_t a1) {
      return shape(Square{a0, a1});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// Nested match: match on shape, and within a branch, match on color.
    uint64_t nested_match(Color c) const {
      if (std::holds_alternative<Circle>(this->v())) {
        const auto &[r] = std::get<Circle>(this->v());
        switch (c) {
        case Color::RED: {
          return r + 10;
        }
        case Color::GREEN: {
          return r + 20;
        }
        case Color::BLUE: {
          return r + 30;
        }
        default:
          std::unreachable();
        }
      } else {
        const auto &[w, h] = std::get<Square>(this->v());
        switch (c) {
        case Color::RED: {
          return w * h;
        }
        case Color::GREEN: {
          return w + h;
        }
        case Color::BLUE: {
          return 0;
        }
        default:
          std::unreachable();
        }
      }
    }

    /// Sequential matches on different types in the same function.
    uint64_t describe(Color c) const {
      uint64_t color_val = [&]() {
        switch (c) {
        case Color::RED: {
          return UINT64_C(1);
        }
        case Color::GREEN: {
          return UINT64_C(2);
        }
        case Color::BLUE: {
          return UINT64_C(3);
        }
        default:
          std::unreachable();
        }
      }();
      uint64_t shape_val = [&]() {
        if (std::holds_alternative<Circle>(this->v())) {
          const auto &[r] = std::get<Circle>(this->v());
          return r;
        } else {
          const auto &[w, h] = std::get<Square>(this->v());
          return w + h;
        }
      }();
      return color_val + shape_val;
    }

    template <typename P, typename F, typename G>
    P shape_rec(F &&circle, G &&square) const {
      return this->template shape_rect<P>(circle, square);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
               std::is_invocable_r_v<P, G &, const uint64_t &, const uint64_t &>
    P shape_rect(F &&circle, G &&square) const {
      if (std::holds_alternative<Circle>(this->v())) {
        const auto &[n] = std::get<Circle>(this->v());
        return circle(n);
      } else {
        const auto &[n, n0] = std::get<Square>(this->v());
        return square(n, n0);
      }
    }
  };

  /// Three levels of nesting.
  struct wrapper {
    // TYPES
    struct Wrap {
      Color a0;
      shape a1;
    };

    struct Empty {};

    using variant_t = std::variant<Wrap, Empty>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    wrapper() {}

    explicit wrapper(Wrap _v) : v_(std::move(_v)) {}

    explicit wrapper(Empty _v) : v_(_v) {}

    static wrapper wrap(Color a0, shape a1) {
      return wrapper(Wrap{a0, std::move(a1)});
    }

    static wrapper empty() { return wrapper(Empty{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t triple_nest() const {
      if (std::holds_alternative<Empty>(this->v())) {
        return 0;
      }
      const auto &[c, s] = std::get<Wrap>(this->v());
      if (std::holds_alternative<shape::Circle>(s.v())) {
        const auto &[r] = std::get<shape::Circle>(s.v());
        switch (c) {
        case Color::RED: {
          return r;
        }
        case Color::GREEN: {
          return r * 2;
        }
        case Color::BLUE: {
          return r * 3;
        }
        default:
          std::unreachable();
        }
      } else {
        const auto &[w0, h] = std::get<shape::Square>(s.v());
        switch (c) {
        case Color::RED: {
          return w0 + h;
        }
        case Color::GREEN: {
          return w0 * h;
        }
        case Color::BLUE: {
          return 0;
        }
        default:
          std::unreachable();
        }
      }
    }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const Color &, const shape &>
  static P wrapper_rect(F &&wrap, P empty, const wrapper &w) {
    if (std::holds_alternative<wrapper::Empty>(w.v())) {
      return empty;
    }
    const auto &[c, s] = std::get<wrapper::Wrap>(w.v());
    return wrap(c, s);
  }

  template <typename P, typename F>
  static P wrapper_rec(F &&wrap, P empty, const wrapper &w) {
    return wrapper_rect<P>(wrap, std::move(empty), w);
  }
};
