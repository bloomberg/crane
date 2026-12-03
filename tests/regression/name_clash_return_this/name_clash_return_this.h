#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct NameClashReturnThis {
  /// Test: match-as-expression where one branch returns the scrutinee itself.
  /// When methodified, this becomes \`return this\` which is a raw pointer, but
  /// the IIFE lambda expects shared_ptr.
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
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &, const uint64_t &>
  static P shape_rect(F &&circle, G &&square, const shape &s) {
    if (std::holds_alternative<shape::Circle>(s.v())) {
      const auto &[n] = std::get<shape::Circle>(s.v());
      return circle(n);
    } else {
      const auto &[n, n0] = std::get<shape::Square>(s.v());
      return square(n, n0);
    }
  }

  template <typename P, typename F, typename G>
  static P shape_rec(F &&circle, G &&square, const shape &s) {
    return shape_rect<P>(circle, square, s);
  }

  /// Inner match returns shape in all branches, one branch returns the argument
  /// itself. The function takes shape as input, so it gets methodified. In the
  /// Blue branch, \`s\` becomes \`this\`.
  static shape maybe_transform(bool flag, const shape &s);
  /// Match on shape where one branch returns the same shape unchanged.
  static shape identity_or_double(const shape &s);
  /// Two shapes, return one of them based on a match on the other.
  static shape pick_shape(const shape &s1, shape s2);
  /// Nested: match on result of a function that may return this.
  static uint64_t nested_this(const shape &s);
};
