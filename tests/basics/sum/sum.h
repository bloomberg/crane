#pragma once
/// @file
/// Test extraction of sum types.

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct Sum {
  template <typename A, typename B> struct either {
    // TYPES
    struct Left {
      A a0;
    };

    struct Right {
      B a0;
    };

    using variant_t = std::variant<Left, Right>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    either() {}

    explicit either(Left _v) : v_(std::move(_v)) {}

    explicit either(Right _v) : v_(std::move(_v)) {}

    static either<A, B> left(A a0) { return either<A, B>(Left{std::move(a0)}); }

    static either<A, B> right(B a0) {
      return either<A, B>(Right{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const B &>
    either<A, T1> map_right(F &&f) const {
      if (std::holds_alternative<Left>(this->v())) {
        const auto &[a] = std::get<Left>(this->v());
        return either<A, T1>::left(a);
      } else {
        const auto &[b] = std::get<Right>(this->v());
        return either<A, T1>::right(f(b));
      }
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    either<T1, B> map_left(F &&f) const {
      if (std::holds_alternative<Left>(this->v())) {
        const auto &[a] = std::get<Left>(this->v());
        return either<T1, B>::left(f(a));
      } else {
        const auto &[b] = std::get<Right>(this->v());
        return either<T1, B>::right(b);
      }
    }

    bool is_left() const {
      if (std::holds_alternative<Left>(this->v())) {
        return true;
      }
      return false;
    }

    template <typename T1, typename F, typename G>
    T1 either_rec(F &&left, G &&right) const {
      return this->template either_rect<T1>(left, right);
    }

    template <typename T1, typename F, typename G>
      requires std::is_invocable_r_v<T1, F &, const A &> &&
               std::is_invocable_r_v<T1, G &, const B &>
    T1 either_rect(F &&left, G &&right) const {
      if (std::holds_alternative<Left>(this->v())) {
        const auto &[a] = std::get<Left>(this->v());
        return left(a);
      } else {
        const auto &[b] = std::get<Right>(this->v());
        return right(b);
      }
    }
  };

  static inline const either<uint64_t, bool> left_val =
      either<uint64_t, bool>::left(5);
  static inline const either<uint64_t, bool> right_val =
      either<uint64_t, bool>::right(true);
  static uint64_t either_to_nat(const either<uint64_t, uint64_t> &e);

  template <typename A, typename B, typename C> struct triple {
    // TYPES
    struct First {
      A a0;
    };

    struct Second {
      B a0;
    };

    struct Third {
      C a0;
    };

    using variant_t = std::variant<First, Second, Third>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    triple() {}

    explicit triple(First _v) : v_(std::move(_v)) {}

    explicit triple(Second _v) : v_(std::move(_v)) {}

    explicit triple(Third _v) : v_(std::move(_v)) {}

    static triple<A, B, C> first(A a0) {
      return triple<A, B, C>(First{std::move(a0)});
    }

    static triple<A, B, C> second(B a0) {
      return triple<A, B, C>(Second{std::move(a0)});
    }

    static triple<A, B, C> third(C a0) {
      return triple<A, B, C>(Third{std::move(a0)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F, typename G, typename H>
    T1 triple_rec(F &&first, G &&second, H &&third) const {
      return this->template triple_rect<T1>(first, second, third);
    }

    template <typename T1, typename F, typename G, typename H>
      requires std::is_invocable_r_v<T1, F &, const A &> &&
               std::is_invocable_r_v<T1, G &, const B &> &&
               std::is_invocable_r_v<T1, H &, const C &>
    T1 triple_rect(F &&first, G &&second, H &&third) const {
      if (std::holds_alternative<First>(this->v())) {
        const auto &[a] = std::get<First>(this->v());
        return first(a);
      } else if (std::holds_alternative<Second>(this->v())) {
        const auto &[b] = std::get<Second>(this->v());
        return second(b);
      } else {
        const auto &[c] = std::get<Third>(this->v());
        return third(c);
      }
    }
  };

  static inline const triple<uint64_t, bool, uint64_t> triple_test =
      triple<uint64_t, bool, uint64_t>::second(true);
  static inline const bool test_left = left_val.is_left();
  static inline const bool test_right = right_val.is_left();
  static inline const uint64_t test_either =
      either_to_nat(either<uint64_t, uint64_t>::left(3));
};
