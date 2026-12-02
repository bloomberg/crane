#pragma once
/// @file
/// Test matching on empty types (absurd patterns)

#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct EmptyMatch {
  struct empty {
    empty() = delete;
  };

  template <typename P> static P empty_rect(const empty &) {
    throw std::logic_error("absurd case");
  }

  template <typename P> static P empty_rec(const empty &_x) {
    return empty_rect<P>(_x);
  }

  template <typename A> static A absurd(const empty &_x) {
    return empty_rect<A>(_x);
  }

  static uint64_t from_empty(const empty &e);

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
  };

  template <typename A, typename B, typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const A &> &&
             std::is_invocable_r_v<P, F1 &, const B &>
  static P either_rect(F0 &&f, F1 &&f0, const either<A, B> &e) {
    if (std::holds_alternative<typename either<A, B>::Left>(e.v())) {
      const auto &[a] = std::get<typename either<A, B>::Left>(e.v());
      return f(a);
    } else {
      const auto &[b] = std::get<typename either<A, B>::Right>(e.v());
      return f0(b);
    }
  }

  template <typename A, typename B, typename P, typename F0, typename F1>
  static P either_rec(F0 &&f, F1 &&f0, const either<A, B> &e) {
    return either_rect<A, B, P>(f, f0, e);
  }

  template <typename A> static A handle_left(const either<A, empty> &e) {
    if (std::holds_alternative<typename either<A, empty>::Left>(e.v())) {
      const auto &[a] = std::get<typename either<A, empty>::Left>(e.v());
      return a;
    } else {
      const auto &[v] = std::get<typename either<A, empty>::Right>(e.v());
      return absurd<A>(v);
    }
  }

  static inline const either<uint64_t, empty> test_either =
      either<uint64_t, empty>::left(UINT64_C(5));
  static inline const uint64_t test_handle = handle_left<uint64_t>(test_either);

  template <typename A, typename B>
  static either<A, B> complex_absurd(const empty &) {
    throw std::logic_error("absurd case");
  }
};
