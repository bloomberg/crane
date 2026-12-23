#pragma once
/// @file
/// An operation `op A` is interpreted by an action answering `A`, where one
/// constructor has `A := unit` and another `A := nat`. The interpreter is one
/// template, each branch of which converts its answer to the `A` it is used at.
/// Found by cranefuzz round 59 (hand probe). Expected: `t` prints "a" and
/// answers 4.

#include "crane_fn.h"
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

struct GadtActionAnsweringUnitAndNat {
  struct op {
    // TYPES
    struct Say {
      std::string s;
    };

    struct Next {
      uint64_t n;
    };

    using variant_t = std::variant<Say, Next>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    op() {}

    explicit op(Say _v) : v_(std::move(_v)) {}

    explicit op(Next _v) : v_(std::move(_v)) {}

    static op say(std::string s) { return op(Say{std::move(s)}); }

    static op next(uint64_t n) { return op(Next{n}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const std::string &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &>
  static P op_rect(F &&say, G &&next, const op &o) {
    if (std::holds_alternative<op::Say>(o.v())) {
      const auto &[s] = std::get<op::Say>(o.v());
      return say(s);
    } else {
      const auto &[n] = std::get<op::Next>(o.v());
      return next(n);
    }
  }

  template <typename P, typename F, typename G>
  static P op_rec(F &&say, G &&next, const op &o) {
    return op_rect<P>(say, next, o);
  }

  template <typename A> static A run(const op &o) {
    if (std::holds_alternative<op::Say>(o.v())) {
      const auto &[s] = std::get<op::Say>(o.v());
      std::cout << s;
      if constexpr (crane_convertible<A, const std::monostate &>) {
        return crane_convert<A>(std::monostate{});
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    } else {
      const auto &[n] = std::get<op::Next>(o.v());
      if constexpr (crane_convertible<A, const uint64_t &>) {
        return crane_convert<A>(n + 1);
      } else {
        throw std::logic_error("unreachable: impossible dependent match branch");
      }
    }
  }

  static uint64_t t();
};
