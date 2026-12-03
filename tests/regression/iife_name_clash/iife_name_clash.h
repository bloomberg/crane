#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct IifeNameClash {
  struct wrapper {
    // TYPES
    struct Wrap {
      uint64_t n;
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

    static wrapper wrap(uint64_t n) { return wrapper(Wrap{n}); }

    static wrapper empty() { return wrapper(Empty{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P wrapper_rect(F &&wrap, P empty, const wrapper &w) {
    if (std::holds_alternative<wrapper::Empty>(w.v())) {
      return empty;
    }
    const auto &[n] = std::get<wrapper::Wrap>(w.v());
    return wrap(n);
  }

  template <typename P, typename F>
  static P wrapper_rec(F &&wrap, P empty, const wrapper &w) {
    return wrapper_rect<P>(wrap, std::move(empty), w);
  }

  static uint64_t double_get(const wrapper &w1, const wrapper &w2);
};
