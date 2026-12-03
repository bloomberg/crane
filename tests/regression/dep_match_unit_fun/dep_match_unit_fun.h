#pragma once
/// @file

#include "fn.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct DepMatchUnitFun {
  struct tg {
    // TYPES
    struct TF {
      crane::fn<uint64_t(uint64_t)> a0;
    };

    struct TU {};

    using variant_t = std::variant<TF, TU>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tg() {}

    explicit tg(TF _v) : v_(std::move(_v)) {}

    explicit tg(TU _v) : v_(_v) {}

    static tg tf(crane::fn<uint64_t(uint64_t)> a0) {
      return tg(TF{std::move(a0)});
    }

    static tg tu() { return tg(TU{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &,
                                   const crane::fn<uint64_t(uint64_t)> &>
  static P tg_rect(F &&tF, P tU, bool, const tg &t) {
    if (std::holds_alternative<tg::TU>(t.v())) {
      return tU;
    }
    const auto &[n] = std::get<tg::TF>(t.v());
    return tF(n);
  }

  template <typename P, typename F>
  static P tg_rec(F &&tF, P tU, bool _x, const tg &t) {
    return tg_rect<P>(tF, std::move(tU), _x, t);
  }

  static uint64_t get(const tg &t, uint64_t x);
  static inline const uint64_t go =
      get(tg::tf([](uint64_t x) { return x + 1; }), 4);
};
