#pragma once
/// @file

#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct DepMatchUnitOption {
  struct tg {
    // TYPES
    struct TO {
      std::optional<uint64_t> a0;
    };

    struct TU {};

    using variant_t = std::variant<TO, TU>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tg() {}

    explicit tg(TO _v) : v_(std::move(_v)) {}

    explicit tg(TU _v) : v_(_v) {}

    static tg to(std::optional<uint64_t> a0) { return tg(TO{a0}); }

    static tg tu() { return tg(TU{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const std::optional<uint64_t> &>
  static P tg_rect(F &&tO, P tU, bool, const tg &t) {
    if (std::holds_alternative<tg::TU>(t.v())) {
      return tU;
    }
    const auto &[o] = std::get<tg::TO>(t.v());
    return tO(o);
  }

  template <typename P, typename F>
  static P tg_rec(F &&tO, P tU, bool _x, const tg &t) {
    return tg_rect<P>(tO, std::move(tU), _x, t);
  }

  static std::optional<uint64_t> get(const tg &t);
  static inline const uint64_t go = []() -> uint64_t {
    auto _cs = get(tg::to(std::make_optional<uint64_t>(UINT64_C(4))));
    if (_cs.has_value()) {
      const uint64_t &n = *_cs;
      return n;
    } else {
      return 0;
    }
  }();
};
