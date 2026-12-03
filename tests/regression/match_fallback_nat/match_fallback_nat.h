#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

struct MatchFallbackNat {
  struct maybe_nat {
    // TYPES
    struct SomeNat {
      uint64_t a0;
    };

    struct NoneNat {};

    using variant_t = std::variant<SomeNat, NoneNat>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    maybe_nat() {}

    explicit maybe_nat(SomeNat _v) : v_(std::move(_v)) {}

    explicit maybe_nat(NoneNat _v) : v_(_v) {}

    static maybe_nat somenat(uint64_t a0) { return maybe_nat(SomeNat{a0}); }

    static maybe_nat nonenat() { return maybe_nat(NoneNat{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P maybe_nat_rect(F &&someNat, P noneNat, const maybe_nat &m) {
    if (std::holds_alternative<maybe_nat::NoneNat>(m.v())) {
      return noneNat;
    }
    const auto &[n] = std::get<maybe_nat::SomeNat>(m.v());
    return someNat(n);
  }

  template <typename P, typename F>
  static P maybe_nat_rec(F &&someNat, P noneNat, const maybe_nat &m) {
    return maybe_nat_rect<P>(someNat, std::move(noneNat), m);
  }

  static uint64_t fallback(const maybe_nat &x);
  static inline const uint64_t t =
      fallback(maybe_nat::nonenat()) + fallback(maybe_nat::somenat(7));
};
